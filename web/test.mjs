import assert from 'node:assert/strict';
import fs from 'node:fs';
import { start, install, check, info, compile, installLibrary, hasUsed } from './target/site/compiler.mjs';
import { load, run, display } from './target/site/wasm.mjs';
import { inputs } from './inputs.mjs';
import diagram from '../editors/derivation.cjs';

await start(fs.readFileSync('target/site/compiler.wasm'));
const library = fs.readFileSync('target/site/library.image');
const usedLibrary = () => hasUsed('stdlib/Prelude.taut');
const sources = JSON.parse(fs.readFileSync('target/site/sources.json'));
const assets = ['index.html', 'app.js', 'worker.mjs'].flatMap(
  (file) => fs.readFileSync('target/site/' + file, 'utf8').match(/\.\/[\w.]+\?v=[0-9a-f]+/g) || [],
);
assert.equal(new Set(assets.map((s) => s.split('?')[1])).size, 1);
assert.deepEqual([...new Set(assets.map((s) => s.split('?')[0]))].sort(), [
  './app.js',
  './compiler.mjs',
  './compiler.wasm',
  './library.image',
  './sources.json',
  './style.css',
  './wasm.mjs',
  './worker.mjs',
]);
install(sources);
const welcome = sources['Welcome.taut'];
const verify = (path, text = sources[path]) => JSON.parse(check(path, text));
function build(path, text) {
  const r = verify(path, text);
  assert.equal(r.error, undefined, path + ': ' + r.error?.message);
  assert.deepEqual(r.holes, [], path);
  assert.equal(r.axiomFree, true, path);
  const bytes = compile();
  assert(WebAssembly.validate(bytes), path);
  return bytes;
}
const step = (span) => JSON.parse(info(span.startLine - 1, span.startCol - 1));
const hello = 'examples/HelloApp.taut';
const custom =
  'object Mixed { import Prelude.*\n import Prelude.*\n import List.*\n def main: BigInt = { 7z } }';
const mixed = build('Mixed.taut', custom);
const fromSource = build(hello);
assert.equal(usedLibrary(), false);
installLibrary(library);
assert.deepEqual(build(hello), fromSource);
assert.equal(usedLibrary(), true);
assert.deepEqual(build('Mixed.taut', custom), mixed);
assert.equal(usedLibrary(), true);
for (const changed of ['stdlib/List.taut', 'examples/List.taut']) {
  install({ ...sources, [changed]: 'object List { export def broken: BigInt = { missing } }' });
  assert(verify(hello).error);
  assert.equal(hasUsed('stdlib/List.taut'), false);
}
install(sources);
const { steps } = verify('Welcome.taut');
assert.equal(usedLibrary(), true);
assert.equal(step(steps[0]).goals[0].normalizedTarget, '42z === 42z');
assert.equal(step(steps[0]).remaining, 0);
assert(step(steps[2]).goals[0].hypotheses.some((h) => h.name === 'h' && h.type === 'P'));
const split = step(steps[5]);
assert.deepEqual(
  split.derivation.map((n) => n.parent),
  [-1, 0, 1, 2, 2],
);
assert.equal(split.selected, 2);
assert.equal(split.derivation[2].symbol, '∧I');
assert.deepEqual(split.derivation[2].introduced, ['p : P', 'q : Q']);
const position = { line: steps[5].startLine - 1, character: steps[5].startCol - 1 };
const html = diagram.render(split, position);
assert.match(html, /∧I/);
assert.match(html, /aria-current="step"/);
split.derivation[0].target = '<svg onload="unexpected">';
assert(!diagram.render(split, position).includes('<svg'));
assert.equal(await run(await load(compile())), 42n);
assert.equal(await run(await load(build('Welcome.taut', welcome.replace('21z', '50z')))), 100n);
const broken = verify('Welcome.taut', welcome.replace('42z', '43z'));
assert(broken.error);
assert.throws(compile);
const open = verify('Welcome.taut', welcome.replace('    refl', '    ?'));
assert.equal(step(open.holes[0]).phase, 'Hole');
assert.throws(compile);
assert.equal(verify('Welcome.taut', welcome.replace('    refl', '    sorry')).axiomFree, false);
assert.throws(compile);
assert(verify('examples/HelloProof.taut').directives.some((d) => d.directive === 'eval'));
const math = 'examples/Mathematics.taut';
const theorem = verify(math);
assert.equal(theorem.error, undefined);
assert(theorem.axiomFree && usedLibrary());
assert.equal(theorem.holes.length, 0);
assert.equal(theorem.directives.filter((d) => d.directive === 'axioms').length, 3);
assert(verify(math, sources[math].replace('divides(6', 'divides(7')).error);
const field = 'examples/BinaryField.taut';
const fieldReport = verify(field);
assert.equal(fieldReport.error, undefined);
assert(fieldReport.axiomFree && usedLibrary() && !fieldReport.holes.length);
const branch = fieldReport.steps.find((s) =>
  sources[field]
    .split('\n')
    [s.startLine - 1].slice(s.startCol - 1)
    .startsWith('exfalso'),
);
const cases = step(branch);
const parent = cases.derivation.findIndex((n) => n.rule === 'cases');
assert(parent >= 0);
assert.equal(cases.derivation.filter((n) => n.parent === parent).length, 2);
assert.equal(cases.derivation[cases.selected].rule, 'exfalso');
assert(verify(field, sources[field].replace('else y', 'else x')).error);
for (const [file, expected] of [
  ['StreamSum', '9\n'],
  ['HelloApp', 'Hello, Alice! Total = $1320\n'],
  ['QuickEffects', 'Hello Tautic\n'],
  ['QuickTasks', 'a.txt\nb.txt\ncharacters=2\n'],
]) {
  const path = 'examples/' + file + '.taut';
  const api = await load(build(path));
  const env = inputs(path);
  const files = new Map(Object.entries(JSON.parse(env.files)));
  let output = '';
  const result = await run(api, {
    files,
    args: env.args.split(/\s+/).filter(Boolean),
    stdin: env.stdin.split('\n'),
    write: (s) => {
      output += s;
    },
  });
  assert.equal(output, expected, file);
  if (file === 'HelloApp') assert.equal(display(result), '');
  if (file === 'QuickTasks') {
    assert.equal(files.get('./a.txt'), 'hi');
    assert.equal(files.get('./b.txt'), 'hi');
  }
  if (file === 'QuickEffects') assert.equal(display(result), 'Hello Tautic');
}
const pure = await load(build('Test.taut', 'import BigUInt.*\nimport IO.*\ndef main: IO[BigUInt] = { IO.Pure[BigUInt](3) }'));
assert.equal(display(await run(pure)), '3');
install({ ...sources, 'local/Helper.taut': 'object Helper { export def answer: BigInt = { 99z } }' });
const imported = await load(
  build('local/Client.taut', 'import Helper.*\ndef main: BigInt = { answer }'),
);
assert.equal(await run(imported), 99n);
// The cached import prefix must not keep the positions of names that need an alias.
install({ ...sources, 'local/Helper.taut': 'object Helper { def base: BigInt = { 9z }\nexport def answer: BigInt = { base } }' });
for (const gap of ['', '\n\n']) {
  const aliased = 'import Helper as H\n' + gap + 'def base: BigInt = { 1z }\ndef main: BigInt = { H.answer + base }';
  assert.equal(await run(await load(build('local/Client.taut', aliased))), 10n);
  const { error } = verify('local/Client.taut', aliased.replace('H.answer', 'answer'));
  assert.match(JSON.stringify(error), /Write 'H.answer'/);
}
// A body-only edit to a transitive dependency must invalidate the import prefix.
const client = 'object Client { import Bridge.*\ndef main: BigInt = { answer } }';
for (const n of [5, 17]) {
  install({
    ...sources,
    'local/Helper.taut': 'object Helper { export def answer: BigInt = { ' + n + 'z } }',
    'local/Bridge.taut': 'object Bridge { import Helper.*\nexport { answer } }',
  });
  for (const suffix of ['', '\n// changed']) {
    assert.equal(await run(await load(build('local/Client.taut', client + suffix))), BigInt(n));
  }
  assert(verify('local/Client.taut', client.replace('import Bridge.*', '')).error);
}
// Never let a previous successful local definition leak into a new revision.
assert(verify('Welcome.taut', welcome.replace('def double(', 'def other(')).error);
install(sources);
console.log('Proof stepping, invalidation, directives, Wasm, IO and virtual files passed.');
if (process.argv.includes('--all')) {
  const servers = ['EchoServer', 'NoteServer', 'ReleaseCheck', 'SimulatedNote', 'SqliteNotes'].map(
    (name) => 'examples/' + name + '.taut',
  );
  for (const file of Object.keys(sources)) {
    if (/\b(?:import|object) (?:Classical|Rational)\b/.test(sources[file])) {
      const r = verify(file);
      assert.equal(r.error, undefined, file);
      assert.equal(r.axiomFree, false, file);
      assert.throws(compile, /axiom/);
      console.log('AXIOMS', file);
      continue;
    }
    if (servers.includes(file)) {
      assert.equal(verify(file).error, undefined, file);
      assert.throws(compile, /operating system/, file);
      console.log('NATIVE', file);
      continue;
    }
    const api = await load(build(file));
    if (api.main) {
      const env = inputs(file);
      await run(api, {
        args: env.args.split(/\s+/).filter(Boolean),
        stdin: env.stdin.split('\n'),
        files: new Map(Object.entries(JSON.parse(env.files))),
        write: () => {},
      });
      console.log('RAN', file);
    }
    console.log('OK', file);
  }
}
