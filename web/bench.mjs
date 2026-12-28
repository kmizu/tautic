import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { start as startCompiler, install, check, compile, installLibrary, hasUsed } from './target/site/compiler.mjs';
import { load } from './target/site/wasm.mjs';

const cases = ['Welcome.taut', 'examples/HelloApp.taut', 'examples/QuickTasks.taut'];
if (process.argv.includes('--cold')) {
  for (const file of cases) {
    const samples = [[], []];
    for (let i = 0; i < 3; i++) {
      for (const mode of [0, 1]) {
        const args = [process.argv[1], '--once', file];
        if (!mode) args.push('--source');
        samples[mode].push(Number(execFileSync(process.execPath, args, { encoding: 'utf8' })));
      }
    }
    const [source, preverified] = samples.map((xs) => xs.sort((a, b) => a - b)[1]);
    console.log(file, { source, preverified });
  }
  process.exit(0);
}
await startCompiler(readFileSync('target/site/compiler.wasm'));
const sources = JSON.parse(readFileSync('target/site/sources.json'));
install(sources);
const start = performance.now();
const once = process.argv[2] === '--once';
if (!process.argv.includes('--source')) {
  installLibrary(readFileSync('target/site/library.image'));
  if (!once) console.log('library load', (performance.now() - start).toFixed(2));
}
if (once) {
  const file = process.argv[3];
  const r = JSON.parse(check(file, sources[file]));
  if (r.error || hasUsed('stdlib/Prelude.taut') === process.argv.includes('--source'))
    throw Error('Unexpected check result');
  console.log((performance.now() - start).toFixed(2));
} else
  for (const path of cases) {
    const times = [];
    for (let i = 0; i < 6; i++) {
      const t = performance.now();
      const r = JSON.parse(check(path, sources[path] + '\n// edit ' + i));
      if (r.error) throw Error(r.error.message);
      times.push(performance.now() - t);
      if (!i) console.log(path, hasUsed('stdlib/Prelude.taut') ? 'preverified' : 'source');
    }
    const cold = times.shift();
    const timesRun = [];
    for (let i = 0; i < 6; i++) {
      const t = performance.now();
      const api = await load(compile());
      api.main();
      timesRun.push(performance.now() - t);
    }
    timesRun.shift();
    const median = (xs) => xs.sort((a, b) => a - b)[2].toFixed(2);
    console.log(path, 'first', cold.toFixed(2), 'edit', median(times), 'compile+main', median(timesRun));
  }
