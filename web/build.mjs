import { build } from 'esbuild';
import { createHash } from 'node:crypto';
import { copyFile, mkdir, readFile, readdir, writeFile } from 'node:fs/promises';

const out = 'target/site';
await mkdir(out, { recursive: true });
const files = { 'Welcome.taut': (await readFile('Welcome.taut', 'utf8')).replaceAll('\r\n', '\n') };
for (const dir of ['stdlib', 'examples']) {
  for (const name of (await readdir('../' + dir)).sort()) {
    if (name.endsWith('.taut')) {
      const path = dir + '/' + name;
      files[path] = (await readFile('../' + path, 'utf8')).replaceAll('\r\n', '\n');
    }
  }
}
await writeFile(out + '/sources.json', JSON.stringify(files));
await copyFile('../src/main/resources/tautic/wasm.mjs', out + '/wasm.mjs');
await copyFile('../docs/favicon.svg', out + '/favicon.svg');
const scala = (await readdir('target')).find((s) => s.startsWith('scala-3.'));
await build({
  entryPoints: ['target/' + scala + '/tautic-browser-fastopt/main.js'],
  outfile: out + '/compiler.mjs',
  format: 'esm',
  minify: true,
});
// Intern identical subtrees across import groups. Only the generated module
// belongs to the compiler's trust boundary, never an uploaded source file.
const { buildLibrary } = await import('./target/site/compiler.mjs');
const images = buildLibrary(files);
const originals = Object.fromEntries(Object.entries(files).filter(([n]) => n.startsWith('stdlib/')));
const nodes = [];
const ids = new Map();
function pack(value) {
  if (!Array.isArray(value)) return value;
  const row = value.map(pack);
  const key = JSON.stringify(row);
  if (!ids.has(key)) ids.set(key, nodes.push(row) - 1);
  return [ids.get(key)];
}
const roots = Object.entries(images).map(([name, image]) => [name, pack(image)]);
const payload = JSON.stringify({ originals, nodes, roots });
console.log(roots.length, 'verified import groups,', payload.length, 'characters');
await writeFile(
  out + '/library.mjs',
  `const { originals, nodes, roots } = JSON.parse(${JSON.stringify(payload)});
const unpack = x => Array.isArray(x) ? nodes[x[0]] : x;
for (const [i,row] of nodes.entries()) nodes[i] = row.map(unpack);
export const library = [originals, Object.fromEntries(roots.map(([name,root]) => [name,unpack(root)]))];
`,
);
const { library } = await import('./target/site/library.mjs');
for (const [name, image] of Object.entries(images)) {
  if (JSON.stringify(image) !== JSON.stringify(library[1][name])) {
    throw new Error('Packed library mismatch for ' + name);
  }
}
for (const file of ['index.html', 'style.css', 'worker.mjs']) await copyFile(file, out + '/' + file);
await build({
  entryPoints: ['app.js'],
  bundle: true,
  format: 'esm',
  minify: true,
  outfile: out + '/app.js',
});

// Pages caches each URL independently. Keep the worker and its Wasm ABI in
// sync with the editor even when only one of the files changed.
const hash = createHash('sha256');
for (const file of [
  'index.html',
  'app.js',
  'style.css',
  'sources.json',
  'worker.mjs',
  'compiler.mjs',
  'library.mjs',
  'wasm.mjs',
]) {
  hash.update(await readFile(out + '/' + file));
}
const version = hash.digest('hex').slice(0, 16);
for (const file of ['index.html', 'app.js', 'worker.mjs']) {
  const path = out + '/' + file;
  const source = await readFile(path, 'utf8');
  await writeFile(
    path,
    source.replace(
      /\.\/(?:app\.js|style\.css|sources\.json|worker\.mjs|compiler\.mjs|library\.mjs|wasm\.mjs)(?=['"])/g,
      '$&?v=' + version,
    ),
  );
}
