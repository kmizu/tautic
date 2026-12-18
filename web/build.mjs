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
      /\.\/(?:app\.js|style\.css|sources\.json|worker\.mjs|compiler\.mjs|wasm\.mjs)(?=['"])/g,
      '$&?v=' + version,
    ),
  );
}
