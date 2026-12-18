import { build } from 'esbuild';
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
