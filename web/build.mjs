import { build } from 'esbuild';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFile, mkdir, readFile, readdir, rm, writeFile } from 'node:fs/promises';
import { resolve } from 'node:path';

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
// The compiler, and the standard library as the same compiler has checked it.
const cargo = (...args) =>
  execFileSync('cargo', args, { cwd: '../rust', stdio: ['ignore', 'inherit', 'inherit'] });
const target = 'wasm32-unknown-unknown';
cargo('build', '--locked', '--profile', 'web', '--target', target, '-p', 'tautic-web');
await copyFile('../rust/target/' + target + '/web/tautic_web.wasm', out + '/compiler.wasm');
// The image is only used for exactly the texts that it was made from.
await rm('target/stdlib', { recursive: true, force: true });
await mkdir('target/stdlib');
for (const [name, text] of Object.entries(files)) {
  if (name.startsWith('stdlib/')) await writeFile('target/' + name, text);
}
cargo(
  ...['run', '--locked', '--release', '-p', 'tautic-elab', '--bin', 'tautic-elab', '--'],
  ...['--pack', resolve('target/stdlib'), resolve(out + '/library.image')],
);
for (const file of ['index.html', 'style.css', 'worker.mjs', 'compiler.mjs']) await copyFile(file, out + '/' + file);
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
  'compiler.wasm',
  'library.image',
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
      /\.\/(?:app\.js|style\.css|sources\.json|worker\.mjs|compiler\.(?:mjs|wasm)|library\.image|wasm\.mjs)(?=['"])/g,
      '$&?v=' + version,
    ),
  );
}
