import { readFileSync } from 'node:fs';
import { install, check, compile } from './target/site/compiler.mjs';
import { load } from './target/site/wasm.mjs';

const sources = JSON.parse(readFileSync('target/site/sources.json'));
install(sources);
for (const path of ['Welcome.taut', 'examples/HelloApp.taut', 'examples/QuickTasks.taut']) {
  const times = [];
  for (let i = 0; i < 6; i++) {
    const t = performance.now();
    const r = JSON.parse(check(path, sources[path] + '\n// edit ' + i));
    if (r.error) throw Error(r.error.message);
    times.push(performance.now() - t);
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
