import { install, check, info, compile } from './compiler.mjs';
import { load, run, display } from './wasm.mjs';

let revision = -1;
let report;
let sources;
self.onmessage = async ({ data: message }) => {
  const { type, id } = message;
  const send = (payload) => postMessage({ type, id, ...payload });
  try {
    if (type === 'init') {
      sources = message.files;
      install(sources);
      send({ ready: true });
    } else if (type === 'check') {
      revision = -1;
      if (message.buffers) install({ ...sources, ...message.buffers });
      report = JSON.parse(check(message.file, message.source));
      revision = id;
      send({ report, open: message.open });
    } else if (revision === id && type === 'info') {
      send({ pos: message.pos, view: JSON.parse(info(message.line, message.col)) });
    } else if (revision === id && (type === 'run' || type === 'download')) {
      if (report.error || report.holes.length || !report.axiomFree)
        throw new Error('Resolve diagnostics, holes and axioms first.');
      const bytes = compile();
      const api = await load(bytes);
      if (type === 'download') return send({ bytes });
      const files = new Map(Object.entries(message.files));
      let output = '';
      const value = api.main
        ? await run(api, {
            files,
            stdin: message.stdin,
            args: message.args,
            write: (text) => {
              output += text;
            },
          })
        : undefined;
      send({
        output,
        value: display(value),
        files: Object.fromEntries(files),
        size: bytes.length,
        main: !!api.main,
      });
    }
  } catch (err) {
    send({ error: String(err.message || err) });
  }
};
