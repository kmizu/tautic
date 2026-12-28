// Calls the compiler, which is the WebAssembly module of rust/web.
const encoder = new TextEncoder();
const decoder = new TextDecoder();
let module;
let api;
let sources = {};
let image;
let failure;

// `code` is the module as bytes, or a response with it.
export async function start(code) {
  module = await (code instanceof Response
    ? WebAssembly.compileStreaming(code)
    : WebAssembly.compile(code));
  api = undefined;
}

function pass(data) {
  const bytes = typeof data === 'string' ? encoder.encode(data) : data;
  const at = api.allocate(bytes.length);
  new Uint8Array(api.memory.buffer, at, bytes.length).set(bytes);
  return [at, bytes.length];
}

const output = () => new Uint8Array(api.memory.buffer, api.output(), api.output_length()).slice();

function fill() {
  api.forget_sources();
  for (const [name, text] of Object.entries(sources)) api.add_source(...pass(name), ...pass(text));
}

// After a failure nothing is known about the memory of the compiler, so it starts again.
function call(f) {
  try {
    failure = undefined;
    if (!api) {
      const failed = (at, length) => {
        failure = decoder.decode(new Uint8Array(api.memory.buffer, at, length));
      };
      api = new WebAssembly.Instance(module, { tautic: { failed } }).exports;
      api.start();
      if (image) api.use_library(...pass(image));
      fill();
    }
    return f();
  } catch (err) {
    api = undefined;
    if (err instanceof RangeError)
      throw new Error('This program needs a deeper stack than the browser has. Check it with the tautic command.');
    throw new Error('The compiler has failed: ' + (failure || err.message));
  }
}

export function install(files) {
  sources = files;
  if (api) call(fill);
}

// `bytes` are the checked standard library, which `tautic-elab --pack` has made.
export function installLibrary(bytes) {
  image = bytes;
  if (api) call(() => api.use_library(...pass(image)));
}

export const check = (file, text) =>
  call(() => {
    api.check(...pass(file), ...pass(text));
    return decoder.decode(output());
  });

export const info = (line, column) =>
  call(() => {
    api.info(line, column);
    return decoder.decode(output());
  });

export function compile() {
  const [done, bytes] = call(() => [api.compile(), output()]);
  if (!done) throw new Error(decoder.decode(bytes));
  return bytes;
}

// Whether the last check has taken this module from the checked library.
export const hasUsed = (path) => call(() => !!api.has_used(...pass(path)));
