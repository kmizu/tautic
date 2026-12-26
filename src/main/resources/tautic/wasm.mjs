// Tautic reference-types ABI. Each instance owns its imports and closures.
export const data = (tag, ...fields) => ({ tag, fields });
const bool = (b) => data(b ? 'True' : 'False');
const signed = (s) => s.replace(/^[\x00-\x20]+|[\x00-\x20]+$/g, '');
const integer = (s) => /^[+-]?[0-9]+$/.test(signed(s));
const ops = new Map(
  Object.entries({
    apply: (fn, arg) => fn(arg),
    'z:Neg': (a) => -a,
    'z:Add': (a, b) => a + b,
    'z:Sub': (a, b) => a - b,
    'z:Mul': (a, b) => a * b,
    'z:Div': (a, b) => (b === 0n ? 0n : a / b),
    'z:Rem': (a, b) => (b === 0n ? 0n : a % b),
    'z:Mod': (a, b) => {
      const m = b < 0n ? -b : b;
      return m === 0n ? 0n : ((a % m) + m) % m;
    },
    'z:Eq': (a, b) => bool(a === b),
    'z:Le': (a, b) => bool(a <= b),
    'z:Lt': (a, b) => bool(a < b),
    's:Concat': (a, b) => a + b,
    's:Len': (s) => BigInt([...s].length),
    's:Eq': (a, b) => bool(a === b),
    's:Contains': (s, t) => bool(s.includes(t)),
    's:Slice': (s, a, b) => [...s].slice(Math.max(0, Number(a)), Math.max(0, Number(b))).join(''),
    's:FromZ': (a) => a.toString(),
    's:IsZ': (s) => bool(integer(s)),
    's:ToZ': (s) => (integer(s) ? BigInt(signed(s)) : 0n),
    's:IndexOf': (s, t) => {
      const i = s.indexOf(t);
      return i < 0 ? -1n : BigInt([...s.slice(0, i)].length);
    },
    's:Replace': (s, t, u) => (t === '' ? s : s.split(t).join(u)),
    's:Trim': (s) => s.replace(/^[ \t\n\r]+|[ \t\n\r]+$/g, ''),
    's:StartsWith': (s, t) => bool(s.startsWith(t)),
    's:CodeAt': (s, i) => BigInt((i < 0n ? undefined : [...s][Number(i)])?.codePointAt(0) ?? -1),
    's:FromCode': (n) =>
      n < 0n || n > 0x10ffffn || (n >= 0xd800n && n <= 0xdfffn) ? '' : String.fromCodePoint(Number(n)),
  }),
);

function curry(fn, args) {
  return args.length === fn.length ? fn(...args) : (x) => curry(fn, [...args, x]);
}

export async function load(bytes) {
  if (bytes === undefined) {
    const url = new URL(import.meta.url);
    url.pathname = url.pathname.replace(/\.mjs$/, '.wasm');
    const response = await fetch(url);
    if (!response.ok) throw new Error('Wasm download failed: ' + response.status);
    bytes = await response.arrayBuffer();
  }
  const module = await WebAssembly.compile(bytes);
  const tautic = Object.create(null);
  function resolve(key) {
    if (ops.has(key)) return ops.get(key);
    const cut = key.indexOf(':');
    const arg = key.slice(cut + 1);
    switch (key.slice(0, cut)) {
      case 'int': {
        const n = BigInt(arg);
        return () => n;
      }
      case 'text':
        return () => arg;
      case 'ctor': {
        const [type, tag] = arg.split(':');
        return (...fields) => ({ type, tag, fields });
      }
      case 'is':
        return (value) => Number(value.tag === arg);
      case 'field':
        return (value) => value.fields[Number(arg)];
      case 'closure':
        return (...args) => curry(instance.exports[arg], args);
      default:
        throw new Error('Unknown Tautic import: ' + key);
    }
  }
  for (const { name } of WebAssembly.Module.imports(module)) tautic[name] = resolve(name);
  const instance = await WebAssembly.instantiate(module, { tautic });
  return instance.exports;
}

// Explicit, possibly asynchronous host capabilities. No ambient file access.
export async function runIO(
  action,
  { args = [], newline = '\n', write, readLine, readFile, writeFile } = {},
) {
  for (;;) {
    const {
      tag,
      fields: [a, b, c],
    } = action;
    switch (tag) {
      case 'Pure':
        return a;
      case 'Raise':
        throw new Error(a);
      case 'GetArgs':
        action = a(args.reduceRight((tail, x) => data('Cons', x, tail), data('Nil')));
        break;
      case 'Print':
      case 'PrintLine':
        if (!write) throw new Error('Missing write capability');
        await write(tag === 'PrintLine' ? a + newline : a);
        action = b({ type: 'Unit', tag: 'Mk', fields: [] });
        break;
      case 'ReadLine':
        if (!readLine) throw new Error('Missing readLine capability');
        action = a(await readLine());
        break;
      case 'ReadFile': {
        if (!readFile) throw new Error('Missing readFile capability');
        const text = await readFile(a);
        action = b(text == null ? data('None') : data('Some', text));
        break;
      }
      case 'WriteFile':
        if (!writeFile) throw new Error('Missing writeFile capability');
        action = c(bool(await writeFile(a, b)));
        break;
      default:
        throw new Error('Unsupported Tautic effect: ' + tag);
    }
  }
}

const list = (xs) => xs.reduceRight((tail, x) => data('Cons', x, tail), data('Nil'));
function array(xs) {
  const values = [];
  while (xs.tag === 'Cons') {
    values.push(xs.fields[0]);
    xs = xs.fields[1];
  }
  return values;
}

export function display(x) {
  if (x == null) return '';
  if (typeof x === 'function') return '<function>';
  if (typeof x !== 'object') return String(x);
  if (x.type === 'Nat') {
    let n = 0;
    while (x.tag === 'Succ') {
      n++;
      x = x.fields[0];
    }
    return String(n);
  }
  if (x.type === 'List') return '[' + array(x).map(display).join(', ') + ']';
  if (x.type === 'Unit') return '';
  return x.tag + (x.fields.length ? '(' + x.fields.map(display).join(', ') + ')' : '');
}

// A fresh virtual world for every invocation. Parallel jobs use the standard
// library's deterministic serial schedule, with no ambient OS capabilities.
export async function run(api, { args = [], stdin = [], files = new Map(), write = console.log } = {}) {
  if (!api.main || api.main.length) throw new Error('Expected a parameterless main');
  let action = api.main();
  if (action?.type === 'Launch') action = action.fields[0](list(args));
  switch (action?.type) {
    case 'AppIO': {
      let cursor = 0;
      return runIO(action, {
        args,
        write,
        readLine: () => stdin[cursor++] ?? '',
        readFile: (path) => files.get(path),
        writeFile: (path, text) => {
          files.set(path, text);
          return true;
        },
      });
    }
    case 'IO': {
      const inputs = stdin.map((s) => {
        const n = Number(s);
        if (!Number.isSafeInteger(n) || n < 0 || n > 100000)
          throw new Error('Expected Nat input from 0 to 100000');
        let value = { type: 'Nat', tag: 'Zero', fields: [] };
        for (let i = 0; i < n; i++) value = { type: 'Nat', tag: 'Succ', fields: [value] };
        return value;
      });
      const [value, , out] = api.runIO(action, list(inputs), {
        type: 'Nat',
        tag: 'Zero',
        fields: [],
      }).fields;
      for (const item of array(out)) await write(display({ ...item, type: 'Nat' }) + '\n');
      return value;
    }
    case 'Parallel':
    case 'Eff': {
      if (typeof api.runEffect !== 'function') throw new Error('Expected the Effect library');
      const entries = list([...files].map(([path, text]) => data('Mk', path, text)));
      const world = data('Mk', list(args), list(stdin), data('Nil'), entries);
      const execute = action.type === 'Parallel' ? api.serialSchedule : api.runEffect;
      const [result, after] = execute(action, world).fields;
      for (const text of array(after.fields[2])) await write(text + '\n');
      for (const entry of array(after.fields[3]).reverse()) files.set(...entry.fields);
      if (result.tag === 'Left') throw new Error(result.fields[0]);
      return result.fields[0];
    }
    default:
      return action;
  }
}
