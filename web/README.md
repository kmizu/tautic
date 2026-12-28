# Tautic Playground

[ブラウザで試す / Open in browser](https://tautic-lang.github.io/tautic/playground/)

1. `Welcome.taut` で「実行」（Ctrl / ⌘ + Enter）を押すと、`double(21z)` の結果は `42` になる。
2. 証明ステップの `refl` を選ぶ。簡約前後の目標と残りの目標数を比べる。`exact(h)` を選ぶと仮定 `h : P` が見える。
3. `refl` を `?` に変えて、提案されたタクティクを試す。エラー、穴、公理が残る間は実行できない。提案の適用後は毎回検査し直す。
4. `HelloApp.taut` は引数、`QuickEffects.taut` は標準入力、`QuickTasks.taut` は仮想ファイルの `./input.txt` を使う。仮想ファイルの内容は実行後もタブ内に残る。
5. 「開く」で同じフォルダの複数の .taut ファイルを選べる。サンプルの編集はブラウザに自動保存する。読み込んだ手元のファイルはメモリ内だけで編集するので、必要なら「↓ .taut」で保存する。

The browser runs the kernel, elaborator, proof search, InfoView and erasure pass of the compiler in Rust as a WebAssembly module in a worker (`rust/web`, called by `compiler.mjs`). Edited sources stay in the browser. Imports resolve against virtual source buffers, including the bundled library and examples. The worker compiles the checked program to WebAssembly. Stopping the worker discards its state. Edit to restart verification.

## CLI

```sh
tautic compile examples/HelloApp.taut --strict --backend wasm -o site/hello.wasm
```

Serve both generated files (`hello.wasm`, `hello.mjs`) and an HTML page over HTTP. In that page:

```html
<pre id="output"></pre>
<script type="module">
  import {load, run} from './hello.mjs'
  const api = await load()
  await run(api, {args: ['Alice'], write: text => {
    document.querySelector('#output').textContent += text
  }})
</script>
```

In Node, use `await load(readFileSync('site/hello.wasm'))` with `readFileSync` from `node:fs`. For a pure main call `api.main()`. For custom asynchronous AppIO handlers use `runIO(api.main(), {write, readLine, readFile, writeFile, args})`. A missing file is represented by null and a write returns a boolean.

## Execution model

- The Wasm module contains code for definitions, pattern matching, control flow and lifted lambdas. The matching ES module implements the `tautic` host imports. A bare WASI runtime cannot run these modules.
- Parameters are flattened after erasure. Values cross the boundary as `externref`. Pass JS bigint values for BigInt and strings for String. Constructor values have a tag and positional fields. Calling an exported function from JS requires satisfying its preconditions. JS callers and generated code are outside the kernel proof.
- The browser cannot open OS files or bind listening sockets. IO uses the library's BigUInt model, AppIO uses explicit handlers, Eff uses `runEffect`, and Parallel uses `serialSchedule`. This simulates ordered jobs on virtual files, without native parallel speedup. Output from the effect model is line-oriented. Deep recursion and large proofs are subject to the browser's stack and memory limits.
- A source file without main can still check properties, evaluate directives such as `#eval`, and export functions. The compiler and Wasm runtime are separate. Download both the Wasm and its linked ES module for reuse.

## Build and test

Run inside `web/` with Rust and Node 24.

```sh
rustup target add wasm32-unknown-unknown
npm ci --ignore-scripts
npm run build
npm test
node test.mjs --all
python -m http.server 8176 --bind 127.0.0.1 --directory target/site
```

The full sweep checks every included source. It also compiles and instantiates each one that uses no axioms and does not need the operating system, and executes its main, if it has one, with the same inputs as the web UI. Each example has a separate editable environment. Resetting it restores the example and its inputs. The Pages workflow runs the full sweep and publishes the generated static files under `/tautic/playground/`.

Use the 入力 tab to change arguments, stdin and virtual files. Ctrl+Enter runs the checked program. The worker reuses a Wasm instance only within the same checked revision, with fresh inputs for each run. Editing invalidates that instance. Every edit is checked by a new checker, which takes the unchanged modules of the standard library from their checked form. If the compiler fails, for example because the stack of the browser is too small for a deep computation, it starts again at the next edit.

After building, run `node bench.mjs` from this directory for timings in milliseconds. Each file gets one initial check and five comment edits (median reported). The separate compile+main median measures fresh compilation, instantiation and calling main to construct its result or IO plan. It excludes IO interpretation, UI scheduling and worker reuse.

### Preverified imports

The site builder checks the standard library with the same Rust sources, built for the machine that builds the site (`tautic-elab --pack`). The result is `library.image`, which ships next to the compiler under the same asset version. See [the checked standard library](../rust/README.md#the-checked-standard-library).

This is a trusted build artifact like the compiler itself. The browser does not independently replay these proofs. There is no upload or editor interface for images. A module is taken from the image only if its text and the texts of all its imports are those that the image was made from. An edited dependency, a shadowing file or a module outside the library is checked as usual. Local definitions and proofs always go through the checker. Run `node bench.mjs --cold` to compare against source-only checking in fresh Node processes (three runs per case, median in ms). This includes loading the library from disk but excludes compiler startup, common source loading, network and rendering. Use `node bench.mjs --source` to measure edits without the preverified library.
