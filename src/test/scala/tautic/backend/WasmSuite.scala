package tautic.backend

import java.nio.file.{Files, Path, Paths}
import java.util.concurrent.TimeUnit
import scala.concurrent.duration.*
import munit.FunSuite

class WasmSuite extends FunSuite {
  override val munitTimeout = 120.seconds
  private val paths = List(Paths.get("."), Paths.get("stdlib"))

  test("strict verification precedes WebAssembly emission") {
    val dir = Files.createTempDirectory("tautic-wasm-error")
    val bad = Files.writeString(dir.resolve("Bad.taut"), "def bad: String = { 1z }")
    assert(NativeCompiler.compile(bad, paths, dir.resolve("bad"), CompileBackend.Wasm).isLeft)
    assert(!Files.exists(dir.resolve("bad.wasm")))
    assert(!Files.exists(dir.resolve("bad.mjs")))
  }

  test("Wasm executes verified programs with BigInt, pattern matching, closures and async IO") {
    val dir = Files.createTempDirectory("tautic wasm ")
    def build(input: Path, output: String): Unit = {
      val result = NativeCompiler.compile(input, paths, dir.resolve(output), CompileBackend.Wasm)
        .fold(msg => fail(msg), identity)
      assertEquals(result.backendUsed, "wasm")
      assert(result.isAxiomFree)
      assertEquals(result.outputPath, dir.resolve(output.stripSuffix(".wasm") + ".wasm"))
    }
    build(Paths.get("examples/HelloApp.taut"), "hello.wasm")
    build(Paths.get("examples/QuickEffects.taut"), "quick")
    build(Files.writeString(dir.resolve("Numeric.taut"), """import Prelude.*
      |def multiply(x: BigInt, y: BigInt): BigInt = { x * y }
      |def huge(x: BigInt): BigInt = { multiply(x, 123456789012345678901234567890z) }
      |def quotient(x: BigInt, y: BigInt): BigInt = { x / y }
      |def size(s: String): BigInt = { strLen(s) }
      |def first(s: String): String = { strSlice(s, 0z, 1z) }
      |def adder(x: BigInt): BigInt => BigInt = { (y: BigInt) => x + y }
      |""".stripMargin), "numeric")
    val script = Files.writeString(dir.resolve("run.mjs"), """
      |import assert from 'node:assert/strict';
      |import {readFileSync} from 'node:fs';
      |import {load, runIO} from './hello.mjs';
      |const read = name => load(readFileSync(name+'.wasm'));
      |const n = await read('numeric');
      |assert.equal(n.huge(-2n), -246913578024691357802469135780n);
      |assert.equal(n.quotient(-5n,2n), -2n);
      |assert.equal(n.quotient(3n,0n), 0n);
      |assert.equal(n.size('🌐語'), 2n);
      |assert.equal(n.first('🌐語'), '🌐');
      |assert.equal(n.adder(7n,35n),42n);
      |const h = await read('hello');
      |assert.equal(h.formatReceipt('',h.i32(1n),h.i32(2n)), 'Hello, World! Total = $3');
      |let output = '';
      |const write = async s => { output += s; };
      |await runIO(h.main(), {args:['Alice'], write});
      |assert.equal(output,'Hello, Alice! Total = $1320\n');
      |await assert.rejects(runIO(h.main()), /Missing write/);
      |const q = await read('quick');
      |output = '';
      |assert.equal(await runIO(q.main(), {readLine:async()=>'',write}), 'empty');
      |assert.equal(output,'');
      |assert.equal(await runIO(q.main(), {readLine:async()=>'世界',write}), 'Hello 世界');
      |assert.equal(output,'Hello 世界\n');
      |""".stripMargin)
    val log = dir.resolve("node.log")
    val p = new ProcessBuilder("node", script.toString).directory(dir.toFile)
      .redirectErrorStream(true).redirectOutput(log.toFile).start()
    try {
      assert(p.waitFor(30, TimeUnit.SECONDS))
      assertEquals(p.exitValue(), 0, Files.readString(log))
    } finally if (p.isAlive) p.destroyForcibly()
  }
}
