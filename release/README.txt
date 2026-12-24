Tautic @version@
Requires JDK 25 on PATH. No sbt, Scala installation or dependency download needed.
Keep bin, lib and stdlib together. Add bin to PATH for use outside this folder.
Run tautic doctor to check Java and the standard library. Add --native to require a C compiler.

Windows: bin\tautic.cmd check examples\ScalaStyle.taut --strict --total
Unix:    bin/tautic check examples/ScalaStyle.taut --strict --total
Try:     tautic run examples/Symbols.taut
Create a verified app with tautic init my-app, then cd my-app and run:
  tautic run -- Alice
  tautic test
  tautic build
  tautic compile --backend jvm
  java -jar dist/Main.jar Alice
Editors: point the language server launcher at bin/tautic or bin/tautic.cmd.
Native compilation requires a C compiler: run tautic toolchain install. The JDK is not bundled.

https://github.com/kmizu/tautic/tree/v@version@
Tautic is available under the MIT license. See LICENSE.
Third-party JARs are unmodified. See notices/ for license texts.
Scala compiler, libraries, interfaces and TASTy (scala/scala3) and
compiler-interface and util-interface (sbt/zinc) are Apache-2.0.
scala-asm (scala/scala-asm) uses the BSD 3-clause license.
