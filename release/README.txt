Tautic @version@
Requires JDK 25 on PATH. No sbt, Scala installation or dependency download needed.
Keep bin, lib and stdlib together. Add bin to PATH for use outside this folder.
Run tautic doctor to check Java and the standard library. Add --native to require clang.

Windows: bin\tautic.cmd check examples\ScalaStyle.taut --strict --total
Unix:    bin/tautic check examples/ScalaStyle.taut --strict --total
Try:     tautic run examples/Symbols.taut
Create a verified app with tautic init my-app, then cd my-app and run:
  tautic run -- Alice
  tautic test
  tautic build
  tautic build
  dist/Main Alice
Editors: point the language server launcher at bin/tautic or bin/tautic.cmd.
Compiling a program requires clang 15 or later: run tautic toolchain install. The JDK is not bundled.

https://github.com/tautic-lang/tautic/tree/v@version@
Tautic is available under the MIT license. See LICENSE.
Third-party JARs are unmodified. See notices/ for license texts.
The Scala libraries (scala/scala3 and scala/scala) are Apache-2.0.
