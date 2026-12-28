Tautic @version@
Nothing else has to be installed to check and run programs.
Keep bin, stdlib and stdlib.image together. Add bin to PATH for use outside this folder.
Run tautic doctor to check the standard library. Add --native to require clang.

Windows: bin\tautic.exe check examples\ScalaStyle.taut --strict --total
Unix:    bin/tautic check examples/ScalaStyle.taut --strict --total
Try:     tautic run examples/Symbols.taut
Create a verified app with tautic init my-app, then cd my-app and run:
  tautic run -- Alice
  tautic test
  tautic build
  dist/Main Alice
Editors: point the language server launcher at bin/tautic or bin/tautic.exe.
Compiling a program requires clang 15 or later: run tautic toolchain install.

stdlib.image is the standard library after its proofs were checked. A strict check does not
use it. Without the file, Tautic checks the library each time.

https://github.com/tautic-lang/tautic/tree/v@version@
Tautic is available under the MIT license. See LICENSE.
The program contains the Rust standard library and other crates. See notices/ for their licenses.
