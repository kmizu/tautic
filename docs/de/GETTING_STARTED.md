# Erste Schritte

> **Neu bei Tautic?** Beginnen Sie mit der [Einsteigertour (Ihre ersten 15 Minuten)](TUTORIAL.md). Dort führen Sie `examples/BeginnerTour.taut` aus, schreiben `@ground`-Verträge und Zustandsautomaten mit `machine` und starten eine HTTP-API. Danach lohnt sich diese ausführlichere Anleitung.

**Tautic** ist ein Programmverifizierer mit abhängigen Typen und der **Klammersyntax von Scala 3**, unabhängig von Einrückungen. Sie schreiben funktionale Programme, beweisen Eigenschaften, die ein kleiner **vertrauenswürdiger Kernel** prüft, und extrahieren **Scala-3-**, **TypeScript-**, **JavaScript-**, **Haskell-** oder **OCaml**-Code, aus dem die Beweise entfernt sind. Zur Laufzeit verursachen sie keinen Mehraufwand.

Grundkenntnisse in Scala, TypeScript, Rust oder Haskell genügen für den Einstieg.

## 1. Installation, Kommandozeile und Tautic Studio

Ein einziger Befehl installiert Tautic für den aktuellen Benutzer. Java ist enthalten, Sie müssen also vorher nichts installieren.

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

Öffnen Sie ein neues Terminal und legen Sie Ihr erstes Programm an:

```bash
tautic init hello
cd hello
tautic run
```

| Ziel | Vorgehen |
| --- | --- |
| Aktualisieren | Führen Sie denselben Befehl erneut aus |
| Version wählen | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --version X.Y.Z`. In PowerShell setzen Sie vorher `$env:TAUTIC_VERSION` |
| Unter macOS / Linux deinstallieren | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --uninstall` |
| Unter Windows deinstallieren | Löschen Sie `%USERPROFILE%\.tautic` und entfernen Sie dessen `bin`-Ordner aus dem PATH des Benutzers |
| Scoop verwenden | `scoop install https://github.com/kmizu/tautic/releases/latest/download/tautic.json` |

Die Dateien liegen in `~/.tautic`, dessen Verzeichnis `bin` dem PATH hinzugefügt wird. Das Installationsskript prüft den Download mit SHA-256. Pakete gibt es für Linux (x64, arm64, glibc), macOS (Apple Silicon, Intel) und Windows (x64). Auf anderen Systemen wie Alpine Linux installieren Sie JDK 25 und verwenden `tautic-cli` von der [Release-Seite](https://github.com/kmizu/tautic/releases). `tautic doctor` prüft die Installation. Für native Programme brauchen Sie zusätzlich einen C-Compiler: `tautic toolchain install` lädt einen herunter (etwa 100 MB, ab Version 0.1.10).

### Aus dem Quellcode bauen

Um Tautic aus dem Quellcode zu bauen, benötigen Sie JDK 25 und `sbt`. Prüfen Sie Ihre Umgebung mit:

```bash
sbt test
```

Für das tägliche Verifizieren und Ausführen gibt es mitgelieferte Startskripte (`./bin/tautic` unter macOS/Linux, `.\bin\tautic.cmd` unter Windows):

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

Zum interaktiven Ausprobieren starten Sie die eingebaute lokale Web-IDE (Tautic Studio):

```bash
sbt "run studio"
```

Öffnen Sie `http://localhost:8080` im Browser. Studio bietet:

- einen Editor für die Klammersyntax von Scala 3 mit sofortiger Prüfung durch den Kernel (`Ctrl+Enter`)
- eine Übersicht über verwendete Axiome (zeigt, ob die strenge Prüfung ohne Axiome bestanden ist)
- die Anzeige von Beweislücken (`?hole`) mit Zielen und Vorschlägen für Taktiken
- einen verzweigten interaktiven Beweisbaum, in dem Sie schrittweise vor- und zurückgehen können
- einen Bereich zur Code-Extraktion für Scala 3, TypeScript, JavaScript, Haskell und OCaml

## 2. Datentypen und Funktionen

Definieren Sie Datentypen mit `enum` und Funktionen mit `def`, jeweils mit ausdrücklichen `{ ... }`-Blöcken:

```scala
import Prelude.*
import BigUInt.*

def doubleValue(number: BigUInt): BigUInt = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)` wertet den Ausdruck im Normalisierer des Kernels aus (NbE: Normalisierung durch Auswertung) und gibt `6` aus.

## 3. Beweisstile

In Tautic ist eine `property` keine eigene mathematische Sprache, sondern eine gewöhnliche reine Funktion, deren Rückgabetyp eine Spezifikation (`Prop`) ist. Ein Taktikblock `by { ... }` hilft, den Funktionsrumpf Schritt für Schritt aufzubauen; anschließend prüft der Kernel den Typ des Ergebnisses. Einen direkten Vergleich desselben Beweises als `def` und mit Taktiken finden Sie unter [Beweise, Taktiken und gewöhnlicher Code](../PROOFS_FOR_PROGRAMMERS.md) (auf Englisch).

Je nach Eigenschaft unterstützt Tautic verschiedene Beweisstile.

### Berechnung und Automatisierung (`refl`, `decide`, `arith`, `auto`)

```scala
import Prelude.*
import BigUInt.*

property twoPlusTwo: 2 + 2 === 4 = by {
  refl
}

property rearrange(first: BigUInt, second: BigUInt, third: BigUInt):
  (first + second) + (third + 0) === third + (second + first) = by {
  arith
}
```

### Gleichungsketten (`calc { ... }`)

Verwenden Sie `calc`, wenn jeder algebraische Zwischenschritt sichtbar und lesbar bleiben soll:

```scala
import Prelude.*
import BigUInt.*
import List.*

property lengthThreeWay[Element](first: List[Element], second: List[Element], third: List[Element]):
  length((first ++ second) ++ third) === length(third) + (length(first) + length(second)) = {
  calc {
    length((first ++ second) ++ third)
    === (length(first) + length(second)) + length(third) by { simp }
    === length(third) + (length(first) + length(second)) by { arith }
  }
}
```

### Strukturelle Induktion (`induction`)

```scala
import Prelude.*
import BigUInt.*

property addZeroRightDemo(value: BigUInt): value + 0 === value = by {
  induction(value) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      rewrite(ih)
      refl
    }
  }
}
```

## 4. Ziele mit `?hole` untersuchen

Setzen Sie eine benannte Lücke wie `?todo` an die Stelle, an der ein Beweis unvollständig ist:

```scala
import Prelude.*
import BigUInt.*

property helpMe(left: BigUInt, right: BigUInt): left + right === right + left = by {
  ?todo
}
```

Mit `sbt "run goals yourfile.taut"` (oder `Ctrl+Enter` in Studio) sehen Sie die lokalen Hypothesen, das normalisierte Ziel `⊢ ...` und mögliche Taktiken.

## 5. Verifizierten Code extrahieren

Alles in `Prop` (Eigenschaften, `===`, `Sorted`, `Le`, `And`, `Or`) dient nur zur Übersetzungszeit als Nachweis und wird bei der Extraktion vollständig entfernt:

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

Die Option `--strict` stellt sicher, dass in der gesamten Abhängigkeitskette kein Axiom und kein `sorry` vorkommt.

## Nächste Schritte

- Lesen Sie [Beweise, Taktiken und gewöhnlicher Code](../PROOFS_FOR_PROGRAMMERS.md) (auf Englisch), um zu sehen, wie jede Taktik gewöhnlichem `match`, Rekursion und Typumwandlungen entspricht und wie Beweise mit ausführbarem Code zusammenhängen.
- Die vollständige Syntax, Operatoren, `mutual`, `termination_by`, `partial def` und eine Liste der Taktiken finden Sie im [Sprachleitfaden](../LANGUAGE.md) (auf Englisch). Die genauen Regeln stehen in der [Spezifikation](../REFERENCE.md).
- Im [Taktik-Kochbuch](../TACTICS_COOKBOOK.md) (auf Englisch) schlagen Sie Taktiken nach der Form des Ziels nach.
- Lehnt der Kernel eine Definition oder einen Beweis ab, hilft die [Anleitung zu Kernel- und Typfehlern](../TROUBLESHOOTING.md) (auf Englisch).
- Mit `sbt "run verify-project . --strict --classical"` verifizieren Sie alle Dateien der Standardbibliothek und der Beispiele.
