# Einsteigertour: Ihre ersten 15 Minuten mit Tautic

Willkommen bei **Tautic**, einer praxistauglichen Programmiersprache und einem Programmverifizierer mit der Klammersyntax von Scala 3, unabhängig von Einrückungen.

Sie brauchen **keine** Vorkenntnisse in Typtheorie oder formalen Methoden, um verifizierte Programme in Tautic zu schreiben. Wenn Sie schon einmal Scala, TypeScript, Rust, Kotlin oder Java benutzt haben, schaffen Sie diese Tour in 15 Minuten.

Der gesamte Code dieser Anleitung steht in einer einzigen ausführbaren Datei: `examples/BeginnerTour.taut`.

---

## 0. Das erste verifizierte Programm ausführen

Die Tour verwendet die Dateien des Repositorys. Für eigene Programme genügt die [Installation mit einem Befehl](GETTING_STARTED.md).

Installieren Sie **JDK 25** und **sbt** und starten Sie die Tour im Wurzelverzeichnis des Repositorys. Das Startskript baut Tautic bei der ersten Verwendung:

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

Sie sehen:

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

Lieber eine Web-IDE im Browser statt des Terminals? Starten Sie **Tautic Studio**:

```bash
sbt "run studio"
```

Öffnen Sie dann `http://localhost:8080` und wählen Sie in der Beispielliste **Beginner's Tour**.

---

## 1. Werte, Funktionen, String-Interpolation und Pipelines

Jede `.taut`-Datei ist ein Modul mit gewöhnlichen Funktionen, Datentypen und verifizierten Eigenschaften:

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // Ausdrücke sofort beim Prüfen auswerten:
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

Wichtige Syntax für den Einstieg:
- `BigInt` ist Tautics exakte vorzeichenbehaftete Ganzzahl mit beliebiger Genauigkeit (`0z`, `42z`, `-10z`). Ganzzahlen fester Breite mit 32/64 Bit und Überlaufprüfung finden Sie unter [Verträge, Verfeinerungstypen und Maschinenzahlen](../CONTRACTS.md) (auf Englisch).
- `s"Hello, ${name}!"` fügt Werte der Typen `String`, `BigInt`, `Bool` und `Int32` ein.
- `x |> f |> g` übergibt `x` an `f` und das Ergebnis an `g` (gleichbedeutend mit `g(f(x))`).
- `#eval` berechnet jeden geschlossenen Ausdruck direkt im Verifizierer.

---

## 2. Datentypen (`enum`, `case class`) und vollständiges `match`

Modellieren Sie Ihre Domäne mit algebraischen Datentypen (`enum`) und unveränderlichen Datensätzen (`case class`):

```tautic
enum Tier {
  case Free
  case Pro
}

case class User(name: String, tier: Tier, points: BigInt)

def upgradeUser(u: User): User = {
  u.copy(tier = Tier.Pro, points = u.points + 100z)
}

def tierLabel(t: Tier): String = {
  t match {
    case Tier.Free => "Free"
    case Tier.Pro  => "Pro"
  }
}
```

- `u.copy(tier = Tier.Pro, ...)` liefert eine Kopie mit den geänderten Feldern, ohne `u` zu verändern.
- Der Compiler prüft, ob `match` **alle Fälle abdeckt** (`E071` / `K026`). Wenn Sie `Tier` später um einen Fall erweitern, nennt Tautic Ihnen jedes `match`, das angepasst werden muss.

---

## 3. Die erste maschinell geprüfte Eigenschaft (`= verify`)

Unit-Tests prüfen nur eine Handvoll Eingaben. Eine `property` verifiziert eine Aussage für **alle möglichen Eingaben**. Geprüft wird sie von Tautics kleinem vertrauenswürdigen Kernel, ganz **ohne Axiome**:

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### Was passiert, wenn eine Eigenschaft FALSCH ist?

Schreiben Sie versuchsweise eine falsche Behauptung, etwa `(x <= 0z) === true` für alle `x: BigInt`:

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Tautic bleibt weder hängen noch gibt es eine rätselhafte Fehlermeldung aus. Die eingebaute **Gegenbeispielsuche (CounterexampleFinder)** widerlegt die Behauptung sofort mit dem Fehler **`E090`** und einem konkreten Gegenbeispiel:

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

Mit **`#refute`** können Sie solche Negativtests sogar ausführbar in Ihrer `.taut`-Datei behalten:

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. Sichere Funktionen mit `requires`, `ensures` und `@ground`

Vorbedingungen (`requires`) und Nachbedingungen (`ensures`) lassen sich direkt an gewöhnliche Funktionen anfügen:

```tautic
@ground
def applyDiscount(price: BigInt, discount: BigInt): BigInt
  requires (0z <= price)
  requires (0z <= discount)
  requires (discount <= price)
  ensures  (finalPrice => (0z <= finalPrice) and (finalPrice <= price)) = {
  price - discount
}
```

- Tautic **verifiziert den `ensures`-Vertrag**, wenn es `applyDiscount` prüft, und **erzwingt `requires`** bei jedem Aufruf (`E066`, wenn der Aufrufer die Vorbedingung nicht beweisen kann).
- Mit `@ground` bleibt die Implementierung einer Funktion bei Aufrufen mit symbolischen Argumenten verborgen. Der Aufrufer erhält stattdessen automatisch `applyDiscount_ensures`. Aufrufe mit konkreten Werten werden weiterhin direkt über `refl`, `#eval` und `tautic run` berechnet:

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// Eine anonyme `property:` verifiziert einmalige Beispiele ohne eigenen Namen:
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. Ein verifizierter Zustandsautomat in 20 Zeilen (`machine`)

Viele Fehler aus der Praxis stecken in Zustandsübergängen: negative Kontostände, doppelte Erstattungen, verletzte Invarianten. Mit `machine` deklarieren Sie Zustand, Invarianten und Aktionen in einem Block:

```tautic
machine PiggyBank {
  state {
    saved: BigInt = 0z
    goal: BigInt = 500z
  }

  invariant {
    0z <= saved
    0z <= goal
  }

  action deposit(amount: BigInt) {
    if (0z < amount) {
      state.copy(saved = saved + amount)
    } else {
      state
    }
  }

  action withdraw(amount: BigInt) {
    if ((0z < amount) && (amount <= saved)) {
      state.copy(saved = saved - amount)
    } else {
      state
    }
  }
}
```

Tautic erzeugt und verifiziert daraus automatisch, mit **0 Axiomen**:
- `PiggyBank_init` und `PiggyBank_init_valid`: Der Anfangszustand erfüllt die Invariante.
- `PiggyBank_deposit_preserves` und `PiggyBank_withdraw_preserves`: Jede Aktion erhält die Invariante. Entfernen Sie `amount <= saved`, findet `E090` den Fehler mit einem konkreten Gegenbeispiel.
- `PiggyBank_step`, `PiggyBank_run` und **`PiggyBank_always_valid`**: Jede endliche Folge von Aktionen ab `PiggyBank_init` erhält `PiggyBank_Inv`.

### Den verifizierten Automaten als HTTP-API bereitstellen

Ohne eine weitere Zeile Code läuft `PiggyBank` als HTTP-JSON-Dienst mit interaktivem Web-Dashboard:

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

Öffnen Sie `http://127.0.0.1:8080` im Browser, oder rufen Sie `GET /state`, `GET /spec` und `POST /action/deposit` mit `{"amount": 250}` auf.

---

## 6. Ein Beweis klemmt? `?hole` und `tautic synth` helfen

Wenn Sie nicht wissen, wie ein Beweis zu Ende geht, setzen Sie eine Lücke `?todo` ein und lassen Sie Tautic sie füllen:

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

Tautic probiert mehrere Beweiskandidaten aus (`verify`, `verify { induct(...) }` usw.), prüft die geänderte Datei erneut mit dem vertrauenswürdigen Kernel und schreibt den verifizierten Beweis in Ihre Datei zurück. Ist die Eigenschaft falsch, meldet es ein `E090`-Gegenbeispiel.

---

## 7. Produktionscode ohne Mehraufwand für Beweise exportieren

Nach der Verifikation extrahieren Sie Ihr Programm nach **Scala 3, TypeScript, JavaScript, Haskell oder OCaml**:

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

Alle Invarianten aus `Prop`, alle `ensures`-Beweise und die Spezifikation `PiggyBank_always_valid` werden bei der Extraktion **vollständig entfernt**. Übrig bleibt Produktionscode ohne Abhängigkeiten und **ohne Mehraufwand für Beweise zur Laufzeit**.

---

## Wie es weitergeht

| Ziel | Empfohlene Anleitung |
| --- | --- |
| Tautic Studio, REPL und Projektwerkzeuge einrichten | [Erste Schritte](GETTING_STARTED.md) |
| Verstehen, wie Beweise gewöhnlichen Funktionen entsprechen | [Beweise, Taktiken und gewöhnlicher Code](../PROOFS_FOR_PROGRAMMERS.md) (auf Englisch) |
| `Int32`/`Int64`, Verfeinerungstypen `{ x: T \| P(x) }` und `assert` kennenlernen | [Verträge, Verfeinerungstypen und Maschinenzahlen](../CONTRACTS.md) (auf Englisch) |
| Seiteneffekte wie Console/FileSys/Fail mit `T + (Console, FileSys)!` erfassen | [Additive algebraische Effekte](../EFFECTS.md) (auf Englisch) |
| Verifizierte HTTP-Webanwendungen mit temporaler Logik (LTL) bauen | [Verifizierte Webanwendungen und temporale Logik](../WEB_APPS.md) (auf Englisch) |
| `@ground`, `E090`, `verify { ... }`, `synth --write` und RPC erkunden | [Verifikationssprache für KI](../AI_NATIVE.md) (auf Englisch) |
