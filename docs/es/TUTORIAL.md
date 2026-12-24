# Recorrido para principiantes: tus primeros 15 minutos con Tautic

Te damos la bienvenida a **Tautic**, un lenguaje de programación práctico y verificador de programas que usa la sintaxis con llaves de Scala 3, sin depender de la indentación.

**No** necesitas conocer la teoría de tipos ni los métodos formales para empezar a escribir programas verificados. Si alguna vez has usado Scala, TypeScript, Rust, Kotlin o Java, puedes seguir este recorrido en 15 minutos.

Todo el código de esta guía está en un único archivo ejecutable: `examples/BeginnerTour.taut`.

---

## 0. Ejecuta tu primer programa verificado

El recorrido usa los archivos del repositorio. Para escribir tus propios programas basta con la [instalación de un solo comando](GETTING_STARTED.md).

Instala **JDK 25** y **sbt**, y ejecuta el recorrido desde la raíz del repositorio. El script de inicio compila Tautic la primera vez que lo usas:

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

Verás lo siguiente:

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

¿Prefieres un IDE web en el navegador en lugar de la terminal? Inicia **Tautic Studio**:

```bash
sbt "run studio"
```

Después abre `http://localhost:8080` y elige **Beginner's Tour** en la lista de ejemplos.

---

## 1. Valores, funciones, interpolación de cadenas y pipelines

Cada archivo `.taut` es un módulo que contiene funciones normales, tipos de datos y propiedades verificadas:

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // Evalúa expresiones de inmediato, durante la comprobación:
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

Notas de sintaxis para empezar:
- `BigInt` es el entero con signo de Tautic, exacto y de precisión arbitraria (`0z`, `42z`, `-10z`). Para enteros de tamaño fijo de 32/64 bits con comprobación de desbordamiento, consulta [Contratos, refinamientos y enteros de máquina](../CONTRACTS.md) (en inglés).
- `s"Hello, ${name}!"` interpola valores de tipo `String`, `BigInt`, `Bool` e `Int32`.
- `x |> f |> g` pasa `x` a `f` y el resultado a `g` (equivale a `g(f(x))`).
- `#eval` calcula cualquier expresión cerrada directamente dentro del verificador.

---

## 2. Tipos de datos (`enum`, `case class`) y `match` exhaustivo

Modela tu dominio con tipos de datos algebraicos (`enum`) y registros inmutables (`case class`):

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

- `u.copy(tier = Tier.Pro, ...)` devuelve una copia con los campos indicados actualizados, sin modificar `u`.
- El compilador comprueba que `match` sea **exhaustivo** (`E071` / `K026`): si más adelante añades un caso a `Tier`, Tautic te indica cada `match` que debes actualizar.

---

## 3. Tu primera propiedad comprobada por la máquina (`= verify`)

Una prueba unitaria solo comprueba unas pocas entradas. Una `property` verifica un hecho para **todas las entradas posibles**, y lo comprueba con el pequeño núcleo de confianza de Tautic, **sin axiomas**:

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### ¿Qué pasa cuando una propiedad es FALSA?

Prueba a escribir una afirmación errónea, como que `(x <= 0z) === true` para todo `x: BigInt`:

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

En lugar de quedarse bloqueado o mostrar un error críptico, el **buscador de contraejemplos (CounterexampleFinder)** integrado en Tautic la refuta de inmediato con el error **`E090`** y un caso concreto:

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

Con **`#refute`** puedes incluso guardar pruebas negativas ejecutables dentro de tu archivo `.taut`:

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. Funciones seguras con `requires`, `ensures` y `@ground`

Puedes añadir precondiciones (`requires`) y postcondiciones (`ensures`) directamente a funciones normales:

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

- Tautic **verifica el contrato `ensures`** al comprobar `applyDiscount` y **exige que se cumpla `requires`** en cada llamada (`E066` si quien llama no puede demostrar la precondición).
- Al marcar una función con `@ground`, su implementación queda oculta en las llamadas con argumentos simbólicos, que reciben automáticamente `applyDiscount_ensures`. Las llamadas con valores concretos se siguen calculando directamente con `refl`, `#eval` y `tautic run`:

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// Una `property:` anónima verifica ejemplos puntuales sin inventar un nombre:
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. Construye una máquina de estados verificada en 20 líneas (`machine`)

Muchos errores reales están en las transiciones de estado: saldos negativos, reembolsos duplicados, invariantes rotos. Con `machine` declaras el estado, los invariantes y las acciones en un solo bloque:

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

Tautic genera y verifica automáticamente, con **0 axiomas**:
- `PiggyBank_init` y `PiggyBank_init_valid`: el estado inicial cumple el invariante.
- `PiggyBank_deposit_preserves` y `PiggyBank_withdraw_preserves`: cada acción conserva el invariante. Si quitas `amount <= saved`, `E090` detecta el error con un contraejemplo concreto.
- `PiggyBank_step`, `PiggyBank_run` y **`PiggyBank_always_valid`**: cualquier secuencia finita de acciones que parta de `PiggyBank_init` conserva `PiggyBank_Inv`.

### Ejecuta tu máquina verificada como una API HTTP

Sin escribir más código, puedes ejecutar `PiggyBank` como un servicio HTTP con JSON y un panel web interactivo:

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

Abre `http://127.0.0.1:8080` en el navegador, o llama a `GET /state`, `GET /spec` y `POST /action/deposit` con `{"amount": 250}`.

---

## 6. ¿Atascado en una demostración? Usa `?hole` y `tautic synth`

Si no sabes cómo terminar una demostración, deja un hueco `?todo` y pide a Tautic que lo complete:

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

Tautic prueba varias demostraciones candidatas (`verify`, `verify { induct(...) }`, etc.), vuelve a verificar el archivo modificado con el núcleo de confianza y escribe en él la demostración verificada. Si la propiedad es falsa, muestra un contraejemplo `E090`.

---

## 7. Exporta código de producción sin coste por las demostraciones

Una vez verificado, extrae tu programa a **Scala 3, TypeScript, JavaScript, Haskell u OCaml**:

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

Todos los invariantes de `Prop`, las demostraciones de `ensures` y la especificación `PiggyBank_always_valid` se **borran por completo** durante la extracción. Queda código de producción sin dependencias y **sin ningún coste de las demostraciones en tiempo de ejecución**.

---

## Cómo seguir

| Objetivo | Guía recomendada |
| --- | --- |
| Configurar Tautic Studio, el REPL y las herramientas de proyecto | [Primeros pasos](GETTING_STARTED.md) |
| Entender cómo se corresponden las demostraciones con funciones normales | [Demostraciones, tácticas y código normal](../PROOFS_FOR_PROGRAMMERS.md) (en inglés) |
| Aprender `Int32`/`Int64`, los tipos de refinamiento `{ x: T \| P(x) }` y `assert` | [Contratos, refinamientos y enteros de máquina](../CONTRACTS.md) (en inglés) |
| Controlar los efectos secundarios Console/FileSys/Fail con `T + (Console, FileSys)!` | [Efectos algebraicos aditivos](../EFFECTS.md) (en inglés) |
| Crear aplicaciones web HTTP verificadas con lógica temporal LTL | [Aplicaciones web verificadas y lógica temporal](../WEB_APPS.md) (en inglés) |
| Explorar `@ground`, `E090`, `verify { ... }`, `synth --write` y RPC | [Lenguaje de verificación nativo para IA](../AI_NATIVE.md) (en inglés) |
