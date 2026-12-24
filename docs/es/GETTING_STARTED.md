# Primeros pasos

> **¿Es tu primera vez con Tautic?** Empieza por el [recorrido para principiantes (tus primeros 15 minutos)](TUTORIAL.md): ejecutarás `examples/BeginnerTour.taut`, escribirás contratos `@ground` y máquinas de estados con `machine`, y pondrás en marcha una API HTTP. Después, vuelve a esta guía más completa.

**Tautic** es un verificador de programas con tipos dependientes que usa la **sintaxis con llaves de Scala 3**, sin depender de la indentación. Escribes programas funcionales, demuestras propiedades que comprueba un pequeño **núcleo de confianza** y extraes código **Scala 3**, **TypeScript**, **JavaScript**, **Haskell** u **OCaml** sin las demostraciones, que no tienen ningún coste en tiempo de ejecución.

Para empezar basta con conocer lo básico de Scala, TypeScript, Rust o Haskell.

## 1. Instalación, línea de comandos y Tautic Studio

Para compilar Tautic desde el código fuente necesitas JDK 25 y `sbt`. Comprueba tu entorno con:

```bash
sbt test
```

Para verificar y ejecutar a diario, usa los scripts de inicio incluidos (`./bin/tautic` en macOS/Linux, `.\bin\tautic.cmd` en Windows):

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

Para explorar de forma interactiva, inicia el IDE web local integrado (Tautic Studio):

```bash
sbt "run studio"
```

Abre `http://localhost:8080` en el navegador. Studio ofrece:

- Un editor con la sintaxis con llaves de Scala 3 y verificación inmediata con el núcleo (`Ctrl+Enter`)
- Un informe del uso de axiomas (indica si la verificación estricta sin axiomas se cumple)
- Inspección de los huecos de una demostración (`?hole`), con los objetivos y sugerencias de tácticas
- Un árbol de demostración interactivo con ramas, para avanzar paso a paso y retroceder
- Un panel de extracción de código para Scala 3, TypeScript, JavaScript, Haskell y OCaml

## 2. Tipos de datos y funciones

Define tipos de datos con `enum` y funciones con `def`, usando bloques `{ ... }` explícitos:

```scala
import Prelude.*
import Nat.*

def doubleValue(number: Nat): Nat = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)` evalúa la expresión en el normalizador del núcleo (NbE: normalización por evaluación) y muestra `6`.

## 3. Estilos de demostración

En Tautic, una `property` no es un lenguaje matemático aparte: es una función pura normal cuyo tipo de retorno es una especificación (`Prop`). Un bloque de tácticas `by { ... }` ayuda a construir el cuerpo de esa función paso a paso, y el núcleo comprueba los tipos del resultado. Para comparar la misma demostración escrita directamente como `def` y con tácticas, consulta [Demostraciones, tácticas y código normal](../PROOFS_FOR_PROGRAMMERS.md) (en inglés).

Tautic admite varios estilos de demostración según la propiedad.

### Cálculo y automatización (`refl`, `decide`, `arith`, `auto`)

```scala
import Prelude.*
import Nat.*

property twoPlusTwo: 2 + 2 === 4 = by {
  refl
}

property rearrange(first: Nat, second: Nat, third: Nat):
  (first + second) + (third + 0) === third + (second + first) = by {
  arith
}
```

### Razonamiento ecuacional (`calc { ... }`)

Usa `calc` cuando quieras que cada paso algebraico intermedio quede explícito y legible:

```scala
import Prelude.*
import Nat.*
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

### Inducción estructural (`induction`)

```scala
import Prelude.*
import Nat.*

property addZeroRightDemo(value: Nat): value + 0 === value = by {
  induction(value) {
    case Zero => { refl }
    case Succ(pred, ih) => {
      rewrite(ih)
      refl
    }
  }
}
```

## 4. Inspecciona los objetivos con `?hole`

Coloca un hueco con nombre, como `?todo`, donde la demostración esté incompleta:

```scala
import Prelude.*
import Nat.*

property helpMe(left: Nat, right: Nat): left + right === right + left = by {
  ?todo
}
```

Ejecuta `sbt "run goals yourfile.taut"` (o pulsa `Ctrl+Enter` en Studio) para ver las hipótesis locales, el objetivo normalizado `⊢ ...` y las tácticas candidatas.

## 5. Extrae código verificado

Todo lo que pertenece a `Prop` (propiedades, `===`, `Sorted`, `Le`, `And`, `Or`) es evidencia de tiempo de compilación y se borra por completo durante la extracción:

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

La opción `--strict` garantiza que no haya ningún axioma ni ningún `sorry` en toda la cadena de dependencias.

## Siguientes pasos

- Lee [Demostraciones, tácticas y código normal](../PROOFS_FOR_PROGRAMMERS.md) (en inglés) para ver cómo cada táctica se corresponde con `match`, recursión y conversiones de tipo normales, y cómo se relacionan las demostraciones con el código ejecutable.
- Consulta la [Referencia del lenguaje](../LANGUAGE.md) (en inglés) para ver toda la sintaxis, los operadores, `mutual`, `termination_by`, `partial def` y la lista de tácticas.
- Usa el [Recetario de tácticas](../TACTICS_COOKBOOK.md) (en inglés) para buscar tácticas según la forma del objetivo.
- Consulta la [Guía de errores del núcleo y de tipos](../TROUBLESHOOTING.md) (en inglés) cuando el núcleo rechace una definición o una demostración.
- Ejecuta `sbt "run verify-project . --strict"` para verificar todos los archivos de la biblioteca estándar y de los ejemplos.
