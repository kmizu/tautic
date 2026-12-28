# Prise en main

> **Vous découvrez Tautic ?** Commencez par la [visite guidée (vos 15 premières minutes)](TUTORIAL.md) : vous y lancerez `examples/BeginnerTour.taut`, écrirez des contrats `@ground` et des machines à états avec `machine`, et mettrez en service une API HTTP. Revenez ensuite à ce guide plus complet.

**Tautic** est un vérificateur de programmes à types dépendants qui utilise la **syntaxe à accolades de Scala 3**, indépendante de l'indentation. Vous écrivez des programmes fonctionnels, vous prouvez des propriétés contrôlées par un petit **noyau de confiance**, puis vous extrayez du code **Scala 3**, **TypeScript**, **JavaScript**, **Haskell** ou **OCaml** débarrassé des preuves, sans aucun surcoût à l'exécution.

Des bases en Scala, TypeScript, Rust ou Haskell suffisent pour commencer.

## 1. Installation, ligne de commande et Tautic Studio

Une seule commande installe Tautic pour l'utilisateur actuel. Java est inclus : il n'y a rien à installer au préalable.

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

Ouvrez un nouveau terminal et créez votre premier programme :

```bash
tautic init hello
cd hello
tautic run
```

| Objectif | Marche à suivre |
| --- | --- |
| Mettre à jour | Relancez la même commande |
| Choisir une version | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --version X.Y.Z`. Dans PowerShell, définissez d'abord `$env:TAUTIC_VERSION` |
| Désinstaller sous macOS / Linux | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --uninstall` |
| Désinstaller sous Windows | Supprimez `%USERPROFILE%\.tautic` et retirez son dossier `bin` du PATH de l'utilisateur |
| Utiliser Scoop | `scoop install https://github.com/kmizu/tautic/releases/latest/download/tautic.json` |

Les fichiers sont placés dans `~/.tautic`, dont le répertoire `bin` est ajouté au PATH. Le programme d'installation vérifie le téléchargement avec SHA-256. Des paquets existent pour Linux (x64, arm64, glibc), macOS (Apple Silicon, Intel) et Windows (x64). Sur d'autres systèmes, comme Alpine Linux, installez JDK 25 et utilisez `tautic-cli` depuis la [page des versions](https://github.com/kmizu/tautic/releases). `tautic doctor` vérifie l'installation. Pour produire des exécutables natifs, il faut aussi un compilateur C : `tautic toolchain install` en télécharge un (environ 100 Mo, à partir de la version 0.1.10).

### Compiler à partir des sources

Pour compiler Tautic à partir des sources, il faut JDK 25 et `sbt`. Vérifiez votre environnement avec :

```bash
sbt test
```

Pour vérifier et exécuter vos programmes au quotidien, utilisez les scripts de lancement fournis (`./bin/tautic` sous macOS/Linux, `.\bin\tautic.cmd` sous Windows) :

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

Pour explorer de façon interactive, lancez l'IDE web local intégré (Tautic Studio) :

```bash
sbt "run studio"
```

Ouvrez `http://localhost:8080` dans votre navigateur. Studio propose :

- Un éditeur pour la syntaxe à accolades de Scala 3, avec vérification immédiate par le noyau (`Ctrl+Enter`)
- Un rapport sur l'utilisation des axiomes (indique si la vérification stricte sans axiome est respectée)
- L'inspection des trous d'une preuve (`?hole`), avec les buts et des suggestions de tactiques
- Un arbre de preuve interactif à branches, pour avancer pas à pas et revenir en arrière
- Un panneau d'extraction de code pour Scala 3, TypeScript, JavaScript, Haskell et OCaml

## 2. Types de données et fonctions

Définissez des types de données avec `enum` et des fonctions avec `def`, dans des blocs `{ ... }` explicites :

```scala
import Prelude.*
import BigUInt.*

def doubleValue(number: BigUInt): BigUInt = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)` évalue l'expression dans le normaliseur du noyau (NbE : normalisation par évaluation) et affiche `6`.

## 3. Styles de preuve

Dans Tautic, une `property` n'est pas un langage mathématique à part : c'est une fonction pure ordinaire dont le type de retour est une spécification (`Prop`). Un bloc de tactiques `by { ... }` aide à construire le corps de cette fonction étape par étape, puis le noyau contrôle le type du résultat. Pour comparer la même preuve écrite directement avec `def` et avec des tactiques, consultez [Preuves, tactiques et code ordinaire](../PROOFS_FOR_PROGRAMMERS.md) (en anglais).

Tautic propose plusieurs styles de preuve selon la propriété.

### Calcul et automatisation (`refl`, `decide`, `arith`, `auto`)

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

### Raisonnement équationnel (`calc { ... }`)

Utilisez `calc` lorsque vous voulez que chaque étape algébrique intermédiaire reste explicite et lisible :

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

### Récurrence structurelle (`induction`)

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

## 4. Examiner les buts avec `?hole`

Placez un trou nommé, comme `?todo`, là où une preuve est incomplète :

```scala
import Prelude.*
import BigUInt.*

property helpMe(left: BigUInt, right: BigUInt): left + right === right + left = by {
  ?todo
}
```

Exécutez `sbt "run goals yourfile.taut"` (ou appuyez sur `Ctrl+Enter` dans Studio) pour voir les hypothèses locales, le but normalisé `⊢ ...` et les tactiques candidates.

## 5. Extraire du code vérifié

Tout ce qui appartient à `Prop` (propriétés, `===`, `Sorted`, `Le`, `And`, `Or`) est une justification utilisée à la compilation, entièrement effacée à l'extraction :

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

L'option `--strict` garantit qu'aucun axiome ni aucun `sorry` n'apparaît dans toute la chaîne de dépendances.

## Étapes suivantes

- Lisez [Preuves, tactiques et code ordinaire](../PROOFS_FOR_PROGRAMMERS.md) (en anglais) pour voir comment chaque tactique correspond à un `match`, à une récursion ou à une conversion de type ordinaires, et comment les preuves se rattachent au code exécutable.
- Consultez le [guide du langage](../LANGUAGE.md) (en anglais) pour la syntaxe complète, les opérateurs, `mutual`, `termination_by`, `partial def` et la liste des tactiques. Les règles exactes se trouvent dans la [spécification](../REFERENCE.md).
- Utilisez le [Recueil de tactiques](../TACTICS_COOKBOOK.md) (en anglais) pour trouver une tactique selon la forme du but.
- Consultez le [Guide des erreurs du noyau et de typage](../TROUBLESHOOTING.md) (en anglais) lorsque le noyau rejette une définition ou une preuve.
- Exécutez `sbt "run verify-project . --strict --classical"` pour vérifier tous les fichiers de la bibliothèque standard et des exemples.
