# Visite guidée : vos 15 premières minutes avec Tautic

Bienvenue dans **Tautic**, un langage de programmation pratique et un vérificateur de programmes qui utilise la syntaxe à accolades de Scala 3, indépendante de l'indentation.

Vous n'avez **pas** besoin de connaître la théorie des types ni les méthodes formelles pour commencer à écrire des programmes vérifiés. Si vous avez déjà utilisé Scala, TypeScript, Rust, Kotlin ou Java, vous pouvez suivre cette visite en 15 minutes.

Tout le code de ce guide se trouve dans un seul fichier exécutable : `examples/BeginnerTour.taut`.

---

## 0. Lancer votre premier programme vérifié

La visite utilise les fichiers du dépôt. Pour écrire vos propres programmes, l'[installation en une commande](GETTING_STARTED.md) suffit.

Installez **JDK 25** et **sbt**, puis lancez la visite depuis la racine du dépôt. Le script de lancement compile Tautic à la première utilisation :

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

Vous verrez :

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

Vous préférez un IDE web dans le navigateur plutôt que le terminal ? Lancez **Tautic Studio** :

```bash
sbt "run studio"
```

Ouvrez ensuite `http://localhost:8080` et choisissez **Beginner's Tour** dans la liste des exemples.

---

## 1. Valeurs, fonctions, interpolation de chaînes et pipelines

Chaque fichier `.taut` est un module qui contient des fonctions ordinaires, des types de données et des propriétés vérifiées :

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // Évalue des expressions immédiatement, pendant la vérification :
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

Notes de syntaxe pour débuter :
- `BigInt` est l'entier signé de Tautic, exact et de précision arbitraire (`0z`, `42z`, `-10z`). Pour les entiers de taille fixe sur 32/64 bits avec contrôle des dépassements, consultez [Contrats, raffinements et entiers machine](../CONTRACTS.md) (en anglais).
- `s"Hello, ${name}!"` interpole des valeurs de type `String`, `BigInt`, `Bool` et `Int32`.
- `x |> f |> g` passe `x` à `f`, puis le résultat à `g` (équivalent à `g(f(x))`).
- `#eval` calcule n'importe quelle expression close directement dans le vérificateur.

---

## 2. Types de données (`enum`, `case class`) et `match` exhaustif

Modélisez votre domaine avec des types de données algébriques (`enum`) et des enregistrements immuables (`case class`) :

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

- `u.copy(tier = Tier.Pro, ...)` renvoie une copie dont les champs indiqués sont mis à jour, sans modifier `u`.
- Le compilateur vérifie que chaque `match` est **exhaustif** (`E071` / `K026`) : si vous ajoutez plus tard un cas à `Tier`, Tautic vous signale chaque `match` à mettre à jour.

---

## 3. Votre première propriété vérifiée par la machine (`= verify`)

Un test unitaire ne contrôle que quelques entrées. Une `property` vérifie un fait pour **toutes les entrées possibles**, et ce fait est contrôlé par le petit noyau de confiance de Tautic, **sans aucun axiome** :

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### Que se passe-t-il quand une propriété est FAUSSE ?

Essayez d'écrire une affirmation erronée, par exemple `(x <= 0z) === true` pour tout `x: BigInt` :

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Au lieu de se bloquer ou d'afficher une erreur obscure, le **chercheur de contre-exemples (CounterexampleFinder)** intégré à Tautic la réfute immédiatement avec l'erreur **`E090`** et un cas concret :

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

Avec **`#refute`**, vous pouvez même conserver des tests négatifs exécutables dans votre fichier `.taut` :

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. Des fonctions sûres avec `requires`, `ensures` et `@ground`

Vous pouvez ajouter des préconditions (`requires`) et des postconditions (`ensures`) directement à des fonctions ordinaires :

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

- Tautic **vérifie le contrat `ensures`** lorsqu'il contrôle `applyDiscount`, et **impose `requires`** à chaque appel (`E066` si l'appelant ne peut pas prouver la précondition).
- Avec `@ground`, l'implémentation de la fonction reste cachée lors des appels avec des arguments symboliques, et l'appelant reçoit automatiquement `applyDiscount_ensures`. Les appels avec des valeurs concrètes se calculent toujours directement avec `refl`, `#eval` et `tautic run` :

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// Une `property:` anonyme vérifie un exemple ponctuel sans inventer de nom :
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. Construire une machine à états vérifiée en 20 lignes (`machine`)

Beaucoup de bogues réels se cachent dans les transitions d'état : soldes négatifs, doubles remboursements, invariants rompus. Avec `machine`, vous déclarez l'état, les invariants et les actions dans un seul bloc :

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

Tautic génère et vérifie automatiquement, avec **0 axiome** :
- `PiggyBank_init` et `PiggyBank_init_valid` : l'état initial respecte l'invariant.
- `PiggyBank_deposit_preserves` et `PiggyBank_withdraw_preserves` : chaque action préserve l'invariant. Si vous retirez `amount <= saved`, `E090` détecte le bogue avec un contre-exemple concret.
- `PiggyBank_step`, `PiggyBank_run` et **`PiggyBank_always_valid`** : toute suite finie d'actions partant de `PiggyBank_init` préserve `PiggyBank_Inv`.

### Exposer votre machine vérifiée comme une API HTTP

Sans écrire une ligne de plus, vous pouvez lancer `PiggyBank` comme un service HTTP JSON accompagné d'un tableau de bord web interactif :

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

Ouvrez `http://127.0.0.1:8080` dans votre navigateur, ou appelez `GET /state`, `GET /spec` et `POST /action/deposit` avec `{"amount": 250}`.

---

## 6. Bloqué sur une preuve ? Utilisez `?hole` et `tautic synth`

Si vous ne savez pas comment terminer une preuve, laissez un trou `?todo` et demandez à Tautic de le remplir :

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

Tautic essaie plusieurs preuves candidates (`verify`, `verify { induct(...) }`, etc.), revérifie le fichier modifié avec le noyau de confiance, puis y écrit la preuve vérifiée. Si la propriété est fausse, il affiche un contre-exemple `E090`.

---

## 7. Exporter du code de production sans surcoût lié aux preuves

Une fois votre programme vérifié, extrayez-le vers **Scala 3, TypeScript, JavaScript, Haskell ou OCaml** :

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

Tous les invariants de `Prop`, les preuves de `ensures` et la spécification `PiggyBank_always_valid` sont **entièrement effacés** à l'extraction. Il reste du code de production sans dépendance et **sans aucun surcoût lié aux preuves à l'exécution**.

---

## Pour aller plus loin

| Objectif | Guide recommandé |
| --- | --- |
| Configurer Tautic Studio, le REPL et les outils de projet | [Prise en main](GETTING_STARTED.md) |
| Comprendre comment les preuves correspondent à des fonctions ordinaires | [Preuves, tactiques et code ordinaire](../PROOFS_FOR_PROGRAMMERS.md) (en anglais) |
| Apprendre `Int32`/`Int64`, les types raffinés `{ x: T \| P(x) }` et `assert` | [Contrats, raffinements et entiers machine](../CONTRACTS.md) (en anglais) |
| Suivre les effets de bord Console/FileSys/Fail avec `T + (Console, FileSys)!` | [Effets algébriques additifs](../EFFECTS.md) (en anglais) |
| Créer des applications web HTTP vérifiées avec la logique temporelle LTL | [Applications web vérifiées et logique temporelle](../WEB_APPS.md) (en anglais) |
| Explorer `@ground`, `E090`, `verify { ... }`, `synth --write` et RPC | [Langage de vérification conçu pour l'IA](../AI_NATIVE.md) (en anglais) |
