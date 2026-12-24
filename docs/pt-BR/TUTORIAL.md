# Tour para iniciantes: seus primeiros 15 minutos com Tautic

Boas-vindas ao **Tautic**, uma linguagem de programação prática e um verificador de programas que usa a sintaxe com chaves do Scala 3, sem depender da indentação.

Você **não** precisa conhecer teoria de tipos nem métodos formais para começar a escrever programas verificados. Se já usou Scala, TypeScript, Rust, Kotlin ou Java, consegue acompanhar este tour em 15 minutos.

Todo o código deste guia está em um único arquivo executável: `examples/BeginnerTour.taut`.

---

## 0. Execute seu primeiro programa verificado

O tour usa os arquivos do repositório. Para escrever seus próprios programas, basta a [instalação com um único comando](GETTING_STARTED.md).

Instale o **JDK 25** e o **sbt** e execute o tour a partir da raiz do repositório. O script de inicialização compila o Tautic no primeiro uso:

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

Você verá:

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

Prefere uma IDE web no navegador em vez do terminal? Inicie o **Tautic Studio**:

```bash
sbt "run studio"
```

Depois abra `http://localhost:8080` e escolha **Beginner's Tour** na lista de exemplos.

---

## 1. Valores, funções, interpolação de strings e pipelines

Cada arquivo `.taut` é um módulo que contém funções comuns, tipos de dados e propriedades verificadas:

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // Avalia expressões imediatamente, durante a verificação:
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

Notas de sintaxe para quem está começando:
- `BigInt` é o inteiro com sinal do Tautic, exato e de precisão arbitrária (`0z`, `42z`, `-10z`). Para inteiros de tamanho fixo de 32/64 bits com verificação de overflow, consulte [Contratos, refinamentos e inteiros de máquina](../CONTRACTS.md) (em inglês).
- `s"Hello, ${name}!"` interpola valores dos tipos `String`, `BigInt`, `Bool` e `Int32`.
- `x |> f |> g` passa `x` para `f` e o resultado para `g` (equivale a `g(f(x))`).
- `#eval` calcula qualquer expressão fechada diretamente dentro do verificador.

---

## 2. Tipos de dados (`enum`, `case class`) e `match` exaustivo

Modele seu domínio com tipos de dados algébricos (`enum`) e registros imutáveis (`case class`):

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

- `u.copy(tier = Tier.Pro, ...)` devolve uma cópia com os campos indicados atualizados, sem modificar `u`.
- O compilador verifica se o `match` é **exaustivo** (`E071` / `K026`): se você adicionar um caso a `Tier` mais tarde, o Tautic aponta cada `match` que precisa ser atualizado.

---

## 3. Sua primeira propriedade verificada pela máquina (`= verify`)

Um teste unitário confere apenas algumas entradas. Uma `property` verifica um fato para **todas as entradas possíveis**, e essa verificação passa pelo pequeno núcleo confiável do Tautic, **sem nenhum axioma**:

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### O que acontece quando uma propriedade é FALSA?

Experimente escrever uma afirmação errada, como `(x <= 0z) === true` para todo `x: BigInt`:

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Em vez de travar ou mostrar um erro enigmático, o **buscador de contraexemplos (CounterexampleFinder)** embutido no Tautic refuta a afirmação imediatamente com o erro **`E090`** e um caso concreto:

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

Com **`#refute`**, você pode até manter testes negativos executáveis dentro do próprio arquivo `.taut`:

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. Funções seguras com `requires`, `ensures` e `@ground`

Você pode adicionar precondições (`requires`) e pós-condições (`ensures`) diretamente a funções comuns:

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

- O Tautic **verifica o contrato `ensures`** ao checar `applyDiscount` e **exige que `requires` seja cumprido** em cada chamada (`E066` se quem chama não conseguir provar a precondição).
- Com `@ground`, a implementação da função fica oculta em chamadas com argumentos simbólicos, que recebem `applyDiscount_ensures` automaticamente. Chamadas com valores concretos continuam sendo calculadas diretamente com `refl`, `#eval` e `tautic run`:

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// Uma `property:` anônima verifica exemplos pontuais sem inventar um nome:
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. Construa uma máquina de estados verificada em 20 linhas (`machine`)

Muitos bugs reais estão nas transições de estado: saldos negativos, reembolsos em dobro, invariantes quebrados. Com `machine`, você declara o estado, os invariantes e as ações em um único bloco:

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

O Tautic gera e verifica automaticamente, com **0 axiomas**:
- `PiggyBank_init` e `PiggyBank_init_valid`: o estado inicial satisfaz o invariante.
- `PiggyBank_deposit_preserves` e `PiggyBank_withdraw_preserves`: cada ação preserva o invariante. Se você remover `amount <= saved`, o `E090` encontra o bug com um contraexemplo concreto.
- `PiggyBank_step`, `PiggyBank_run` e **`PiggyBank_always_valid`**: qualquer sequência finita de ações a partir de `PiggyBank_init` preserva `PiggyBank_Inv`.

### Execute sua máquina verificada como uma API HTTP

Sem escrever mais nenhum código, você pode executar `PiggyBank` como um serviço HTTP com JSON e um painel web interativo:

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

Abra `http://127.0.0.1:8080` no navegador ou chame `GET /state`, `GET /spec` e `POST /action/deposit` com `{"amount": 250}`.

---

## 6. Travou em uma prova? Use `?hole` e `tautic synth`

Se você não sabe como terminar uma prova, deixe uma lacuna `?todo` e peça ao Tautic para preenchê-la:

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

O Tautic testa várias provas candidatas (`verify`, `verify { induct(...) }` etc.), verifica novamente o arquivo modificado com o núcleo confiável e grava nele a prova verificada. Se a propriedade for falsa, ele mostra um contraexemplo `E090`.

---

## 7. Exporte código de produção sem custo das provas

Depois de verificar o programa, extraia-o para **Scala 3, TypeScript, JavaScript, Haskell ou OCaml**:

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

Todos os invariantes de `Prop`, as provas de `ensures` e a especificação `PiggyBank_always_valid` são **totalmente apagados** na extração. O que resta é código de produção sem dependências e **sem nenhum custo das provas em tempo de execução**.

---

## Próximas leituras

| Objetivo | Guia recomendado |
| --- | --- |
| Configurar o Tautic Studio, o REPL e as ferramentas de projeto | [Primeiros passos](GETTING_STARTED.md) |
| Entender como as provas correspondem a funções comuns | [Provas, táticas e código comum](../PROOFS_FOR_PROGRAMMERS.md) (em inglês) |
| Aprender `Int32`/`Int64`, tipos de refinamento `{ x: T \| P(x) }` e `assert` | [Contratos, refinamentos e inteiros de máquina](../CONTRACTS.md) (em inglês) |
| Rastrear os efeitos colaterais Console/FileSys/Fail com `T + (Console, FileSys)!` | [Efeitos algébricos aditivos](../EFFECTS.md) (em inglês) |
| Criar aplicações web HTTP verificadas com lógica temporal LTL | [Aplicações web verificadas e lógica temporal](../WEB_APPS.md) (em inglês) |
| Explorar `@ground`, `E090`, `verify { ... }`, `synth --write` e RPC | [Linguagem de verificação nativa para IA](../AI_NATIVE.md) (em inglês) |
