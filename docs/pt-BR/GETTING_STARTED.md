# Primeiros passos

> **É sua primeira vez com o Tautic?** Comece pelo [tour para iniciantes (seus primeiros 15 minutos)](TUTORIAL.md): você vai executar `examples/BeginnerTour.taut`, escrever contratos `@ground` e máquinas de estados com `machine` e colocar uma API HTTP no ar. Depois, volte para este guia mais completo.

**Tautic** é um verificador de programas com tipos dependentes que usa a **sintaxe com chaves do Scala 3**, sem depender da indentação. Você escreve programas funcionais, prova propriedades conferidas por um pequeno **núcleo confiável** e extrai código **Scala 3**, **TypeScript**, **JavaScript**, **Haskell** ou **OCaml** sem as provas, que não têm nenhum custo em tempo de execução.

Conhecimentos básicos de Scala, TypeScript, Rust ou Haskell são suficientes para começar.

## 1. Instalação, linha de comando e Tautic Studio

Um único comando instala o Tautic para o usuário atual. O Java já vem incluído, então você não precisa instalar nada antes.

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

Abra um novo terminal e crie seu primeiro programa:

```bash
tautic init hello
cd hello
tautic run
```

| Objetivo | Como fazer |
| --- | --- |
| Atualizar | Execute o mesmo comando novamente |
| Escolher uma versão | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --version X.Y.Z`. No PowerShell, defina antes `$env:TAUTIC_VERSION` |
| Desinstalar no macOS / Linux | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --uninstall` |
| Desinstalar no Windows | Apague `%USERPROFILE%\.tautic` e remova a pasta `bin` dele do PATH do usuário |
| Usar o Scoop | `scoop install https://github.com/kmizu/tautic/releases/latest/download/tautic.json` |

Os arquivos ficam em `~/.tautic`, e o diretório `bin` dele é adicionado ao PATH. O instalador verifica o download com SHA-256. Há pacotes para Linux (x64, arm64, glibc), macOS (Apple Silicon, Intel) e Windows (x64). Em outros sistemas, como o Alpine Linux, instale o JDK 25 e use o `tautic-cli` da [página de versões](https://github.com/kmizu/tautic/releases). `tautic doctor` verifica a instalação. Para gerar executáveis nativos, você também precisa de um compilador C: `tautic toolchain install` baixa um (cerca de 100 MB, a partir da versão 0.1.10).

### Compilar a partir do código-fonte

Para compilar o Tautic a partir do código-fonte, você precisa do JDK 25 e do `sbt`. Verifique seu ambiente com:

```bash
sbt test
```

Para verificar e executar no dia a dia, use os scripts de inicialização incluídos (`./bin/tautic` no macOS/Linux, `.\bin\tautic.cmd` no Windows):

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

Para explorar de forma interativa, inicie a IDE web local embutida (Tautic Studio):

```bash
sbt "run studio"
```

Abra `http://localhost:8080` no navegador. O Studio oferece:

- Um editor para a sintaxe com chaves do Scala 3, com verificação imediata pelo núcleo (`Ctrl+Enter`)
- Um relatório do uso de axiomas (mostra se a verificação estrita sem axiomas foi atendida)
- Inspeção das lacunas de uma prova (`?hole`), com os objetivos e sugestões de táticas
- Uma árvore de prova interativa com ramificações, para avançar passo a passo e voltar atrás
- Um painel de extração de código para Scala 3, TypeScript, JavaScript, Haskell e OCaml

## 2. Tipos de dados e funções

Defina tipos de dados com `enum` e funções com `def`, usando blocos `{ ... }` explícitos:

```scala
import Prelude.*
import BigUInt.*

def doubleValue(number: BigUInt): BigUInt = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)` avalia a expressão no normalizador do núcleo (NbE: normalização por avaliação) e mostra `6`.

## 3. Estilos de prova

No Tautic, uma `property` não é uma linguagem matemática à parte: é uma função pura comum cujo tipo de retorno é uma especificação (`Prop`). Um bloco de táticas `by { ... }` ajuda a construir o corpo dessa função passo a passo, e o núcleo verifica os tipos do resultado. Para comparar a mesma prova escrita diretamente como `def` e com táticas, consulte [Provas, táticas e código comum](../PROOFS_FOR_PROGRAMMERS.md) (em inglês).

O Tautic oferece vários estilos de prova, conforme a propriedade.

### Cálculo e automação (`refl`, `decide`, `arith`, `auto`)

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

### Raciocínio equacional (`calc { ... }`)

Use `calc` quando quiser que cada passo algébrico intermediário fique explícito e legível:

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

### Indução estrutural (`induction`)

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

## 4. Inspecione os objetivos com `?hole`

Coloque uma lacuna com nome, como `?todo`, onde a prova estiver incompleta:

```scala
import Prelude.*
import BigUInt.*

property helpMe(left: BigUInt, right: BigUInt): left + right === right + left = by {
  ?todo
}
```

Execute `sbt "run goals yourfile.taut"` (ou pressione `Ctrl+Enter` no Studio) para ver as hipóteses locais, o objetivo normalizado `⊢ ...` e as táticas candidatas.

## 5. Extraia código verificado

Tudo o que pertence a `Prop` (propriedades, `===`, `Sorted`, `Le`, `And`, `Or`) é evidência de tempo de compilação e é totalmente apagado na extração:

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

A opção `--strict` garante que não haja nenhum axioma nem nenhum `sorry` em toda a cadeia de dependências.

## Próximos passos

- Leia [Provas, táticas e código comum](../PROOFS_FOR_PROGRAMMERS.md) (em inglês) para ver como cada tática corresponde a `match`, recursão e conversões de tipo comuns, e como as provas se ligam ao código executável.
- Consulte o [guia da linguagem](../LANGUAGE.md) (em inglês) para ver a sintaxe completa, os operadores, `mutual`, `termination_by`, `partial def` e a lista de táticas. As regras exatas estão na [especificação](../REFERENCE.md).
- Use o [Livro de receitas de táticas](../TACTICS_COOKBOOK.md) (em inglês) para buscar táticas pela forma do objetivo.
- Consulte o [Guia de erros do núcleo e de tipos](../TROUBLESHOOTING.md) (em inglês) quando o núcleo rejeitar uma definição ou uma prova.
- Execute `sbt "run verify-project . --strict --classical"` para verificar todos os arquivos da biblioteca padrão e dos exemplos.
