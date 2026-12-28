# 시작하기

> **Tautic이 처음이신가요?** 먼저 [입문 투어(처음 15분)](TUTORIAL.md)를 따라 `examples/BeginnerTour.taut`를 실행하고, `@ground` 계약과 `machine` 상태 기계를 작성하고, HTTP API를 띄워 보세요. 그다음 아래의 전체 설명을 읽는 것이 좋습니다.

**Tautic**은 들여쓰기에 의존하지 않는 **Scala 3 중괄호 문법**을 사용하는 의존 타입 프로그램 검증기입니다. 함수형 프로그램을 작성하고, 작은 **신뢰 커널**이 검사하는 성질을 증명하고, 증명을 지운 **Scala 3**, **TypeScript**, **JavaScript**, **Haskell**, **OCaml** 코드를 추출합니다. 실행 시 증명 비용은 없습니다.

Scala, TypeScript, Rust, Haskell 중 하나를 기본적으로 알고 있으면 충분히 시작할 수 있습니다.

## 1. 설치, 명령줄 도구, Tautic Studio

명령 하나로 현재 사용자에게 Tautic을 설치할 수 있습니다. Java가 포함되어 있으므로 미리 설치할 것은 없습니다.

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

새 터미널을 열고 첫 프로그램을 만듭니다.

```bash
tautic init hello
cd hello
tautic run
```

| 하려는 일 | 방법 |
| --- | --- |
| 업데이트 | 같은 명령을 다시 실행합니다 |
| 버전 지정 | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --version X.Y.Z`. PowerShell에서는 먼저 `$env:TAUTIC_VERSION`을 설정합니다 |
| macOS / Linux에서 제거 | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --uninstall` |
| Windows에서 제거 | `%USERPROFILE%\.tautic` 폴더를 삭제하고 사용자 PATH에서 그 안의 `bin`을 지웁니다 |
| Scoop 사용 | `scoop install https://github.com/kmizu/tautic/releases/latest/download/tautic.json` |

파일은 `~/.tautic`에 설치되고, 그 안의 `bin` 디렉터리가 PATH에 추가됩니다. 설치 스크립트는 내려받은 파일을 SHA-256으로 확인합니다. Linux(x64, arm64, glibc), macOS(Apple Silicon, Intel), Windows(x64)를 지원합니다. Alpine Linux 같은 다른 시스템에서는 JDK 25를 설치하고 [릴리스 페이지](https://github.com/kmizu/tautic/releases)의 `tautic-cli`를 사용하세요. `tautic doctor`로 설치 상태를 확인할 수 있습니다. 네이티브 실행 파일을 만들려면 C 컴파일러도 필요합니다. `tautic toolchain install`로 내려받을 수 있습니다(약 100MB, 버전 0.1.10부터).

### 소스에서 빌드하기

소스에서 Tautic을 빌드하려면 JDK 25와 `sbt`가 필요합니다. 다음 명령으로 환경을 확인합니다.

```bash
sbt test
```

평소의 검증과 실행에는 함께 제공되는 실행 스크립트를 사용합니다(macOS/Linux는 `./bin/tautic`, Windows는 `.\bin\tautic.cmd`).

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

대화식으로 살펴보려면 내장된 로컬 웹 IDE(Tautic Studio)를 실행합니다.

```bash
sbt "run studio"
```

브라우저에서 `http://localhost:8080`을 엽니다. Studio가 제공하는 기능은 다음과 같습니다.

- 커널로 바로 검증하는 Scala 3 중괄호 문법 편집기(`Ctrl+Enter`)
- 공리 사용 보고(공리 없는 엄격한 검증 상태 표시)
- 증명의 구멍(`?hole`) 확인, 목표 표시와 전술 제안
- 단계별로 진행하고 되돌아갈 수 있는 분기형 대화식 증명 트리
- Scala 3, TypeScript, JavaScript, Haskell, OCaml용 코드 추출 패널

## 2. 데이터 타입과 함수

명시적인 `{ ... }` 블록으로 `enum` 데이터 타입과 `def` 함수를 정의합니다.

```scala
import Prelude.*
import BigUInt.*

def doubleValue(number: BigUInt): BigUInt = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)`은 커널의 정규화기(NbE: 평가에 의한 정규화) 안에서 식을 계산하고 `6`을 출력합니다.

## 3. 증명 방식

Tautic의 `property`는 별도의 수학 언어가 아니라, 반환 타입이 명세(`Prop`)인 평범한 순수 함수입니다. `by { ... }` 전술 블록은 그 함수 본문을 단계별로 만들어 주는 도구이고, 결과는 커널이 타입 검사합니다. 같은 증명을 `def`로 직접 쓴 것과 전술로 쓴 것을 비교해 보려면 [증명, 전술, 일반 코드](../PROOFS_FOR_PROGRAMMERS.md)(영어)를 참고하세요.

Tautic은 성질에 따라 여러 증명 방식을 지원합니다.

### 계산과 자동 증명(`refl`, `decide`, `arith`, `auto`)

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

### 등식 추론(`calc { ... }`)

대수적 변형의 중간 단계를 모두 드러내어 읽기 쉽게 쓰고 싶을 때는 `calc`를 사용합니다.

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

### 구조적 귀납법(`induction`)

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

## 4. `?hole`로 목표 확인하기

증명이 아직 끝나지 않은 곳에는 `?todo` 같은 이름 있는 구멍을 둡니다.

```scala
import Prelude.*
import BigUInt.*

property helpMe(left: BigUInt, right: BigUInt): left + right === right + left = by {
  ?todo
}
```

`sbt "run goals yourfile.taut"`를 실행하거나 Studio에서 `Ctrl+Enter`를 누르면, 지역 가정과 정규화된 목표 `⊢ ...`, 후보 전술을 볼 수 있습니다.

## 5. 검증된 코드 추출하기

`Prop`에 속하는 모든 것(성질, `===`, `Sorted`, `Le`, `And`, `Or`)은 컴파일 시점의 증거이며, 추출할 때 완전히 지워집니다.

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

`--strict` 옵션은 의존 관계 전체에 공리와 `sorry`가 하나도 없음을 보장합니다.

## 다음 단계

- [증명, 전술, 일반 코드](../PROOFS_FOR_PROGRAMMERS.md)(영어)에서 각 전술이 일반적인 `match`, 재귀, 타입 변환에 어떻게 대응하는지, 증명이 실행되는 코드와 어떻게 이어지는지 알아보세요.
- 전체 문법, 연산자, `mutual`, `termination_by`, `partial def`, 전술 목록은 [언어 가이드](../LANGUAGE.md)(영어)에 있습니다. 정확한 규칙은 [명세](../REFERENCE.md)에 있습니다.
- 목표의 모양으로 전술을 찾으려면 [전술 모음](../TACTICS_COOKBOOK.md)(영어)을 이용하세요.
- 커널이 정의나 증명을 거부하면 [커널 및 타입 오류 안내](../TROUBLESHOOTING.md)(영어)를 확인하세요.
- `sbt "run verify-project . --strict --classical"`를 실행하면 표준 라이브러리와 예제 파일을 모두 검증합니다.
