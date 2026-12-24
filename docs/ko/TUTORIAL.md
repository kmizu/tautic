# Tautic 입문 투어: 처음 15분

**Tautic**에 오신 것을 환영합니다. Tautic은 들여쓰기에 의존하지 않는 Scala 3 중괄호 문법으로 작성하는 실용적인 프로그래밍 언어이자 프로그램 검증기입니다.

검증된 프로그램을 작성하는 데 타입 이론이나 형식 기법에 대한 배경지식은 **필요하지 않습니다**. Scala, TypeScript, Rust, Kotlin, Java 중 하나를 써 보았다면 15분 안에 이 투어를 따라 할 수 있습니다.

이 안내서의 모든 코드는 실행 가능한 파일 하나, `examples/BeginnerTour.taut`에 들어 있습니다.

---

## 0. 검증된 첫 프로그램 실행하기

이 투어는 저장소의 파일을 사용합니다. 자신의 프로그램만 작성하려면 [명령 하나로 설치](GETTING_STARTED.md)하면 됩니다.

**JDK 25**와 **sbt**를 설치한 뒤, 저장소 최상위 디렉터리에서 투어를 실행합니다. 실행 스크립트는 처음 사용할 때 Tautic을 빌드합니다.

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

다음과 같이 출력됩니다.

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

터미널 대신 브라우저에서 동작하는 웹 IDE를 쓰고 싶다면 **Tautic Studio**를 실행하세요.

```bash
sbt "run studio"
```

그런 다음 `http://localhost:8080`을 열고 예제 목록에서 **Beginner's Tour**를 선택합니다.

---

## 1. 값, 함수, 문자열 보간, 파이프라인

모든 `.taut` 파일은 일반 함수, 데이터 타입, 검증된 성질을 담는 모듈입니다.

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // 검사할 때 식을 바로 계산합니다:
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

처음에 알아 둘 문법은 다음과 같습니다.
- `BigInt`는 크기 제한 없이 정확하게 계산하는 부호 있는 정수입니다(`0z`, `42z`, `-10z`). 오버플로를 검사하는 32/64비트 고정 크기 정수는 [계약, 정제 타입, 기계 정수](../CONTRACTS.md)(영어)를 참고하세요.
- `s"Hello, ${name}!"`처럼 `String`, `BigInt`, `Bool`, `Int32` 값을 문자열에 넣을 수 있습니다.
- `x |> f |> g`는 `x`를 `f`에 넘기고 그 결과를 `g`에 넘깁니다(`g(f(x))`와 같습니다).
- `#eval`은 자유 변수가 없는 식을 검증기 안에서 바로 계산합니다.

---

## 2. 데이터 타입(`enum`, `case class`)과 빠짐없는 `match`

대수적 데이터 타입(`enum`)과 불변 레코드(`case class`)로 업무 영역을 모델링합니다.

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

- `u.copy(tier = Tier.Pro, ...)`는 `u`를 바꾸지 않고, 지정한 필드만 갱신한 새 값을 만듭니다.
- 컴파일러는 `match`가 **모든 경우를 다루는지 검사합니다**(`E071` / `K026`). 나중에 `Tier`에 새 케이스를 추가하면 고쳐야 할 `match`를 Tautic이 모두 알려 줍니다.

---

## 3. 기계가 검사하는 첫 성질(`= verify`)

단위 테스트는 몇 가지 입력만 확인하지만, `property`는 **가능한 모든 입력**에 대해 사실을 검증합니다. 이 검증은 Tautic의 작은 신뢰 커널이 **공리 없이** 검사합니다.

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### 성질이 틀렸다면 어떻게 될까요?

모든 `x: BigInt`에 대해 `(x <= 0z) === true`라는 잘못된 주장을 써 봅시다.

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Tautic은 멈춰 버리거나 알아보기 힘든 오류를 내지 않습니다. 내장된 **반례 탐색기**(CounterexampleFinder)가 즉시 이 주장을 반박하고, 오류 `E090`과 함께 구체적인 반례를 보여 줍니다.

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

`#refute`를 사용하면 이렇게 성립하지 않아야 하는 주장에 대한 테스트를 `.taut` 파일 안에 그대로 남겨 둘 수 있습니다.

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. `requires`, `ensures`, `@ground`로 안전한 함수 작성하기

일반 함수에 사전 조건(`requires`)과 사후 조건(`ensures`)을 직접 붙일 수 있습니다.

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

- Tautic은 `applyDiscount`를 검사할 때 **`ensures` 계약을 검증하고**, 모든 호출 지점에서 **`requires`를 지키도록 강제합니다**(호출하는 쪽이 사전 조건을 증명하지 못하면 `E066`).
- 함수에 `@ground`를 붙이면 기호로 된 인수로 호출할 때는 구현이 드러나지 않고, 호출하는 쪽은 `applyDiscount_ensures`를 자동으로 받습니다. 구체적인 값으로 호출하면 `refl`, `#eval`, `tautic run`으로 바로 계산할 수 있습니다.

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// 이름 없는 `property:`로 일회성 예를 이름을 짓지 않고 검증합니다:
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. 20줄로 검증된 상태 기계 만들기(`machine`)

실제 버그의 상당수는 상태 전이에서 생깁니다. 잔액이 음수가 되거나, 환불이 두 번 되거나, 불변 조건이 깨지는 경우입니다. `machine`을 쓰면 상태, 불변 조건, 동작을 한 블록에 선언할 수 있습니다.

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

Tautic은 다음 항목을 자동으로 생성하고 **공리 없이** 검증합니다.
- `PiggyBank_init`과 `PiggyBank_init_valid`: 초기 상태가 불변 조건을 만족합니다.
- `PiggyBank_deposit_preserves`와 `PiggyBank_withdraw_preserves`: 모든 동작이 불변 조건을 유지합니다. `amount <= saved`를 지우면 `E090`이 구체적인 반례로 버그를 잡아냅니다.
- `PiggyBank_step`, `PiggyBank_run`, 그리고 **`PiggyBank_always_valid`**: `PiggyBank_init`에서 시작하는 모든 유한한 동작 순서에서 `PiggyBank_Inv`가 유지됩니다.

### 검증된 상태 기계를 HTTP API로 실행하기

코드를 한 줄도 더 쓰지 않고 `PiggyBank`를 HTTP JSON 서비스와 대화형 웹 대시보드로 실행할 수 있습니다.

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

브라우저에서 `http://127.0.0.1:8080`을 열거나, `GET /state`, `GET /spec`, 그리고 `{"amount": 250}`을 담은 `POST /action/deposit`을 호출해 보세요.

---

## 6. 증명이 막혔나요? `?hole`과 `tautic synth` 활용하기

증명을 어떻게 끝내야 할지 모르겠다면 `?todo`라는 구멍(hole)을 두고 Tautic에 채워 달라고 할 수 있습니다.

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

Tautic은 여러 후보 증명(`verify`, `verify { induct(...) }` 등)을 시험하고, 수정한 파일을 신뢰 커널로 다시 검증한 뒤, 검증된 증명을 파일에 써넣습니다. 성질이 거짓이면 `E090` 반례를 보고합니다.

---

## 7. 증명 비용이 없는 배포용 코드 내보내기

검증이 끝나면 프로그램을 **Scala 3, TypeScript, JavaScript, Haskell, OCaml** 코드로 추출합니다.

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

`Prop`에 속하는 불변 조건, `ensures` 증명, `PiggyBank_always_valid` 명세는 추출할 때 **모두 지워집니다**. 외부 의존성이 없고 **실행 시 증명 비용이 전혀 없는** 배포용 코드만 남습니다.

---

## 다음에 읽을 문서

| 목표 | 추천 문서 |
| --- | --- |
| Tautic Studio, REPL, 프로젝트 도구 설정하기 | [시작하기](GETTING_STARTED.md) |
| 증명과 일반 함수의 대응 관계 이해하기 | [증명, 전술, 일반 코드](../PROOFS_FOR_PROGRAMMERS.md)(영어) |
| `Int32`/`Int64`, 정제 타입 `{ x: T \| P(x) }`, `assert` 배우기 | [계약, 정제 타입, 기계 정수](../CONTRACTS.md)(영어) |
| `T + (Console, FileSys)!`로 Console/FileSys/Fail 부수 효과 추적하기 | [가산적 대수 효과](../EFFECTS.md)(영어) |
| LTL 시제 논리로 검증된 HTTP 웹 앱 만들기 | [검증된 웹 앱과 시제 논리](../WEB_APPS.md)(영어) |
| `@ground`, `E090`, `verify { ... }`, `synth --write`, RPC 살펴보기 | [AI 네이티브 검증 언어](../AI_NATIVE.md)(영어) |
