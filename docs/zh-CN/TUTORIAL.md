# Tautic 入门之旅：最初的 15 分钟

欢迎使用 **Tautic**。它既是一门实用的编程语言，也是一个程序验证器，采用不依赖缩进的 Scala 3 花括号语法。

编写经过验证的 Tautic 程序，**不需要**类型论或形式化方法的背景。只要用过 Scala、TypeScript、Rust、Kotlin 或 Java，就能在 15 分钟内跟完本教程。

本教程的所有代码都在同一个可运行的文件中：`examples/BeginnerTour.taut`。

---

## 0. 运行第一个经过验证的程序

本教程使用仓库中的文件。如果只想编写自己的程序，用[一条命令安装](GETTING_STARTED.md)即可。

安装 **JDK 25** 和 **sbt**，然后在仓库根目录下运行示例。启动脚本会在首次使用时构建 Tautic：

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

你会看到：

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

不想用终端，更喜欢浏览器中的 Web IDE？启动 **Tautic Studio**：

```bash
sbt "run studio"
```

然后打开 `http://localhost:8080`，在示例下拉列表中选择 **Beginner's Tour**。

---

## 1. 值、函数、字符串插值与管道

每个 `.taut` 文件都是一个模块，里面可以放普通函数、数据类型和经过验证的性质：

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // 在检查时立即计算表达式：
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

初学者需要了解的语法：
- `BigInt` 是 Tautic 的任意精度有符号整数，计算结果总是精确的（`0z`、`42z`、`-10z`）。如需会检查溢出的 32/64 位定宽整数，请参阅[契约、精化类型与机器整数](../CONTRACTS.md)（英文）。
- `s"Hello, ${name}!"` 可以插入 `String`、`BigInt`、`Bool` 和 `Int32` 类型的值。
- `x |> f |> g` 先把 `x` 传给 `f`，再把结果传给 `g`（等同于 `g(f(x))`）。
- `#eval` 直接在验证器中计算任何不含自由变量的表达式。

---

## 2. 数据类型（`enum`、`case class`）与穷尽的 `match`

用代数数据类型（`enum`）和不可变记录（`case class`）为业务领域建模：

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

- `u.copy(tier = Tier.Pro, ...)` 返回更新了指定字段的新值，不会修改 `u`。
- 编译器会检查 `match` 是否**穷尽所有情况**（`E071` / `K026`）。以后给 `Tier` 增加新的分支时，Tautic 会指出每一处需要更新的 `match`。

---

## 3. 第一个由机器检查的性质（`= verify`）

单元测试只检查少数几个输入，而 `property` 针对**所有可能的输入**验证一个事实，并由 Tautic 小巧的可信内核检查，**不使用任何公理**：

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### 如果性质写错了会怎样？

试着写一个错误的断言：对所有 `x: BigInt`，`(x <= 0z) === true` 都成立。

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Tautic 不会卡住，也不会给出难懂的报错。内置的**反例查找器**（CounterexampleFinder）会立即推翻它，报告错误 **`E090`** 并给出具体的反例：

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

使用 **`#refute`**，还可以把这种“应当不成立”的测试直接保留在 `.taut` 文件中：

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. 用 `requires`、`ensures` 和 `@ground` 编写安全的函数

可以直接给普通函数加上前置条件（`requires`）和后置条件（`ensures`）：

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

- 检查 `applyDiscount` 时，Tautic 会**验证 `ensures` 契约**；在每个调用处，它会**强制要求满足 `requires`**（如果无法证明前置条件，则报告 `E066`）。
- 加上 `@ground` 后，用符号参数调用时看不到函数的实现，调用方会自动得到 `applyDiscount_ensures`；而用具体数值调用时，仍可通过 `refl`、`#eval` 和 `tautic run` 直接计算：

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// 匿名的 `property:` 用于验证一次性的例子，不必另起名字：
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. 用 20 行代码构建经过验证的状态机（`machine`）

实际项目中的许多缺陷都出在状态转换上，例如余额变为负数、重复退款、不变量被破坏。使用 `machine`，可以在一个代码块中声明状态、不变量和操作：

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

Tautic 会自动生成并验证以下内容（**不使用公理**）：
- `PiggyBank_init` 和 `PiggyBank_init_valid`：初始状态满足不变量。
- `PiggyBank_deposit_preserves` 和 `PiggyBank_withdraw_preserves`：每个操作都保持不变量。如果删掉 `amount <= saved`，`E090` 会用具体的反例指出这个错误。
- `PiggyBank_step`、`PiggyBank_run` 以及 **`PiggyBank_always_valid`**：从 `PiggyBank_init` 出发，执行任何有限的操作序列后，`PiggyBank_Inv` 都成立。

### 把验证过的状态机作为 HTTP API 运行

不用多写一行代码，就能把 `PiggyBank` 作为 HTTP JSON 服务运行，并附带交互式的网页控制台：

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

在浏览器中打开 `http://127.0.0.1:8080`，或者调用 `GET /state`、`GET /spec`，以及带有 `{"amount": 250}` 的 `POST /action/deposit`。

---

## 6. 证明卡住了？试试 `?hole` 和 `tautic synth`

如果不知道怎样完成证明，可以放一个 `?todo` 占位（称为“洞”），让 Tautic 来补全：

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

Tautic 会尝试多种候选证明（`verify`、`verify { induct(...) }` 等），用可信内核重新检查修改后的文件，再把通过验证的证明写回文件。如果性质本身不成立，则报告 `E090` 反例。

---

## 7. 导出没有证明开销的生产代码

验证完成后，可以把程序提取为 **Scala 3、TypeScript、JavaScript、Haskell 或 OCaml** 代码：

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

提取时，所有属于 `Prop` 的不变量、`ensures` 证明和 `PiggyBank_always_valid` 规约都会被**完全擦除**。得到的生产代码不依赖外部库，运行时**没有任何证明开销**。

---

## 接下来读什么

| 目标 | 推荐阅读 |
| --- | --- |
| 配置 Tautic Studio、REPL 和项目工具 | [快速入门](GETTING_STARTED.md) |
| 理解证明与普通函数的对应关系 | [证明、策略与普通代码](../PROOFS_FOR_PROGRAMMERS.md)（英文） |
| 学习 `Int32`/`Int64`、精化类型 `{ x: T \| P(x) }` 和 `assert` | [契约、精化类型与机器整数](../CONTRACTS.md)（英文） |
| 用 `T + (Console, FileSys)!` 追踪 Console/FileSys/Fail 副作用 | [可叠加的代数效应](../EFFECTS.md)（英文） |
| 用 LTL 时序逻辑构建完整的已验证 HTTP Web 应用 | [已验证的 Web 应用与时序逻辑](../WEB_APPS.md)（英文） |
| 深入了解 `@ground`、`E090`、`verify { ... }`、`synth --write` 和 RPC | [AI 原生的验证语言](../AI_NATIVE.md)（英文） |
