# 快速入门

> **第一次接触 Tautic？** 建议先跟着[入门之旅（最初的 15 分钟）](TUTORIAL.md)运行 `examples/BeginnerTour.taut`，编写 `@ground` 契约和 `machine` 状态机，并启动一个 HTTP API，然后再阅读下面的完整说明。

**Tautic** 是一个依赖类型的程序验证器，采用不依赖缩进的 **Scala 3 花括号语法**。你可以编写函数式程序，证明由小巧的**可信内核**检查的性质，再提取出擦除了证明的 **Scala 3**、**TypeScript**、**JavaScript**、**Haskell** 或 **OCaml** 代码，运行时没有任何证明开销。

只要对 Scala、TypeScript、Rust 或 Haskell 有基本了解，就可以开始使用。

## 1. 安装、命令行与 Tautic Studio

一条命令即可为当前用户安装 Tautic。安装包自带 Java，无需事先安装任何东西。

```bash
# macOS / Linux
curl -fsSL https://kmizu.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://kmizu.github.io/tautic/install.ps1 | iex
```

打开新的终端，创建第一个程序：

```bash
tautic init hello
cd hello
tautic run
```

| 目的 | 做法 |
| --- | --- |
| 更新 | 再次运行同一条命令 |
| 指定版本 | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --version X.Y.Z`；在 PowerShell 中先设置 `$env:TAUTIC_VERSION` |
| 在 macOS / Linux 上卸载 | `curl -fsSL https://kmizu.github.io/tautic/install.sh \| sh -s -- --uninstall` |
| 在 Windows 上卸载 | 删除 `%USERPROFILE%\.tautic`，并从用户 PATH 中移除其中的 `bin` |
| 使用 Scoop | `scoop install https://github.com/kmizu/tautic/releases/latest/download/tautic.json` |

文件安装到 `~/.tautic`，其中的 `bin` 目录会加入 PATH。安装脚本会用 SHA-256 校验下载的文件。支持 Linux（x64、arm64、glibc）、macOS（Apple 芯片、Intel）和 Windows（x64）。在 Alpine Linux 等其他系统上，请安装 JDK 25，并使用[发布页面](https://github.com/kmizu/tautic/releases)中的 `tautic-cli`。`tautic doctor` 可检查安装是否正常。生成原生可执行文件还需要 C 编译器，可用 `tautic toolchain install` 下载（约 100 MB，0.1.10 及以上版本）。

### 从源代码构建

从源代码构建 Tautic 需要 JDK 25 和 `sbt`。用以下命令确认环境正常：

```bash
sbt test
```

日常的验证和运行，请使用自带的启动脚本（macOS/Linux 为 `./bin/tautic`，Windows 为 `.\bin\tautic.cmd`）：

```bash
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --strict
```

想以交互方式探索，可以启动内置的本地 Web IDE（Tautic Studio）：

```bash
sbt "run studio"
```

在浏览器中打开 `http://localhost:8080`。Studio 提供：

- 支持 Scala 3 花括号语法的编辑器，可即时用内核验证（`Ctrl+Enter`）
- 公理使用情况报告（显示是否达到零公理的严格验证）
- 查看证明中的洞（`?hole`），显示目标并给出策略建议
- 带分支的交互式证明树，可逐步推进，也可回退
- 代码提取面板，支持 Scala 3、TypeScript、JavaScript、Haskell 和 OCaml

## 2. 数据类型与函数

用显式的 `{ ... }` 代码块定义 `enum` 数据类型和 `def` 函数：

```scala
import Prelude.*
import BigUInt.*

def doubleValue(number: BigUInt): BigUInt = {
  number + number
}

#eval doubleValue(3)
```

`#eval doubleValue(3)` 在内核的归一化器（NbE：通过求值进行归一化）中计算表达式，并输出 `6`。

## 3. 证明的写法

在 Tautic 中，`property` 并不是另一种数学语言，而是返回类型为规约（`Prop`）的普通纯函数。`by { ... }` 策略块帮助你一步步构造这个函数的函数体，最后由内核对结果进行类型检查。想对比同一个证明直接写成 `def` 和使用策略的两种写法，请参阅[证明、策略与普通代码](../PROOFS_FOR_PROGRAMMERS.md)（英文）。

根据性质的不同，Tautic 支持多种证明写法。

### 计算与自动证明（`refl`、`decide`、`arith`、`auto`）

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

### 等式推理（`calc { ... }`）

如果希望清楚地写出每一步代数变形，请使用 `calc`：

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

### 结构归纳（`induction`）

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

## 4. 用 `?hole` 查看目标

在证明尚未完成的地方，放一个带名字的洞，例如 `?todo`：

```scala
import Prelude.*
import BigUInt.*

property helpMe(left: BigUInt, right: BigUInt): left + right === right + left = by {
  ?todo
}
```

运行 `sbt "run goals yourfile.taut"`（或在 Studio 中按 `Ctrl+Enter`），就能查看当前的局部假设、归一化后的目标 `⊢ ...` 和候选策略。

## 5. 提取验证过的代码

`Prop` 中的一切（性质、`===`、`Sorted`、`Le`、`And`、`Or`）都是编译期的证据，提取时会被完全擦除：

```bash
sbt "run extract stdlib/Sorting.taut --target scala3 --module VerifiedSorting --strict"
```

`--strict` 选项确保整个依赖链中没有任何公理，也没有任何 `sorry` 占位。

## 下一步

- 阅读[证明、策略与普通代码](../PROOFS_FOR_PROGRAMMERS.md)（英文），了解每个策略如何对应普通的 `match`、递归和类型转换，以及证明如何与可运行的代码相联系。
- 完整的语法、运算符、`mutual`、`termination_by`、`partial def` 和策略列表，请参阅[语言指南](../LANGUAGE.md)（英文）。准确的规则见[规范](../REFERENCE.md)。
- 想根据目标的形状查找策略，请使用[策略手册](../TACTICS_COOKBOOK.md)（英文）。
- 当内核拒绝某个定义或证明时，请查阅[内核与类型错误指南](../TROUBLESHOOTING.md)（英文）。
- 运行 `sbt "run verify-project . --strict --classical"`，可以验证标准库和示例的所有文件。
