# difftest：演算与 Cordis 的差分测试

在真实的 Cordis 上运行由同一份规格生成的插件，记下每个生命周期事件，再把事件序列在
`theories/Calculus.v` 的 `step` 上重放：每个事件都必须是演算允许的一步，走完之后演算的状态必须与
Cordis 的快照一致。这是 [DESIGN.md](../docs/DESIGN.md) D6"精化"的第一步：在证明精化之前，先用测试找出
模型与实现对不上的地方，每一处都给出能重放的最短见证。

它检查的方向是**实现 ⊆ 演算**：观察到的每个 Cordis 执行，都应当是演算的某个执行。反方向（演算能走的
Cordis 都能走）不检查；只在 Cordis 落定时要求演算也走不动（下面的"静止"）。用例是有界枚举，
属于欠近似：报出的分歧一定真实存在，没报的不等于没有。

## 运行

在 WSL 中运行，需要 node 22 和 OCaml（opam 的 `ocamlopt`）。Cordis 源码与 TS 转译沿用
[checker/](../checker/) 的加载钩子（首次运行时 `checker/setup.sh` 会准备好）。

```sh
sh run.sh 4                       # 长度不超过 4 的编排脚本, 约 27 万个用例, 半分钟
DIFFTEST_STYLE=gen NAME=dsh-gen sh run.sh 4          # 插件写成 async 生成器
DIFFTEST_STYLE=edsl NAME=edsl sh run.sh 4            # 插件写成 EDSL 程序, 经 edsl/runtime/cordis.js 运行
CORDIS_ENTRY=/mnt/d/cordis/packages/core/src/index.ts NAME=upstream sh run.sh 4   # 上游 Cordis
DIFFTEST_MUTANT=fifo NAME=mutant-fifo sh run.sh 3     # 种一个已知错误, 检查测试本身
```

汇总写到 `.out/summary-<NAME>.md`：按分歧归组，每组给出最短见证和到分歧为止的事件。
`calc/calculus.ml` 是抽取出来的代码，已提交；改了演算之后在仓库根目录重新抽取：

```sh
coqc -Q theories Cordis -Q errors/theories CordisErr difftest/Extract.v   # 要先构建 errors/
```

## 结构

| 文件 | 内容 |
|---|---|
| `Extract.v` | 演算的实例（键、名字、值都是自然数，唯一的服务是 `Services/Registry.v` 的登记表，组件以编号命名），加上读状态的几个函数；另有一个以 `Services/Listeners.v`（贡献多重集）为服务的实例，供 edsl 写法用；抽取到 OCaml |
| `calc/calculus.ml` | 抽取结果：演算自己的 `step`，以及 `denabled`（当前能走的生命周期规则） |
| `calc/replay.ml` | 重放驱动：把事件映射成标签，调 `step`，比较状态 |
| `cordis/gen.mjs` | 组件库与编排脚本的枚举 |
| `cordis/run.mjs` | 在 Cordis 上运行用例，记下事件和快照 |
| `cordis/summarize.mjs` | 归组，挑最短见证 |
| `ExtractRt.v`、`rt/` | 对 EDSL 的运行时 `edsl/runtime/rt.js` 做同样的事，比较粒度是单个标签，见下文"rt.js 对拍" |

## 怎样对应

**插件。** 组件规格是演算的程序：`['op', k, x, v]` 是 `POp k (Register x v)`，`['provide', k]` 是
`PProvide k ∅`，`['spawn', c]` 是 `PSpawn c`，`['fail']` 是 `PFail`。生成的 Cordis 插件 inject 声明的依赖
（服务名 `s<k>`），每条指令之前 `await` 一次。键 k 的服务值是一张登记表：`register` 在名字被占用时抛错
（对应 `rrun` 返回 `None`），返回的 disposer 删掉这一项（对应逆 `upd · x None`）。插件有两种写法：
async 函数（操作经 `ctx.effect` 登记逆）和 async 生成器（每个操作 `yield` 它的逆，即 EDSL 的写法）。

**事件到标签。** Cordis 一侧记下的事件有：fiber 创建（`internal/plugin`）、状态变化（`internal/status`）、
登记表上的操作与撤销、provide 与撤回（从 `reflect.store` 删除）、编排请求。每个事件对应的标签：

| Cordis 事件 | 演算 |
|---|---|
| 编排者创建 fiber | `OInsert c` |
| fiber p 在加载中创建子 fiber | `LStep p`（p 的下一条指令是 `PSpawn c`） |
| 操作成功 / provide | `LStep n`（下一条指令须是这个操作 / 这个键） |
| PENDING → LOADING | `LBegin n` |
| LOADING → ACTIVE | `LStep n`（`PDone`，要求 target 未变） |
| LOADING → UNLOADING | 加载失败时 `LStep n`（`PFail`、被拒的 `POp`、键已被占的 `PProvide`）；有未生效的 restart 时 `ORestart n`；否则 `LDivert n` |
| ACTIVE → UNLOADING | 有未生效的 restart 时 `ORestart n`，否则 `LLeave n` |
| 撤销一项 / 撤回一个键 | `LUndo n`（累加器的头必须正是这一项） |
| UNLOADING → PENDING / FAILED / LOADING / DISPOSED | `LUnloaded n`，之后分别不再走 / 不再走 / `LBegin n` / `LRemove n` |
| FAILED → PENDING / LOADING（`update`） | `OReset n`（之后 `LBegin n`） |
| fiber 的 uid 被清空（开始 dispose） | 顶层 fiber：`ODispose n`；p 的子 fiber：`LRetireChild p` |

另外每个事件之后，若某个 Unloading fiber 的累加器头是 `USpawn m` 而 m 已被移除，就走它的 `LUndo`
（Cordis 没有对应的事件）。

编排请求（restart、update）在 Cordis 里不立即生效：加载中的 fiber 被 restart 时，apply 照样跑完，
到加载结束时才转入 UNLOADING。所以 `ORestart` 记在它**第一次可见的时刻**，即那次状态变化，而不是发出
请求的时刻。这是把外部输入线性化到它生效的那一点，得到的仍是演算的一个执行。被拒绝的请求
（例如 restart 已移除的 fiber）要求演算也拒绝。

**比较什么。** 每个事件之后比较：每个 fiber 的状态（PENDING ↔ `Inactive ⊥`，FAILED ↔ `Inactive ξ`，
LOADING / ACTIVE / UNLOADING ↔ 同名状态，DISPOSED ↔ 不存在），每个键的绑定（提供者，登记表在全部名字上
的内容）。只放过一处：从未加载过的 fiber 被 dispose 时，dsh 的 Cordis 让它经过一次 UNLOADING（清理激活前
登记的效应），演算在它开始 dispose 时就把它从 Inactive 移除（`LRemove` 记在这一刻）。每次 Cordis 落定（没有 fiber 有在途的加载或卸载）时，要求演算**静止**：
没有任何生命周期规则能走（`denabled` 为空）。

**组件库**（`cordis/gen.mjs`）：

| 组件 | 依赖 | 提供 | 程序 | 针对 |
|---|---|---|---|---|
| P | | k0 | provide k0 | 提供者 |
| C, C2, C3 | k0 | | 1、2、3 个操作 | 依赖、LIFO 撤销、中途放弃（差异 h） |
| Cx | k0 | | 与 C 同名的操作 | 操作被拒 |
| F | k0 | | 一个操作，然后 fail | 加载失败与回滚 |
| Sp / Ch | k0 | | 操作、spawn Ch、操作 / 一个操作 | 子 fiber（差异 j） |
| Pw, PF | | k0 | provide 后操作 / provide 后 fail | 提供者用自己的服务；提供者失败；提供冲突（差异 c） |
| Q / R | k0 / k1 | k1 / | 链式依赖 | 依赖链上的级联 |

编排脚本：insert、dispose、restart、reset（`fiber.update`）的序列，每步之后落定；另有一类脚本在某个
组件加载到第 j 条指令之前插入一个动作（加载中途的 dispose、restart、insert）。长度超过 2 的脚本
不再插入与在场 fiber 提供同一个键的组件：这个分歧（差异 c）已知，而重放停在第一个分歧处，它会遮住之后的
一切。

## 结果（2026-11-25）

dsh vendored 的 Cordis（4.0.6-alpha.1，dsh `fcc0ad4`）与上游 Cordis（`D:\cordis`，`7f92195`），
编排脚本长度不超过 4：

| 目标 | 插件写法 | 用例 | 一致 | 差异 c | 差异 e |
|---|---|---|---|---|---|
| dsh | async 函数 | 269 799 | 262 582 | 1 452 | 5 765 |
| dsh | async 生成器 | 269 799 | 262 936 | 1 452 | 5 411 |
| 上游 | async 函数 | 269 799 | 262 582 | 1 452 | 5 765 |
| 上游 | async 生成器 | 269 799 | 262 936 | 1 452 | 5 411 |

dsh 与上游对每个用例的判定都相同；有 72 个用例分歧所在的事件序号差一，因为 dsh 让从未加载过的子 fiber
在 dispose 时多经过一次 UNLOADING（上游直接置为 DISPOSED）。这个 fiber 没有效应可撤，演算在它开始 dispose
时就把它移除，两者都在演算之内（见"比较什么"）。

除了这两类，没有别的分歧：没有状态不一致、没有演算不允许的加载或卸载步骤、没有守卫被越过，
Cordis 落定时演算也总是静止。差异 h 的两种行为都在演算之内：async 函数写法让加载跑完（落地任意多步），
生成器写法落地在途的一次迭代后停下（例如 C3 加载到一半时 P 被 dispose，第二个操作落地，第三个被放弃）。

### 差异 c：插入时不检查提供冲突

最短见证：`insert P, insert P`。Cordis 接受第二个 P，它的 fiber 开始加载，到 `ctx.provide` 时才因重名失败；
演算的 `O-Insert` 不接纳提供集合与在场 fiber 相交的组件。这就是 DESIGN 第 2 节 c 条的建议
（插入时拒绝冲突）所针对的差距，也是 checker 在真实插件上看到的撞名问题的根源。

### 差异 e：子 fiber 还没退出，父 fiber 先撤销了更早的效应

最短见证：`insert P, insert Sp, dispose Sp`（Sp 的程序：登记 x5，spawn Ch，登记 x6；Ch 登记 x7）。
Cordis 落定后，这条见证的事件依次是：

```
   ev orch dispose 1
   ev status 1 ACTIVE UNLOADING 0
   ev undo 1 0 6                  Sp 撤销 x6
   ev status 2 ACTIVE UNLOADING 0 Ch 开始卸载
>> ev undo 1 0 5                  Sp 撤销 x5, 而 Ch 还在 UNLOADING, x7 还在
   ev undo 2 0 7
   ev status 2 UNLOADING DISPOSED 0
```

演算按 LIFO 逐项撤销，撤到 `USpawn` 时先请子 fiber 退出，等它被移除后才继续（差异 j），所以 x5 要等 Ch
移除之后才撤。Cordis 按逆序**启动**全部 disposer 但并发执行（`Promise.all`），子 fiber 的 dispose 是异步的，
排在它前面登记的效应在子 fiber 卸载完之前就撤掉了：子 fiber 的清理看到的是被拆了一半的父 fiber。
DESIGN 第 2 节 e 条与 2.1 节记的正是这一点，上游的约定是"互相依赖的效应放进同一个效应迭代器"；
这里给出了不借助任何约定的三步见证，dsh 与上游都复现。

### 变异检查

为确认测试能发现错误，在 Cordis 或测试服务里种三个已知的错误（脚本长度 3，13 310 个用例）：

| 变异 | 内容 | 新出现的分歧 |
|---|---|---|
| `leak` | disposer 不删登记项 | 1 216 个用例，绑定内容不一致 |
| `fifo` | 卸载时按登记顺序启动 disposer | 587 个用例，撤销次序 6 组（如 C2 先撤 x2 再撤 x3，Pw 先撤回 k0 再撤 x8） |
| `noguard` | 依赖者不进提供者的 `dependents` | 338 个用例越过守卫（提供者在依赖者还在时撤回服务或撤销效应） |

三个都被发现，而且都有两三步的见证。

## 范围与局限

- 只有一个服务（登记表），只用 `Register`；没有 `O-React`（运行期反应）、可选依赖、isolate、`ctx.get`
  这些扩展与越界用法。
- 插件只经声明的依赖或自己提供的键操作；沿父链访问祖先的服务（DESIGN 2.1 节 e）不在演算内，没有测。
- 事件之间的中间状态不比较；比较的粒度是事件。restart 按它生效的时刻线性化（见上）。
- 抽取用了 `ExtrOcamlNatInt`（`nat` 映射到 OCaml 的 `int`），这是标准的可信抽取，数值都很小。
- 一处已知的说明性放宽（从未加载过的 fiber 被 dispose 时的 UNLOADING），见"比较什么"。

## EDSL 写法（2026-11-29）

`DIFFTEST_STYLE=edsl`：组件库的每个组件写成 EDSL 程序（`I.put`、`I.provide`、`I.spawn`、`I.fail`），经
适配层 `edsl/runtime/cordis.js` 变成 Cordis 插件，在同一个 Cordis 上运行，事件序列用同一个 replay 判定。

- **服务换成贡献多重集。** EDSL 的服务是贡献模型，`['op', k, x, v]` 写成 `put(k, x)`。轨迹以
  `service listeners` 一行声明，replay 对这样的用例改用 `Extract.v` 中以 `Services/Listeners.v` 为服务的实例，
  绑定的内容比较排序后的贡献。登记表的撞名在这里不再失败。
- **事件来自适配层的观察钩子**（`hooks.observe`，只供测试）：贡献生效与撤回、提供；撤回服务仍由 store 的
  Proxy 记下。
- **中途动作同步执行。** 适配层的插件体是同步生成器，挂在 (c, j) 上的动作在交出第 j 条指令之前执行，不像
  fn、gen 写法那样再让出一次事件循环。
- **失败按视图记录（2026-11-29）。** 适配层按 `errors/ViewFail.v` 处理失败（EDSL.md 10.5）：依赖消失或换了
  提供者，失败即清除。replay 对 edsl 用例改用 `Extract.v` 中这个实例的 ViewFail 版本（`lvstep`、`lvenabled`），
  在核心状态旁边记 `fview`：没有编排者 reset 的 FAILED → PENDING/LOADING 对应 `VClear n`，落定时的静止检查
  也算上 `VClear`。核心写法（fn、gen）的 replay 同时收紧：FAILED → PENDING/LOADING 原先一律当作 OReset，
  现在必须有一次编排者的 reset 在等，否则记为 `clear` 分歧（Cordis 自己从不清除失败，所以 fn、gen 没有
  这类分歧）。长度 4 的对拍查出过适配层第一版的一个错：失败的加载还在卸载时依赖就消失了，适配层在卸载中途
  清除失败，Cordis 报 PENDING 而演算还在 Unloading（32 个用例）；改成卸载完再判断之后消失。

**结果。** 长度不超过 4，269 799 个用例，41 秒：

| 写法 | 一致 | 差异 c | 差异 e |
|---|---|---|---|
| async 函数（fn） | 262 582 | 1 452 | 5 765 |
| async 生成器（gen） | 262 936 | 1 452 | 5 411 |
| EDSL 经适配层（edsl） | 268 347 | 1 452 | **0** |

差异 c 是宿主层的事（插入时不检查提供冲突），插件怎么写都改不了，三种写法的用例完全相同。差异 e
（父 fiber 在子 fiber 卸载完之前撤销更早的效应）在 edsl 写法下消失：适配层把子 fiber 的 disposer 从 Cordis
的 fiber 上摘下，放进自己按 LIFO 串行执行的撤销栈。没有别的分歧，Cordis 落定时演算也总是静止。

**变异检查。** 让适配层把子 fiber 的 disposer 留给 Cordis（即用 Cordis 自己的 `Promise.all`），长度 3 的
13 310 个用例中多出 107 个差异 e 的分歧（`retire-early` 103 个，`undo-order` 4 个），最短见证
`insert P, insert Sp, dispose #1`，与 fn 写法的差异 e 是同一个现象。去掉适配层的 ViewFail（失败停在
FAILED，Cordis 原来的行为），长度 3 多出 27 个 `not-quiet` 分歧：Cordis 落定了，演算还能走 `VClear`，
见证之一 `insert P, dispose #0, insert F @P:0`。

## rt.js 对拍（2026-11-29）

EDSL 生成的插件不跑在 Cordis 上，而是跑在手写的垫片 `edsl/runtime/rt.js` 上（[EDSL.md](../docs/EDSL.md)
第 2 节）。这一节检查垫片本身：同样的组件库与编排脚本在 rt.js 上运行，轨迹在抽取的演算上重放。

```sh
sh rt/run.sh 3            # 长度不超过 3 的脚本, 每个用例按 4 个调度 (顺序与种子 1-3) 各跑一遍
sh rt/run.sh 4 o,1        # 长度 4, 两个调度
RT_LIB=intersect sh rt/run.sh 4   # 带载荷的反应 (交集生命期), 见本节末尾
```

改了演算之后在仓库根目录重新抽取（要先构建 `errors/`）：`coqc -Q theories Cordis -Q errors/theories CordisErr difftest/ExtractRt.v`。

**与 Cordis 一侧的差别。**

- **粒度是单个标签。** rt.js 本身逐步执行，`Manager.step` 走一步就是演算的一个标签（`begin` 即 `LBegin`，
  `undo` 即 `LUndo`，`retire` 即 `LRetireChild`，等等，映射表见 `rt/replay.ml` 文件头），所以每一步之后都
  比较 fiber 的状态、disposed 标记、每个键的提供者与贡献多重集；rt 落定时要求演算静止。不需要 Cordis 一侧的
  线性化与说明性放宽。
- **服务是贡献多重集。** rt.js 的服务只有贡献模型一种形状，于是演算实例换成 `Services/Listeners.v`
  （状态是列表，按 `Permutation` 比较，驱动比较排序后的列表）：`['op', k, x, v]` 写成 `put(k, x)`，即
  `POp k (LOn x)`。登记表的撞名（组件 Cx）在这里不再失败。rt.js 的读取（`read` 冻结部分 F）不入撤销栈，
  演算的 `POp` 都入栈，所以测试程序不读。
- **规则是 `errors/ViewFail.v` 的。** 状态多记每个 fiber 卸载时的视图，多一条 `VClear n`：失败的 fiber 的
  target 不再是那个视图时清除失败（errors/DESIGN.md 第 1 节）。`VClear` 就是核心的 `O-Reset`，所以没有失败的
  运行就是核心的运行。落定时的静止也包括 `VClear` 走不动。
- **中途动作。** 生成器交出第 j 条指令之前记下 j，驱动在这个 fiber 下一次被调度之前执行挂在 (c, j) 上的动作。

**结果。** 长度不超过 3 的脚本、4 个调度，共 44 096 次运行（跳过含 restart 的用例 2 286 个）。第一次运行有
259 次分歧，都是同一类，即守卫：

```
insert C, insert Pw, dispose #1 @C:0     (Pw: provide k0, 在 k0 上 put 8)
   ...
   ev leave 1        Pw 开始卸载, C 还在加载, 它的视图解析 Pw 的 k0
>> ev undo 1         rt 撤掉 Pw 的 put 8; 演算的 held 不允许: 还有已安装的 fiber 解析它的 provide
```

rt.js 只在撤到 provide 那一项时才查守卫，在那之前照样撤销同一个 fiber 更早的效应，依赖者于是面对一个撤了
一半的提供者。演算的守卫 `held` 看整个累加器：只要还有依赖者，一项也不撤（Cordis 同样先等全部依赖者，再
启动任何 disposer）。改为在 `_undo` 开头检查整个累加器之后，全部 44 096 次运行一致；长度 4、两个调度（顺序与种子 1）的
387 416 次运行（跳过 76 091 个含 restart 的用例）也全部一致，约两分半钟。EDSL 自己的生命周期测试
（`edsl/test/run.js`）照样通过。

这是 EDSL.md 10.3 之后垫片中发现的第二个 bug，两次都在手写的逻辑与演算的规则对不上的地方。

**之后的两处改动（同日）。**

- rt.js 加了 `restart`（`O-Restart`）：加载中的放弃在途程序，Active 的离开，已 dispose 或不在这两个状态时
  不生效。含 restart 的用例于是都进了对拍，长度不超过 3 的运行数从 44 096 增加到 53 240，全部一致。
- 演算实例从核心换成 `ViewFail.v` 之后，旧的 rt.js 有 96 次分歧，都是同一类：rt 落定了，演算还能走
  `VClear`。最短见证 `insert P, insert F, dispose #0 @F:0`：F 在 P 下失败，之后 P 被移除，F 的 target 已不是
  失败时的视图，失败却一直留着。rt.js 改为在 `L-Unloaded` 时记下视图、在 Inactive 时按 `VClear` 清除失败
  之后，53 240 次运行全部一致；长度 4、两个调度的 539 598 次运行（含 restart）也全部一致。

**带载荷的反应（交集生命期，2026-11-29）。** `RT_LIB=intersect sh rt/run.sh 3` 换用第二个组件库
（`rt/gen-intersect.mjs`），对拍 rt.js 的带作用域的反应（EDSL.md 10.9）与 `theories/Ext/Intersect.v`：

- 组件带处理器族 `e ↦ b + e`（`ExtractRt.v` 的 `licomp`，即 `Intersect.IComponent`）。门 G 的族是
  `e ↦ R_e`，`R_e` 依赖 agent e 的条目键 `10 + e`，在上面登记一项；G′ 的 `R′_e` 登记之后失败。agent A1 提供
  `11` 之后在它上面再登记一项（检查守卫），A2 提供 `12`，没有谁提供 `13`（agent 不在）。Q 是 A1 的普通依赖者。
- 脚本多一种动作 `emit e`（也可以挂在加载中途）：rt.js 对每个 Active 的门起一个反应子 fiber，驱动记
  `react <门> <i> <e> <子>`，replay 映射为 `I-React n i e`：`O-React n i` 在把处理器实例化在 e 处的组件表
  （`progE (Some e)`）下走一步（`ExtractRt.v` 的 `lreact`）；其余标签用不带处理器的表（`progE None`）。
  两个扩展这样组合：`Intersect` 的表放在 `ViewFail` 的 `vstep` 下跑，组合本身没有定理，replay 只拿它判 rt.js。
- rt.js 一侧，处理器族是带作用域的反应 `I.on('agent', h, { name: 'agent', of, ports: ['r'] })`，条目键
  `10 + e` 在 rt.js 里是 `agent#e`，`R_e` 的登记经作用域端口 `r`。rt.js 的 `on` 是一条加载指令、有撤销项，
  演算的处理器是组件静态的一部分，没有对应的标签，这两种步不记事件。

结果：长度不超过 3，11 348 次运行（含 1 248 次 `I-React`）全部一致；长度 4，182 856 次运行全部一致。
原组件库长度 3 的 53 240 次照样一致。变异检查（长度 3）：反应子 fiber 不依赖作用域键时 1 080 次分歧
（`LBegin` 不可走：agent 不在，子 fiber 却加载了）；去掉 rt.js 的守卫 `held` 时 58 次分歧，都是 `guard`
（R1 还解析 A1 的条目，rt 却开始撤 A1）。

## 下一步

1. 沿切片链证明精化：从最小切片开始，证明每段 Cordis 代码对应演算的一步；上面的映射表就是精化关系的草稿。
2. 扩大组件库：可选依赖（`theories/Ext/`）；带载荷的反应已进 rt.js 对拍（上文），还没进 Cordis 一侧。
3. 把 checker 在真实插件上记下的调用序列接进来，用同一个 replay 判定。
