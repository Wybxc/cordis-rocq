# 贡献键：让登记按构造合流 (设计草案)

2026-11-26。状态：E6a–E6d 已形式化 (`theories/Services/Contrib.v`、`ContribConf.v`、`ContribOrder.v`，`theories/Ext/Hygiene.v`)；E6e (checker) 与 E6f (真实宿主) 两个实验都已完成。

## 0. 动机

checker 与真实宿主上的结果 ([../checker/REPORT.md](../checker/REPORT.md)) 说明，插件之间、以及插件新旧实例之间的冲突，几乎都发生在**键里面的登记表**上，而不是键本身：

- **新旧实例相遇。** A 类与 A′ 类共 15 个见证 (A 类 13 个、A′ 类 2 个)，都是中途失败或卸载之后还留着登记；其中 14 个是路由，再装时旧实例的路由挡住新实例。演算里每个操作都经 L-Step 压入撤销项，这种情况不会发生；它发生在真实宿主上，是因为 `webServer.register` 返回裸 disposer，登记从演算所假定的 owned 形式退化成了一次 `set!`。
- **不同插件相遇。** 25 个插件合起来登记了 224 条路由、82 个工具、127 条 fetch 路由，没有一处跨插件重名。名字不撞靠的是命名约定，宿主不检查。真正的跨插件相遇只有两处：服务名 `dshRemote`，以及 3 条有多个插件参与的中间件链 (`agent/pre-step` 6 个插件、`system-prompt/assemble` 3 个、`tools/pre-execute` 2 个)。

现有的两个服务模型对这两种相遇的处理都不够：

| 模型 | 做法 | 不足 |
|---|---|---|
| `Services/Registry.v` + `RegistryConf.v` | 状态是 `Name -> option V`；同名的第二次 `Register` 失败 | 撞名时哪一方失败取决于次序。合流定理要求 `NoFailed`，于是对撞名的执行是空真的。`reg_meet` 还排除了对别人登记的名字做 `Lookup` (free-search 的"复用") |
| `Services/Listeners.v` | 状态是回调列表，`≃` 是 `Permutation` | 合流只保证**同一个多重集**。次序被 `≃` 抹掉了，所以分发结果不在模型内 (文件头注释、`EventBus.on_not_commute`)。中间件链的次序恰恰是语义 |

本文提出一类新的服务，**贡献键**：插件不去改一张共享的表，而是声明一份带有自己标记的贡献；表是从当前全部贡献**推导**出来的，推导与贡献的先后无关。目标是让上面两处不足按构造消失，并把 R3 (相遇受控) 从插件的义务变成宿主 API 的性质。

## 1. 思路：卫生与 parameter

这个设计来自两个类比。

**卫生宏：名字带上归属。** 卫生宏给展开引入的名字打上标记，两段代码写同一个 `foo`，绑定的是两个不同的标识符。对应到这里：每份贡献带一个**标记** (tag)，由宿主按调用者的身份填写，插件无法伪造。名字分两种：

- **私有名**：按 `(tag, name)` 区分，不同标记之间永不冲突。插件内部用的路由、工具 id 属于这一种。
- **公开名**：对外可见的路径、给 LLM 看的工具名、服务名。它们是全局命名空间，卫生帮不上忙，只能**把冲突变成一个确定的值**，而不是让先到者赢。

**parameter：绑定的寿命等于作用域。** `parameterize` 的绑定在离开动态范围时自动恢复，非局部退出也一样。Cordis 的 ctx 在**键**这一层已经是这样：`ctx.provide`、`ctx.isolate` 相当于 `parameterize`，fiber 卸载时绑定自然消失。缺的是**键里面**：`webServer.register` 是对共享表的 `set!`，它的撤销要另外记账。贡献键把它改成绑定：贡献随 fiber 存亡，表是存活贡献的函数，而不是登记历史的函数。

与定理的联系：汇总定理第 3 层说干净终态"等于静态组装"。贡献键相当于把静态组装直接当成实现：对这类键，状态只取决于存活的贡献构成的多重集。`Bridge.v` 把键上的值叫作余效应上下文 (Definition 19)；在这个意义上，贡献键把"登记"从效应改写成了对余效应上下文的贡献，读取则是对推导结果的余效应。

## 2. 服务模型

贡献键是一个普通的 `Service`，演算本身不变。参数：

- `Tag`：贡献者的标记，可判定相等；在宿主里对应 loader 条目 id，在演算里对应组件 `c`；
- `Name`：名字，带一个 `public : Name -> bool`；
- `V`：贡献的值 (路由的处理器、工具定义……)，带优先级 `prio : V -> nat`；
- `≤ₑ`：条目上一个可判定的全序，用来给中间件定次序。

**状态与操作。**

```
Entry := Tag × Name × V
St    := list Entry,        s ≃ s'  :=  Permutation s s'
Op    := Contribute (e : Entry)  |  Read (q : Tag) (x : Name)
run (Contribute e) _ s := Some (e :: s, remove_first e, None)            -- 从不失败
run (Read q x)     _ s := Some (s, id, Some (resolve s q x))
```

`Contribute` 从不失败，这是与 `Registry` 最大的不同：撞名不再让某个 fiber 失败，而是体现在推导结果里。逆是"删掉一个等于 `e` 的条目"，与 `Listeners.v` 的 `remove_first` 相同，在 `Permutation` 下是精确的逆。

**推导：表。** `Read q x` 是标记 `q` 读名字 `x`，结果是

```
Res := RAbsent | ROne (t : Tag) (v : V) | RConflict
```

先取 `q` 看得见的贡献：私有名只看标记为 `q` 的贡献，公开名看全部贡献。再取其中优先级最高的、去重后的条目：没有就是 `RAbsent`，恰好一个就是 `ROne`，否则是 `RConflict`。这里的规则可以换，唯一的要求是 **对置换不变**：`Permutation s s' -> resolve s q x = resolve s' q x`。

`RConflict` 本身不列出冲突各方；各方由 E6c 的 `parties` 给出：最高优先级的贡献按全序排好，对置换不变。

**推导：链。** 中间件按 `≤ₑ` 排序后组成链：`chain s := sort (≤ₑ) s`。只要 `≤ₑ` 是全序，排序结果只取决于多重集：`Permutation s s' -> chain s = chain s'`。宿主可以按 (优先级, 标记, 值的键) 排序；插件需要排在别人前面时，显式提高优先级，而不是靠"先装"。

前缀路由也落在这里：分派时按最长前缀匹配，是解析结果上的一个确定函数。两个插件的前缀互相覆盖时，结果仍是确定的。

## 3. 与核心的接口

**不改演算。** 贡献键是 `Service` 的一个实例，与 `Registry`、`Listeners` 并列，放在 `theories/Services/`。多个服务的组合沿用 `Compose.v`。

**标记由宿主填。** 程序里写的是不带标记的 `Contribute (x, v)`；组件表在构造时把它改写成 `Contribute (c, x, v)`，就像 `Ext/Optional.v` 的 `lift` 改写子组件那样。这一层放在 `theories/Ext/Hygiene.v`，只 import 核心与 `Services/Contrib.v`、`ContribConf.v`，核心不 import 它。用组件 `c` 而不是 pid 做标记，是因为合流在重命名意义下陈述：两次调度给同一个组件的 pid 不同，但 `c` 相同。

**执行令牌与逻辑标记。** [`TokenContrib.v`](../theories/Services/TokenContrib.v) 为每份存活贡献保存独立的执行令牌。
写入拒绝已经占用的令牌，逆只撤回自己的令牌，所以相等的逻辑条目也可分别撤回。擦除执行令牌后保留逻辑标记、值和重数。
成功的操作投影到 `Contrib`；在令牌唯一且对应条目仍存活时，撤回也投影到 `Contrib` 的逆，按置换比较。
`ContribConf.v` 的合流定理适用于抽象服务 `Contrib`。`TokenContrib` 的状态等价保留令牌，文件给出了 `TokIrr` 的反例。
`token_contrib_recovery` 直接对 `TokenContrib` 应用恢复定理。`token_covers_no_read` 只要求启动程序不执行 `Read`，允许多个 fiber 贡献同一条目。
这里证明的投影限于单次成功操作和满足前提的逆。带有生命周期前提的单步与整段执行投影由下游 [`TokenErasure.v`](https://github.com/Wybxc/cordis-lint/blob/d195d3ae66d82360d13bb7d0a3e039f804f93e0e/verification/rocq/TokenErasure.v) 和 [`TokenErasureTrace.v`](https://github.com/Wybxc/cordis-lint/blob/d195d3ae66d82360d13bb7d0a3e039f804f93e0e/verification/rocq/TokenErasureTrace.v) 分别建立。
`duplicate_contributions_recover_in_core` 计算卸载一方后的实际状态与影子状态，两边都保留另一方的贡献及其令牌。

**插件剩下的义务：启动期不读别人的贡献。** `Read` 与别的 fiber 的 `Contribute` 不可交换：读到的表取决于对方是否已经贡献。这与审计里的 C5 (启动期不读有序分发的结果) 同源，也是 free-search"复用"别人路由的形状。所以相遇关系取

```
contrib_meet a b  :=  ¬ (a = Read ∧ b 是 Contribute)  ∧  ¬ (b = Read ∧ a 是 Contribute)
```

启动程序在贡献键上只做 `Contribute`，`Covers contrib_meet` 就自动成立，不需要逐对检查名字。运行期的分派 (处理请求、调用中间件) 发生在反应或宿主里，不在启动程序中。

### 冻结读取与实时读取

[OPLIB 第 7 节](OPLIB.md#7-要做的事)中的
[`FrozenContrib`](../theories/Services/FrozenContrib.v) 让 `FrozenRead` 只观察提供者在发布时
确定的冻结数据。放入贡献及其撤回只改变贡献多重集，因此读取与放入贡献可交换，
`frozen_contrib_hyps` 在全操作相遇关系下建立 `ConfHyps`。E6 的 `Contrib` 允许服务操作读取
实时贡献并解析当前登记。这类读取可能随贡献次序改变结果，所以现有的 `contrib_meet` 排除读取与贡献
之间的相遇，程序须满足 `Covers contrib_meet`。这两种代数分别服务于启动期读取稳定发布数据和按
实时贡献解析登记的需求。

## 4. 要证的命题

`Services/Contrib.v` (E6a，已完成，不依赖任何公理)：

| 命题 | 内容 |
|---|---|
| `resolve_perm` | `Permutation s s' -> resolve s q x = resolve s' q x` |
| `contrib_well_behaved` | 每个操作良态：逆在应用处撤销它，尊重 `≃`。`Read` 尊重 `≃` 正是由 `resolve_perm` 得到 |
| `contrib_inverse_uniform`、`contrib_token_irrelevant` | `UniformInv`、`TokIrr` |
| `contribute_total` | `Contribute` 从不失败 |
| `contribute_commute`、`read_commute` | 两个 `Contribute` 可交换；两个 `Read` 可交换 |
| `contribute_read_not_commute` | 对 `q` 看得见的名字，`Contribute` 与 `Read` 不可交换。这说明 E6b 的相遇关系必须排除这一对 |
| `resolve_private_local`、`private_isolated` | 私有名的解析只取决于本标记的贡献：别的标记的贡献怎么变都不影响它 (原列在 `Ext/Hygiene.v` 下，它是服务本身的性质，挪到这里) |

`Services/ContribConf.v` (E6b，已完成，不依赖任何公理)：

| 命题 | 内容 |
|---|---|
| `contrib_hyps` | `ConfHyps Contrib contrib_meet`：合流层的服务假设全部成立。`contrib_meet` 允许任意两次贡献、任意两次读取，只排除贡献与读取相遇 |
| `covers_no_read` | 组件的启动程序在贡献键上从不 `Read`，`Covers contrib_meet` 就成立，不论贡献什么名字 |
| `contrib_confluence` | 汇总定理的合流层读到 `resolve` 上：两次编排执行静止且无失败时，两边都绑定的键上，每个名字解析结果相同 |
| `contrib_static` | 同上，与静态组装比较 |
| `contrib_revertible` | 恢复层的服务假设对 `contrib_rev` 成立：`contrib_meet` 再要求两次贡献的条目不同 |
| `covers_rev_no_read` | 不读，且没有两个 fiber 会贡献同一个条目时，`Covers contrib_rev` 成立 |
| `contrib_recovery` | 汇总定理的恢复层读到 `resolve` 上：fiber 卸载后，每个名字的解析结果与略去它全部操作的影子执行相同 |

原计划的 `contrib_no_fail` 不单独陈述：`contribute_total` (E6a) 已经说明 `Contribute` 从不失败，撞名因此不会让 fiber 失败，合流定理的 `NoFailed` 前提不会因撞名而落空。

**恢复层为什么要求条目不同。** 汇总定理的恢复层要求逆在**任意**状态上都与对方的操作独立 (`RevertIndep`)，而不只是在操作发生之后的状态上 (合流层的 `RevAfter`)。从一个不含 `e` 的状态里删一个 `e` 什么也不做，再补上一个 `e` 就多出来了，所以两次相同的贡献在这样的状态上不独立。这些状态在真实执行中到不了，但定理的陈述覆盖它们。E6d 的标记让不同组件的条目天然不同；剩下的情形是同一个组件的两个副本 (不提供键、可以有多个 fiber 的组件) 贡献同一条目，需要单独排除，或者把恢复定理的前提也弱化到"操作发生之后"。后者是对核心的改进，留作未决问题。

`Services/ContribOrder.v` (E6c，已完成，不依赖任何公理)：

| 命题 | 内容 |
|---|---|
| `sort_unique`、`isort_perm_eq` | 按全序排好的两个列表互为置换时相等；所以插入排序的结果只取决于多重集。Stdlib 没有这条唯一性，在这里证了 |
| `prio_order` | "优先级高者在前，同优先级按任意全序决胜"本身是全序。宿主按这个规则排序即可满足前提 |
| `chain_perm` | 名字 `x` 下的链 (该名字的全部贡献，排好序) 只取决于多重集 |
| `parties_perm`、`parties_in` | 冲突各方 (最高优先级的贡献，排好序) 只取决于多重集，且都是 `q` 看得见的存活贡献。这补上了 E6a 里 `RConflict` 不列出各方的缺口 |
| `chain_confluence`、`chain_static` | 汇总定理读到链与冲突各方上：两次调度、以及静态组装，在每个名字下得到同一条链、同一组冲突方。这是 `Listeners.v` 给不出的结论 |

链只决定谁先运行，不让两个互不交换的处理器变得一致；它让结果只取决于贡献的集合，这正是合流所要求的。

`Ext/Hygiene.v` (E6d，已完成，不依赖任何公理)。组件表 `hprog` 把组件 `c` 启动程序里的每个贡献改成带标记 `c`，每次读取改成以 `c` 的身份读 (`retag`)；依赖、提供、子组件、处理器都不变。

| 命题 | 内容 |
|---|---|
| `opat_retag`、`hprog_tagged` | 改写后组件 `c` 的每个操作都带标记 `c`，且来自原程序的某个操作 |
| `hyg_hyps` | 合流层的服务假设对 `hyg_meet` 成立。它比 E6b 的 `contrib_meet` 宽：允许读取与**别的标记**下的贡献相遇，只要读的是私有名 |
| `hyg_revertible` | 恢复层的服务假设对 `hyg_rev` 成立 (`hyg_meet` 再要求两次贡献的条目不同) |
| `hyg_covers` | 只看程序形状就能得到覆盖条件：启动期只读私有名 (`ReadsOwn`)，且读取的组件提供某个键、因而同一时刻只有一个 fiber |
| `hyg_covers_rev` | 再加上贡献的组件同一时刻只有一个 fiber (`ContribSingle`)，恢复层的覆盖条件也成立：不同组件的条目标记不同，自然不同 |
| `hyg_confluence`、`hyg_static`、`hyg_recovery` | 汇总定理对改写后的组件表读到 `resolve` 上 |

这一层解决了原来的未决问题 1：组件在启动期读自己的私有名是允许的，它与别的组件的贡献可交换 (`read_other_cons`)。代价是读取的组件要单实例：同一个组件的两个 fiber 标记相同，彼此的贡献会出现在对方的私有名里。

原计划的 `public_conflict_det` 由 E6c 的 `parties_perm` 覆盖：冲突各方 (带标记，也就是组件) 由多重集决定。原计划的 `hyg_summary` 即上表最后一行。

## 5. 宿主侧的对应

模型对宿主提出三条要求，可以拿去对照 dsh 的实现，也可以由 checker 检查：

- **H1 owned。** 贡献经调用者的 fiber 登记：调用 `ctx.effect`，或者用生成器效应逐条 `yield`。这一条让演算里"每个操作都压入撤销项"在宿主上成立，A 类与 A′ 类因此消失。
- **H2 推导。** 宿主的表是存活贡献的函数：撞名不抛错，而是记成冲突；查询结果与登记次序无关。
- **H3 标记不可伪造。** 标记由宿主按调用者所属的 loader 条目填写，插件传不进来。

对 dsh 的 API，草拟如下 (保持 `register` 的签名，便于迁移)：

```js
// 私有路由：挂在 /plugins/<entry-id>/ 下，不与任何别的插件冲突
ctx.webServer.register({ path: 'state', handler })

// 公开路由：显式声明；撞名时双方都不生效，宿主在诊断中报告冲突
ctx.webServer.register({ path: '/token-diet', public: true, handler })

// 中间件：按 (priority, entry-id) 排序，与装载次序无关
ctx.on('tools/pre-execute', handler, { priority: 10 })
```

返回值仍是 disposer，用于提前撤销；不调用它也不会泄漏。冲突策略有两种都满足置换不变：默认"都不生效并报告"，或者"唯一最高优先级者生效" (类似 Nix 模块系统的 `mkOverride`)。不能用的是现在的"先到者生效"。

## 6. 覆盖与不覆盖

按报告的类别：

| 报告里的问题 | 贡献键 | 说明 |
|---|---|---|
| A 类、A′ 类：泄漏与"装不回去" | **消除** (经 H1) | 这是宿主一致性，不是新定理：演算本来就假定 owned |
| free-search 让出路由 | **消除** | 撞名成为 `Conflict`，不再"复用"别人的登记；启动期读别人的贡献被 `contrib_meet` 排除 |
| 跨插件撞名 (路由、工具名、提示段) | **按构造合流** | 私有名不冲突；公开名冲突与次序无关，且不让 fiber 失败 |
| 中间件链次序 | **确定** | 次序是贡献集合的函数。两个中间件语义上不可交换时，谁在前仍要有人决定，但决定写在优先级里，不取决于调度 |
| dsh-ops 的提示段序号 | 不覆盖 | 序号表是插件自己的状态，问题在插件内部先做效应、后登记逆 |
| `dshRemote` 冲突 | 不覆盖 | 这是**键**层面的冲突 (`PProvide`)。把同样的想法用到提供者选择上 (候选提供者都挂着，按优先级确定一个) 需要改演算，留作后续 |
| C2：读一次服务、复用 ctx | 不覆盖 | 由可选依赖 (`Ext/Optional.v`) 处理 |
| B 类：进程级状态 | 不覆盖 | 不在任何键上 |
| 外部资源 (端口、子进程、文件、计时器) | 不覆盖 | 它们无法推导，只能做了再撤，仍然需要 `ctx.effect` |

## 7. 验证计划

| 阶段 | 内容 |
|---|---|
| E6a | `Services/Contrib.v`：服务定义、良态、`resolve_perm`、私有名隔离。**已完成** |
| E6b | `Services/ContribConf.v`：`contrib_hyps`、`contrib_revertible`、合流与恢复的推论。**已完成** |
| E6c | `Services/ContribOrder.v`：`chain_perm`、冲突各方、中间件链的合流。**已完成** |
| E6d | `Ext/Hygiene.v`：标记改写、读自己的私有名、覆盖条件、汇总。**已完成** |
| E6e | checker 实验：宿主桩加一个"贡献模式"，插件代码不动，重跑全部场景。**已完成**，结果见下 |
| E6f | 真实宿主：在 dsh 的 `webServer` 上实现 H1、H2，重跑 `real/scenarios/` 下的 A 类与 free-search 场景。**已完成**，结果见下 |

### E6e 的结果 (2026-11-26)

**做法。** checker 加了一个开关 `CHECK_CONTRIB=1` (`checker/lib/host.mjs`、`world.mjs`)：

- H1：原来返回裸 disposer 的登记 (`webServer.register`、`registerUpgrade`、`registerFallback`、`tapIndex`、`settings.configure`) 全部改为经调用者的 fiber 登记，与 `tools.register` 相同；
- H2：任何登记表撞名都不抛错，同名的登记按多重集全部留下，快照里同一个键出现几行就是几方。

中间件按优先级排序没有做：那要改 Cordis 的事件分发，而不是宿主桩。插件代码一行没动。全量运行 `check --all` 与 `pair ds-harness-remote dsh-remote`；dsh-mobile-plugin 在满载的并行池里全部判为不稳定，与以往一样，按惯例单独重跑。

**结果：50 个见证变成 39 个。**

| | 个数 | 内容 |
|---|---|---|
| 消失 | 12 | A 类 11 个故障注入见证 (dshmarket、dsh-remote、whale-widget ×2、connect-workbuddy、qqbot、windows-mcp ×3、free-search、mobile-plugin 的 `register-2`)，以及 A′ 的 windows-mcp 卸载残留 |
| 保留，但路由残留没了 | 3 | dsh-mobile-plugin 的卸载见证与 `registerUpgrade-1` 故障见证：原来 869 行差异中 864 行是路由，现在只剩 B 类的 3 个 `globalThis` 槽和计时器计数。另一个故障点 `register-3` 在列表里显示为"新增"，内容与这两个相同，只是最短故障点从第 2 次移到第 3 次 |
| 原样保留 | 35 | B 类全部 (prime-memory 的 11 个、session-superagent、cost-meter、ds-harness-remote、pet、whale 的 dns、dsh-im)；C2 全部 (free-search 复用 ctx 的 6 个、token-diet 2 个、ds-harness-remote 2 个、dsh-remote、dshmarket 2 个)；dsh-ops 的提示段序号；`dshRemote` 的 pair 见证 |

对照预期：

- **路由泄漏全部消失。** A 类与 A′ 类里留下路由的见证共 14 个：12 个整个消失，dsh-mobile-plugin 的 2 个只剩 B 类内容。windows-mcp 在 `tools.register` 抛错时留下路由的两个见证也消失了，与预期一致。
- **dsh-ops 与 `dshRemote` 保留**，与预期一致：前者是插件内部状态，后者是键层面的冲突。
- **没有新问题。** 撞名不再抛错之后，没有插件因此出错：没有新的 fiber 失败，也没有新的差异种类。free-search 的"复用"写法、windows-mcp 把撞名吞成警告的写法，在贡献模式下都不再触发。
- **一个意外。** dsh-mobile-plugin 的两个提供者重启见证，原来报"多一个 ACTIVE fiber、多一个 TCP 监听"，现在只剩计时器计数的抖动。真实宿主上这两个见证本来就判为误报；现在看来，checker 里多出的 fiber 与它的分派器在裸登记下撞名有关。这一点没有单独核实。

**解读。** 宿主侧的 H1、H2 两条改动，消除的正好是报告里归为 A、A′ 的那一类，其余类别 (B 的进程级状态、C2 的读一次服务与复用 ctx、插件内部的序号表、键层面的服务名冲突) 一个不少。这与 §6 的覆盖表一致：贡献键解决的是"键里面的登记表"，不越界。

**复现。** 在 `checker/` 下运行：

```sh
CHECK_CONTRIB=1 CHECK_OUT=.out/contrib sh check.sh check --all
CHECK_CONTRIB=1 CHECK_OUT=.out/contrib sh check.sh pair ds-harness-remote dsh-remote
CHECK_CONTRIB=1 CHECK_OUT=.out/contrib CHECK_JOBS=4 sh check.sh check dsh-mobile-plugin
```

### E6f 的结果 (2026-11-26)

**做法。** 在真实的 dsh 0.2.2-rc.5 上实现 H1、H2。`checker/real/contrib-host.mjs` 把基线宿主硬链接复制一份 (`dsh-host-contrib`)，只改其中 `@deepseek-ai/dsh-host-webserver/lib/index.js` 一个文件：

- H1：`register`、`registerUpgrade`、`tapIndex` 改为经调用者的 `ctx.effect` 登记 (生成器效应，逐条收集)，返回值仍可调用；
- H2：同一 `(kind, path)` 的登记按多重集保存。恰好一个时照常应答；多于一个时这条路径回 409 (升级路由断开连接)，谁都不生效，与登记次序无关。

`registerFallback` 不改，H3 (私有名加前缀) 没做，因为这些场景里的路径都是公开的。基线宿主没有动 (改的是新文件，另一个 inode)，基线场景照旧可跑。插件与驱动都不改，场景文件也不改：`DSH_HOST=dsh-host-contrib sh run.sh ...`。

**结果。** 8 个场景，与 [../checker/FINDINGS.md](../checker/FINDINGS.md) 里基线宿主上的记录对比：

| 场景 | 基线宿主 | 贡献键宿主 |
|---|---|---|
| whale、dshmarket、dsh-remote、connect-workbuddy、qqbot：先占住第 2 条路由再启用，停用，撤掉占位再启用 | 内层 fiber FAILED；停用后第 1 条路由仍由旧处理器应答 (401 或 200)；撤掉占位后撞在自己留下的路由上，装不回去 | 占位时插件全部 ACTIVE；停用后路由未登记，HTTP 404；撤掉占位再启用正常，换成新处理器 |
| windows-mcp：正常停用再启用 | 停用后 `/state` 仍回 200；再启用后新实例 6 次登记全部撞名 | 停用后未登记，404；再启用后是新处理器，回 200 |
| dsh-mobile-plugin：正常停用再启用 | 停用后 286 条路由与 2 条升级路由仍挂着旧分派器；再启用后新分派器全部撞名 | 停用后路由与升级路由都是 0 条；再启用后 288 条路由、3 条升级路由全部是新处理器 |
| free-search：占住 `/mutate` 再启用 | 全部 ACTIVE，`/mutate` 由占位者应答 (HTTP 418)，插件以为是自己的 | 全部 ACTIVE，`/mutate` 回 409 `route conflict`：冲突显式化，谁都不生效 |
| webserver 连续重启三次 (对照) | dshmarket 的 fiber 4、5、6、7 地累积 | 同样累积：这是插件侧的 C2 问题，贡献键不管 |

**解读。**

- **E6e 在 checker 里的结论，在真实宿主上原样成立。** A 类的 5 个插件与 A′ 的 2 个插件，泄漏全部消失，"装不回去"也随之消失。宿主改的只有一个文件，删去与新增合计 59 行。
- **撞名从"静默地让给别人"变成"显式冲突"。** free-search 不再把设置写入接口交给占位者。代价是冲突期间那条路径对双方都不可用，插件也收不到通知 (fiber 仍是 ACTIVE)；宿主应当在诊断或日志里报告冲突，这次没有做。
- **范围之外的照旧。** dshmarket 的重启累积不变，与 §6 的覆盖表一致。

**复现。** 在 WSL 的 `checker/real/` 下运行：

```sh
node contrib-host.mjs ~/.cache/cordis-check          # 只需一次: 造 dsh-host-contrib
DSH_HOST=dsh-host-contrib sh run.sh whale-contrib scenarios/whale.json dsh-whale-widget@0.4.2
# 其余场景同 README, 名字后加 -contrib 以免覆盖基线的 /tmp 目录
```

## 8. 未决问题

1. ~~**启动期合法地读自己的贡献。**~~ 已由 E6d 解决：标记之后，读自己的私有名与别的组件的贡献可交换 (`hyg_meet`)，前提是读取的组件同一时刻只有一个 fiber。
2. **公开名的冲突策略。** "都不生效"最安全，但会让两个本来能各自工作的插件同时失效；"唯一最高优先级"需要宿主或用户给出优先级。这是产品决定，模型两种都支持。
3. **`chain_perm` 要求全序。** 两个条目在 (优先级, 标记, 值的键) 上完全相同时，它们是同一个组件的两次相同贡献，排序结果仍唯一。但"值的键"在宿主里要能比较，处理器函数本身不可比较，需要用登记时给的名字。
4. **与 `Registry` 的关系。** `Registry` 的"先到者生效"不是置换不变的，所以 `Registry` 不是贡献键的特例。两者会长期并存：现有的 owned 登记 (`tools.register`) 满足 `Registry` 的前提即可，贡献键给想要"按构造合流"的宿主一个更强的选项。
5. **键层面的推广。** 若把 `PProvide` 的冲突也改成"候选都挂着，按优先级确定一个"，`dshRemote` 一类问题也能按构造合流。这需要改演算的绑定规则，与本文分开做。
6. **其他服务的恢复前提能否弱化到"操作发生之后"。** 合流层用的 `RevAfter` 只在操作已经发生的状态上要求独立。恢复层的 `RevertIndep` 要求在任意状态上独立，所以按值撤回的抽象 `Contrib` 使用 `contrib_rev`。按令牌撤回的 `TokenContrib` 已经在 `contrib_meet` 下满足原有恢复定理。核心恢复定理能否改用 `RevAfter`，以及这是否足以支持 `Listeners`，仍待单独评估。
