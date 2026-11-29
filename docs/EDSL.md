# 插件 EDSL:按构造满足组件义务(设计草案)

目标:提供一个写插件的嵌入式语言,由它生成 Cordis 插件的 JS 代码,使组件义务(`Summary.v` 的
有界、有秩、相遇受控、完整提供,以及 PLUGIN-AUDIT 的 S1–S3、L1、R1–R2，即上一轮的 (a)–(e))随构造成立,或在编译期、链接期检查。

本文只做设计,不含证明与实现。服务一侧沿用 OPLIB.md 的贡献模型,本文讨论插件一侧。

## 1. 动机

PLUGIN-AUDIT 的结论是:差距主要在"Cordis 允许什么"与"Cordis 保证什么"之间,改进方向是把隐含的纪律
写成义务并强制执行,让"按 Cordis 的方式写"与"满足模型"成为同一件事。lint 与 EDSL 是强制执行的两种方式:

| | lint | EDSL |
|---|---|---|
| 作用对象 | 现有的 TS 插件 | 新写或改写的插件 |
| 能做到的 | 找 bug | 义务按构造成立 |
| 代价 | 只能近似,漏报误报都有 | 要重写,表达力受限 |

两者互补。本文只讨论 EDSL。

真正起作用的不是"生成 JS",而是**程序在激活之前是一份数据**,可以被分析、被不同地解释。

## 2. 分层与可信基

```
插件源码 (EDSL)
   │  多个解释
   ├─→ JS 生成器 ──→ 生成的插件 ──→ 垫片 (rt) ──→ Cordis
   ├─→ 演算执行器 (proto 的随机调度器)
   ├─→ 静态分析 (键集、ops_k、有界、完整提供)
   └─→ 初始 AST (与 Rocq 的 Prog 对应)
```

生成的代码不直接调用 Cordis 原语,而是调用一个薄的运行时垫片 `rt`。原因是 Cordis 的语义与演算不同:

| Cordis | 演算 | 垫片的做法 |
|---|---|---|
| `Promise.all` 并发执行 disposer | LIFO 串行撤销 | 串行、逆序执行撤销栈 |
| 按回调身份注销 | 按令牌撤回 | `put` 返回按令牌撤回的 disposer |
| 启动函数中可以任意 `await` | 每个服务操作是原子步 | 操作内部不 `await`,只在操作之间 |
| `ctx.get` 可读任意服务 | 只能访问 d ∪ p | 只暴露声明过的键 |

可信基 = 垫片 + JS 生成器。两者都要尽量小。

## 3. 语言的形式

### 3.1 tagless final

插件写在一个抽象签名上,每种用途是一个解释。需要的解释至少有:

1. **JS 生成**:输出调用 `rt` 的代码;
2. **演算执行**:在 proto 的调度器里运行,用于差分测试;
3. **静态分析**:键集、每个键上的操作集 `ops_k`(判断相遇要用)、有界、完整提供;
4. **初始 AST**:生成与 Rocq `Prog` 一一对应的结构;
5. 文档、美化打印。

给某个服务加专用操作只需扩展签名。

### 3.2 关键约束:结果只能在对象语言中检查

不论 initial 还是 final 编码,只要续延是宿主闭包、能在宿主层面对操作结果做 `if`,分析解释器就看不到这个分支,
无法枚举到达 `Done` 的路径。所以:

- 操作结果的类型是 `repr`,宿主只能把它传给对象语言的组合子;
- 分支是签名中的方法(`if/r`、`case/r`):分析时走两边,生成 JS 时输出 `if`,执行时求值;
- 续延用 HOAS 写:`(bind (read cfg) (λ (c) ...))` 中的 `c` 在分析器中是符号,在生成器中是 JS 表达式,
  在执行器中是实际值。

这把"程序看不到状态,只能根据结果分支"变成语言层面的约束。贡献模型下分支的来源只有 F 与静态数据
(`Put` 没有结果,`Read` 读的是常量 F),所以路径枚举很便宜。

### 3.3 与 Rocq 的对应

tagless final 的程序是 `Prog` 的 Church 编码。在 Rocq 中可以把签名写成 record,`Prog` 是它的初始代数;
Racket 一侧的"初始 AST"解释就是这个初始代数。于是 Racket 中写 final、Rocq 中证 initial,
中间需要的桥只有这一个解释。

## 4. 宿主语言

### 4.1 Racket 的做法

tagless final 在 Haskell/OCaml 中由类型检查保证对象语言良类型。Racket 没有,Typed Racket 缺高阶类型,
抽象不了 `repr`。改用 Racket 自己的机制:

1. **语义**:字典传递,一个解释是实现签名方法的结构体,程序是 `(λ (S) ...)`(或用 parameter 隐式传递)。
2. **纪律**:`#lang cordis` 只导出组合子,插件模块拿不到 Racket 的 `if`、`set!`、`require`,
   宿主层面的检查写不出来。语言限制代替类型。
3. **声明与静态检查**:`define-plugin` 宏在展开期检查 `#:inject`/`#:provide` 与程序中用到的键一致,
   报错指向源码位置。

```racket
#lang cordis
(define-plugin pet
  #:inject (tools config)
  #:provide (pet-api)
  (provide pet-api (js "./api-init.js"))
  (bind (read config)
        (λ (cfg)
          (if/r (field cfg 'enabled)
                (put tools (tool "pet" #:exec (js "./exec.js")))
                (done)))))
```

### 4.2 与 Haskell/OCaml 的比较

| | Racket | Haskell/OCaml |
|---|---|---|
| 程序检查不了结果 | 语言限制,工程上的封闭,漏导出一个绑定就破 | Haskell 中是参数性,`forall repr. Sym repr => repr a` 的 free theorem;OCaml 中不是:多态相等、`compare`、`Hashtbl.hash`、`Obj.magic` 对抽象类型都能用,只在"不用这几个函数"时成立,要靠遮蔽或 lint,见 10.2 |
| 键集 k ∈ d ∪ p | 展开期检查 | 放进类型:OCaml 多态变体 ``[< `Tools \| `Config ]``;Haskell 的 indexed monad 还能跟踪已提供的键 |
| 完整提供 | 展开期枚举路径 | 可做成类型检查(代价高) |
| 有秩、相遇受控 | 链接期 | 链接期(全局性质,进不了类型) |
| 报错 | 完全可定制 | 类型层编码的报错难读 |
| 表层语法 | 自由 | 受限 |
| 生成 JS | quasiquote 构造 JS AST | 需要另写 |
| 现有代码 | `programs/cordis*.rkt` 的调度器可直接复用 | 无 |
| 验证运行时 | 无 | Rocq 抽取到 OCaml,再经 Melange 或 js_of_ocaml 到 JS |

最后一行是 OCaml 最强的理由:演算的解释器(LIFO 撤销、按令牌撤回、`target` 追赶)可以在 Rocq 中写和证,
再抽取成 JS 运行时,可信基中最微妙的部分从手写变成抽取。这条路原则上可行,但抽取代码中的 `Obj.magic`、
性能、与 Cordis 的 Promise 接口对接都要实测。

**决定(暂定)**:两步走。先用 Racket 定签名与表层语言(便宜,复用 proto);签名稳定后,把运行时放到
Rocq → OCaml → JS 上。插件 EDSL 是否迁到 OCaml,看抽取路线是否走通再定。签名本身与宿主语言无关,
迁移成本主要在表层语法与展开期检查。

## 5. 义务如何保证

| 义务 / 审计项 | 保证方式 | 时机 |
|---|---|---|
| (a)(b) 访问的键在 d ∪ p 中,p 静态 | `inject`/`provide` 元数据由程序生成;`ctx` 只暴露声明的键 | 构造 |
| 有界 | 启动程序中没有一般递归;宿主层的循环在生成时展开 | 构造 |
| 相遇受控 | 只有 `Read`/`Put`,G 取全关系 | 构造 |
| 完整提供 | 枚举到达 `Done` 的路径 | 编译期 |
| (d) 效应都登记在 fiber 上 | 只生成经 `rt` 登记的调用;资源用 `resource`(第 6 节) | 构造 |
| (e) 反应用子 fiber 承载 | `on` 处理器编译成子 fiber(`O-React`) | 构造 |
| 有秩 | 对整张组件表检查依赖与 spawn 无环;混入手写 JS 插件时只覆盖 EDSL 部分 | 链接期 |

### 5.1 载荷

业务逻辑(工具的 `execute`、路由处理器)是不透明的 JS 载荷 `(js "...")`:生成器原样嵌入,执行器换成
Racket 桩,分析器当作未知。载荷若捕获 `ctx`、碰 `globalThis` 或模块级状态,保证就漏了。JS 无法强制隔离,
所以保证的形式是**载荷满足纪律时成立**:

- 载荷收到受限的能力对象,不收到 `ctx`;
- 启动代码中读到的值(如 F 中的配置)以函数参数传给载荷,不经闭包或全局变量;
- lint 检查载荷文件不引用 `ctx`、`globalThis`,没有模块级可变状态。

外部持久世界(文件、凭据、配置文件)不在定理范围内(审计结论 3)。

### 5.2 与外部世界的边界

演算的性质(合流、恢复精确、级联卸载)说的是受管状态 S:绑定、贡献多重集、fiber。外部世界不在 S 中,
所以和外部交互之后,性质变成**相对于载荷义务**的:外部一侧满足义务时性质成立,与总结定理把服务规格当作
假设是同一种结构。插件与外部只有四条通道:

| 通道 | 方向 | 演算还保证什么 | 前提 |
|---|---|---|---|
| 事件 `on`/`emit` | 外 → 内 | 全部:反应是子 fiber,效应入栈,随父撤销 | 无;终态依赖事件序列,合流指给定输入时与调度无关 |
| 资源 `resource` | 内 → 外,加载时 | 恢复精确延伸到外部世界 | `release` 确实是 `acquire` 的逆(载荷义务) |
| 载荷闭包 `js` | 内 → 外,调用时 | 卸载后闭包作废,调不到 | 闭包运行时做什么不归演算管;它发起的异步工作卸载后是否停止,也不管 |
| 读外部状态 | 外 → 内 | 语言中没有这个原语 | 由边界插件把外部来源提供为一个键(如 `config`),外部变化即重新 provide,依赖者按 L 规则重载 |

原型最初有两个漏洞,现已补上(`rt.js`):

1. **载荷在加载时运行。** `(js p e …)` 原先编译成 `payload(p)(e …)`,工厂在加载时被调用,它的效应不入撤销栈,
   结果还能经 `eq` 进入 `if`,外部世界因此能影响控制流。现在编译成 `I.lazy(p, [e …])`:加载时只求值参数
   (都是 S 中的数据),连 `require` 都不做;宿主第一次调用闭包时才构造。加载期间载荷效应为零,
   对这个值做条件判断只能得到常量(函数恒为真,`===` 恒为假)。所以不需要在类型上把载荷值与普通值分开。
2. **卸载后闭包还能用。** 撤回 put 只是把贡献从 C 中删去,宿主若缓存了 `exec` 照样能调用。现在 put 与
   provide 的值里的函数都包上可撤销的包装(`seal`),撤销对应的操作时作废,之后调用即抛 `revoked`。
   重新加载产生新的闭包,旧的不会复活。经别的插件转手贡献的函数会再包一层,任一层作废即作废。

`resource` 的载荷模块在加载时 `require`,模块顶层代码会运行;这属于 `acquire` 的一部分,由同一条义务覆盖。
可信基于是成为:垫片 + 生成器 + 载荷,载荷的义务是**工厂与模块顶层无外部效应、`release` 逆 `acquire`**。
`release` 失败时的语义已在 `errors/Resource.v` 中定下:受管状态照常撤销,外部资源记为泄漏,只作诊断,
不标在 fiber 上;无论哪些释放失败,核心定理在 S 上照样成立,且没有静默的泄漏(`rinv_reachable`、`all_unloaded`)。
垫片按此实现(2026-11-29):`release` 抛错时记入 `leaked`,fiber 照常卸载;`Manager.resources()` 给出仍持有、
已释放、已泄漏三类。
剩下演算说不了的只有闭包本身做得对不对,那本不是生命周期演算的事。调用期的效应若需要管理(如 `exec` 启动子进程),
下一步是给闭包一个随插件卸载而关闭的作用域,在其中获取的资源一并释放。

**资源句柄(2026-11-29)。** 这个作用域现在有了一半:`resource` 的结果交回程序的是一个不透明句柄(`rt.js` 的
`handle`),不是资源本身。句柄是冻结的空对象,只由程序决定(哪次 `resource` 得到哪个),所以交回程序不会让
外部世界进入控制流。程序只能把它作为参数交给载荷(`I.lazy` 的参数、别的 `resource` 的参数),载荷在构造时
取到资源本身;资源释放后句柄作废,再构造即抛错。用到句柄的 put 必然在 `resource` 之后入栈,于是先撤销:
闭包作废总在资源释放之前。多个闭包因此可以共享一份随插件卸载而释放的状态(计时器、缓存、连接),
这正是 dsh 插件业务逻辑的常见形状(10.7)。还没有的一半是闭包在调用期新获取的资源:它们仍要由载荷自己
挂到某个已获取的资源上。

## 6. 表达力

对照 PLUGIN-AUDIT 上一轮的 6 个插件 (本轮扩充到 26 个，结论见该文档)。

### 6.1 已经能表达的

- 登记类扩展:工具、路由、slot、监听器、`tools.restrict`、覆盖写配置,都是带优先级的 `Put`(OPLIB 第 5 节);
- 提供者的配置给依赖者读:F 与 `Read`;
- 按功能拆分的子 fiber:dsh-context 的 `watch*Channel` 即带依赖的 `Spawn`;
- 运行期反应:子 fiber;
- 业务逻辑:载荷。

### 6.2 缺口(按优先级)

1. **资源原语 `resource`。** 计时器、子进程、裸 disposer 的路由是审计中最常见的 bug(d)。在载荷中成对给出
   acquire/release,登记在 fiber 上,按 LIFO 释放。它作用于外部世界,恢复精确性不覆盖,但保证卸载后不泄漏。
   没有它,EDSL 消不掉最该消掉的那类 bug。
2. **可选依赖。** 6 个插件都有(dsh-context 约 30 处)。没有它,作者只能硬依赖(在缺服务的宿主上停在 PENDING),
   或在载荷里偷偷 `ctx.get`。演算中的扩展:视图 ω 允许可选键取 ⊥,提供者出现或消失时 `target` 改变,
   fiber 重新加载。仍由 `target` 驱动,静态组装在有秩时仍唯一;合流的证明要重做。
   **已形式化**(EXTENSIONS.md 第 1 节,E1a–E1e):出现与消失两个方向一律重载,秩沿可选依赖边也要递增;
   安全、不死锁、终止、恢复、合流(含 spawn 与编排交错)都已证,合流限子组件无可选依赖(E1f 暂不做)。
   原型中的 `read?` 已按这个语义实现。
3. **带谓词的贡献。** "有 `ls` 才起别名"、按 `desktopProfiles` 选分支这类逻辑,OPLIB 推给 view,但 view 由
   服务作者写,插件需要新的条件时服务未必支持。改为贡献携带纯谓词,如 `(put shell (when-present 'ls alias))`,
   由 view 在最终的多重集上求值。否定("没有 X 时才生效")会产生非单调不动点,需要分层,或只允许正条件。
   仍未定。贡献键(CONTRIB.md)已经把"表是存活贡献的函数"做成了服务模型,谓词若进语言,应当作为贡献键的
   推导函数的一部分,而不是另开机制。
4. **异步初始化。** 如 dsh-pet 下载 Electron、读文件后再登记。演算中操作是原子步,没有"启动中途 await
   外部 IO"。候选:做成结果不透明的外部读取操作(重放结果可能不同,合流对它不成立,要明说);或要求移到
   Active 期间的反应中。
   **已定**(`errors/Async.v`,errors/DESIGN.md 5.2):采用前者,形式是**确定的外部读取** `EExt e κ`。
   外部世界是输入 `world : 组件 → 请求 → option 回答`,一次运行中同一请求同一回答;按世界展开后就是核心程序,
   核心定理原样适用,合流说的是同一个世界下的执行。需要外部数据的服务操作写成"`EExt` 之后跟一个操作,
   外部数据作为参数"(DESIGN.md D6 的 prepare/commit)。重新读取外部世界由编排者替换组件完成。
   外部拒绝与程序失败可以区分(`AsyncKind.v`)。语言中尚无对应的原语,见第 12 节。
5. **运行期可变设置。** F 冻结。用户在运行期改设置只能作为反应 `Put`,"最近一次生效"需要时间顺序。
   反应不在合流定理内,这里可以放宽。

### 6.3 刻意不支持

- ~~**交集生命周期**~~ 已支持(10.9):带作用域的反应 `(on ev (x) #:scope agent e …)` 即演算的 `I-React n i e`
  加上对 agent 条目键的依赖(EXTENSIONS.md 第 3 节,`Ext/Intersect.v`);`tools.restrict` 是 agent 作用域的端口。
  把子插件挂进别人的上下文(dsh-ops 的 `agent.ctx.plugin`)还没有端口。
- **编排者**(dshmarket):需要另一套语言与义务。义务已经定下(O1–O5,`Ext/Orchestrator.v`),编排者是输入源
  而不是父 fiber,仍不放进插件 EDSL。
- **元层**(猴补丁、`internal/get`、`internal/dispatch`):排除。

### 6.4 覆盖面粗估

| 插件 | 现在 | 补上 6.2 的 1–4 之后 |
|---|---|---|
| dsh-windows-mcp | 差资源与可选依赖 | 基本能写,`restrict` 走 view;已改写(10.10),`restrict` 走带作用域的反应里的资源 |
| dsh-whale-widget | 差资源 | 能写 |
| dsh-pet | 差可选依赖、子进程、异步下载 | 能写 |
| dsh-context | 可选依赖过多 | 大部分能写,猴补丁除外 |
| dsh-ops | 交集生命周期、运行期设置 | 一部分 |
| dshmarket | 编排者 | 不在范围内 |

## 7. 表达力之外的可用性

- **载荷传参**:见 5.1。必须有明确的通道,否则作者会绕过去。
- **调试**:生成的 JS 带 source map,指回 EDSL 源码。
- **报错**:违反义务时用插件作者的话说,例如"两个插件可能同时登记同名工具",而不是"meet 关系不在 G 内"。
- **采用**:第三方作者写 TS。Racket 版是研究产物;给人用时,同样的约束可以做成 TS 库(类型限制 `ctx` 上的键,
  程序先构造成数据,解释器检查后再激活)。

## 8. 验证

Rocq 证的是演算,生成的 JS 在真实 Cordis 上的行为与演算之间还没有桥。在走通第 4.2 节的抽取路线之前,
用差分测试:同一份 EDSL 程序,一边在 proto 调度器中随机调度,一边生成 JS 在真 Cordis 上运行,比较 view 的值。

演算与真实 Cordis 之间的差分测试已经有了(`difftest/`):从 `Calculus.v` 抽取 `step`,把 Cordis 上记下的
事件序列逐步重放,插件可以写成 async 生成器,即 EDSL 的写法。它测的是 Cordis ⊆ 演算,插件由规格生成,
不经 EDSL(下面的 edsl 写法除外)。

EDSL 程序经适配层(`edsl/runtime/cordis.js`,10.5)在真实 Cordis 上运行的对拍也已经做了(`DIFFTEST_STYLE=edsl`):
除了宿主层的差异 c,与演算全部一致,差异 e 消失。

`rt.js` 与抽取的 `step` 的对拍也已经做了(`difftest/rt/`,2026-11-29,research/README.md 课题 6):同一组用例
在 `rt.js` 上运行,每走一步就在演算上走对应的标签并比较状态,粒度比落定细。服务实例是贡献多重集
(`Services/Listeners.v`)。结果与发现的 bug 见 difftest/README.md "rt.js 对拍"。

## 9. 要做的事

状态截至 2026-11-29。

| # | 事项 | 状态 |
|---|---|---|
| 1 | 定签名:贡献模型的 `Read`/`Put`、`Provide`、`Spawn`、`on`、`if/r`/`case/r`、`resource`、`js` 载荷 | 原型完成(第 10 节);要跟上演算的部分见第 12 节 |
| 2 | Racket 实现:`#lang cordis`、`define-plugin`、四个解释(JS 生成、演算执行、静态分析、初始 AST) | 三个解释完成,另有 OCaml 版;演算执行的解释没有做 |
| 3 | 写垫片 `rt`(手写版) | 完成;已补上 restart、失败按视图记录、释放失败的记录,与 keys/、贡献键的不一致见第 12 节 |
| 4 | 演算扩展可选依赖,重做合流证明(Rocq) | 完成(EXTENSIONS.md E1a–E1e) |
| 5 | 第一批改写:dsh-windows-mcp、dsh-whale-widget。它们主要是路由加工具,而它们的 bug 正是 (d) 类泄漏,最能检验 `resource` 与语言的实际可用性 | 完成:dsh-whale-widget(10.7)、dsh-windows-mcp(10.10),都由前端生成,在真实宿主上与原插件对照跑过 |
| 6 | 差分测试 | 演算对 Cordis 已有(`difftest/`);`rt.js` 对抽取的 `step` 已做(`difftest/rt/`);EDSL 程序经适配层在 Cordis 上已做(`DIFFTEST_STYLE=edsl`,第 8 节) |
| 7 | 评估 Rocq → OCaml → JS 的运行时抽取 | 未尝试;`difftest/Extract.v` 已能把 `step` 抽到 OCaml,js_of_ocaml 已装好 |

## 10. 原型(2026-11-19)

代码在 `edsl/`,`sh edsl/check.sh` 在 WSL 中跑全部检查。Racket 与 OCaml 各实现了第 9 节第 1–3 步中的签名、
三个解释(初始 AST、JS 生成、静态分析)和链接期检查,垫片 `rt` 是手写的。示例是 7 个插件,覆盖
贡献、冻结的 F、可选依赖、资源、反应、spawn、有条件生效的贡献(由 view 判断)和同名冲突。

### 10.1 结果

- **两版输出逐字相同**:同一组插件的 AST、JS 和分析报告逐字节相同。签名确实与宿主语言无关;
  迁移的成本只在表层语法和检查方式上。
- **生成的 JS 满足生命周期性质**:在 `rt` 上测试通过以下几项:200 个随机调度(随机安装顺序、
  安装之间随机走若干步)到达同一终态;卸载 pet 等于没装过 pet;可选依赖出现和消失时重新加载;
  反应的效应随父 fiber 撤销;撤走提供者时依赖者级联卸载;全部卸载后资源计数归零;
  加载期间(包括 200 次随机装卸)载荷工厂一次也没被调用;卸载后宿主缓存的闭包调用即抛错(见 5.2)。
- **JS 中程序的形状**:插件体是生成器,每个 `yield` 是一个原子操作,放弃加载就是 `gen.return()`。
  生成器就是 JS 中的 free monad,与 `Prog` 一一对应。`seq` 编译成带标签的块,`done` 编译成 `break`。

### 10.2 两个宿主的比较(实测)

| | Racket | OCaml |
|---|---|---|
| 未声明的键 | 展开期报错,中文信息,指向源码位置 | 类型错误:"does not allow tag(s) `Agents" |
| 反应中 provide | 展开期报错 | 类型错误:反应的 `'p` 是 `no_provide` |
| 宿主层面检查结果 | 写不出来,但报错是 syntax-parse 的通用信息 | 模式匹配写不出来;**多态相等 `=` 能通过类型检查**,只在生成时因比较函数值而抛异常 |
| 完整提供、有秩 | 分析器 | 分析器(与 Racket 相同的报告) |
| 声明列表 ⊆ 键集 | 展开期 | 类型(列表中的键必须在标注里) |
| 键集 ⊆ 声明列表 | 展开期 | 只能靠分析器 |
| 作者的负担 | 无标注 | 每个插件要写键集标注;插件名与键名会互相遮蔽 |

两点是实现时才发现的:

1. **Racket 的解释必须在渲染的整个动态范围内生效。** 续延在渲染时才被调用,如果只在构造 repr 时
   `parameterize` 解释,就会在调用续延时丢掉它。用 parameter 实现字典传递很脆弱;OCaml 的 functor
   在静态上确定了解释,没有这个问题。
2. **OCaml 的参数性有漏洞。** 多态相等、`compare`、`Hashtbl.hash`、`Obj.magic` 对抽象类型都能用,
   所以"程序检查不了结果"不是 free theorem 给出的保证,而是"不用这几个函数"时才成立。目前 repr 恰好是函数,
   误用会在生成时抛异常,但换一种表示(比如字符串)就会悄悄通过。补救办法:在插件模块中遮蔽这几个函数,
   或者用 lint 检查。第 4.2 节表中"参数性"一行已按这一点修正。

另外,OCaml 键的定义需要协变的 `type +'k t`,否则在值限制下 `Key.v "tools"` 不能多态。
dune 在 `/mnt/d` 上建不了 socket,构建目录要放在 Linux 文件系统中。

### 10.3 垫片

写测试时在 `rt` 里发现了一个 bug:`emit` 一边遍历累加器一边往表头插入,于是无限循环。
这说明手写的垫片本身就需要验证,支持第 4.2 节中把运行时改为从 Rocq 抽取的方向。

### 10.4 没有做的

- 垫片不在真实的 Cordis 上运行,`rt` 是一个独立的演算实现。(2026-11-29 已有 Cordis 适配层,见 10.5。)
- 没有和演算做差分测试,测试直接检查 `rt` 上的性质。(2026-11-29 已补上:对照物是 `difftest/` 抽取的 `step`,
  而不是 proto 的解释器,见第 8 节。)
- 带谓词的贡献没有进语言,示例中的条件生效靠的是 view 解释贡献中的数据(`when` 字段)。
- 异步初始化、载荷 lint、source map 没有做。载荷义务(5.2)目前没有任何检查。异步初始化的语义已定(6.2 第 4 条)。
- 载荷闭包调用期的作用域(卸载时停止它发起的异步工作、释放它获取的资源)没有做。
- Rocq → OCaml → JS 的运行时抽取没有尝试(js_of_ocaml 已装好)。

以上截至 2026-11-22 原型提交时;之后原型没有改动,演算一侧的进展对它的要求见第 12 节。

### 10.5 Cordis 适配层(2026-11-29)

`runtime/cordis.js` 把生成的插件变成真实 Cordis 的插件:`toCordis(plugin)` 返回 `{ name, inject, apply }`,
只用 `apply` 收到的 `ctx`,不引用 Cordis 本身。第 2 节表中的四处差别这样处理:

| Cordis | 适配层 |
|---|---|
| `Promise.all` 并发执行 fiber 上的 disposer(差异 e) | `apply` 交出的第一项是唯一的 fiber 级 disposer,它按逆序逐项 `await` 适配层自己的撤销栈。`ctx.provide`、`ctx.plugin`、`ctx.on` 的 disposer 一登记就从 fiber 上摘下,放进撤销栈。这是唯一碰 Cordis 内部(`fiber._disposables`)的地方 |
| 启动函数中可以任意 `await` | `apply` 返回 async 生成器,一条指令一次迭代;Cordis 在两次迭代之间检查 epoch,变了就放弃加载 |
| 按回调身份注销 | 贡献是条目对象,撤销时按身份删掉这一项,值经 `seal` 包装、撤销即作废 |
| `ctx.get` 可读任意服务 | 读写只按声明的 inject/optional/provide 解析;服务名是 `edsl_<键>` |

守卫不用另做:Cordis 卸载提供者之前本来就先等全部依赖者卸载(`fiber.ts` 的 `_unload`)。

**可选依赖。** Cordis 没有可选依赖。有可选依赖的插件变成外壳 fiber:只 inject 必需依赖,监视可选依赖的
提供者是否 Active,按在场集 S spawn 内层 fiber(inject 必需依赖 ∪ S),S 变了就卸载内层、按新的 S 重新
spawn。语义就是 Ext/Optional.v 的"在场集变化时一律重载",区别在于重载的是内层,外壳的状态只反映必需依赖。

**测试**(`test/cordis.mjs`,`check.sh` 的最后一步)。在 dsh 自带的 Cordis 上跑 `test/run.js` 的各项:
静态组装、50 个随机安装顺序(安装之间随机让出事件循环)终态相同、卸载 pet 等于没装过、可选依赖出现和消失时
重载、反应随父 fiber 撤销、撤走提供者时级联卸载、卸载后闭包作废、释放失败记为泄漏、程序失败时已登记的
效应撤销;外加一项 Cordis 本身不保证的:父 fiber 等子 fiber 移除之后,才撤销 spawn 之前的效应。12 项全部通过。
最后这一项做过变异检查:把子 fiber 的 disposer 留在 Cordis 的 fiber 上(即用 Cordis 自己的并发卸载),
子 fiber 释放资源时父 fiber 更早的贡献已经被撤掉,测试失败,即差异 e 在生成的插件上复现。

写的时候遇到的两处:

1. **`apply` 必须是箭头函数。** 普通 `function` 会被 Cordis 当成类,用 `new` 调用,返回的生成器被当作实例,
   插件体一次也不运行,fiber 却照样 ACTIVE。difftest 的注释里记过同一件事。
2. **外壳的换代任务要由外壳的 disposer 收尾。** 换内层是一串异步动作;最初内层的 disposer 留在外壳 fiber 上,
   外壳卸载时排队的任务还可能再 spawn 一个内层,它的 disposer 登记在外壳已经清空的列表之后,永远不会执行,
   每次装卸泄漏一个资源。现在外壳的 disposer 先停队列,再卸载当前内层,内层的 disposer 只由它负责。

**还没有做的。**

- ~~只在 Node 里直接加载 Cordis 源码运行,没有进 dsh 宿主;服务只有 EDSL 自己的贡献绑定。~~ 已有 dsh 服务端口,
  并在真实宿主上跑过,见 10.6。
- ~~适配层没有进对拍。~~ 已接进 `difftest/`(`DIFFTEST_STYLE=edsl`,同日):组件库写成 EDSL 程序,经适配层
  在 Cordis 上运行,事件序列在以贡献多重集为服务的演算实例上重放。长度不超过 4 的 269 799 个用例中,
  除了宿主层的差异 c(插入时不检查提供冲突,1 452 个,与其他写法相同),全部与演算一致;差异 e 在 fn、gen
  写法下有 5 000 多个,这里为 0。变异检查见 difftest/README.md "EDSL 写法"。对拍用的插件是手写的 EDSL 程序
  对象,不是 Racket/OCaml 前端生成的 JS,但两者形状相同,都经 `toCordis`。
- ~~失败按视图记录(`ViewFail.v`)在适配层上沿用 Cordis 的行为。~~ 已跟上(同日)。Cordis 里失败的 fiber
  只能经 `update()` 恢复,依赖换了实例也不重跑(`Fiber._setEpoch` 见 `_error` 即返回)。Cordis 的 epoch 是
  "修订号 + 每个依赖实例的 uid",去掉修订号正是演算的视图,所以适配层接住每个 fiber 的 `_setEpoch`:
  记下失败那次加载的视图,新视图与它不同就清除 `_error`(VClear),再交给原来的 `_setEpoch`。新视图非空
  就重新加载;为空(依赖消失)就停在 PENDING,并补发一次状态事件。不看修订号,是因为 `restart()` 只加
  修订号,而 ORestart 对失败的 fiber 不起作用;已 dispose 的 fiber 走 Cordis 自己的卸载路径,不清除。
  VClear 只作用于 Inactive 的失败 fiber:失败的加载还在卸载时视图就变了,要等卸载完再用 `_refresh()` 按当前
  的提供者重算视图。第一版没有这一条,在卸载中途就清除,长度 4 的对拍查出 32 个分歧(Cordis 报 PENDING,
  演算还在 Unloading),长度 3 的用例覆盖不到。
  这是适配层碰 Cordis 内部的第二处(`_setEpoch`、`_error`、`_runner`、`_updateState`)。
  检查:`edsl/test/cordis.mjs` 一项(同一视图下停在 FAILED、restart 不清除、提供者消失即 PENDING、换了提供者
  即 ACTIVE;去掉这层即失败);difftest 的 edsl 写法改用 `ViewFail.v` 重放(difftest/README.md "EDSL 写法");
  真实宿主上无可选依赖的演示插件重跑 P2,撞名失败后重启 webServer 即恢复(10.6)。

### 10.6 dsh 服务端口(2026-11-29)

端口让 EDSL 的键直接对应宿主已有的服务(`cordis.js` 的 `definePort`;dsh 的端口在 `runtime/dsh.js`):

| 键 | put 的值 | 落到 | 宿主的登记 |
|---|---|---|---|
| `tools` | `{ name, description, parameters, output, execute, when? }` | `tools.register(def, { when })` | owned:经调用者的 `ctx.effect`,同层重名抛错 |
| `webServer` | `{ kind?, path, handler }` | `webServer.register(route)`,`kind` 默认 `exact` | bare:只返回裸 disposer,重名抛错 |
| | `{ upgrade: path, handler }` | `webServer.registerUpgrade` | bare |
| | `{ tapIndex: transform }` | `webServer.tapIndex` | bare |

两种登记在适配层里一样处理:登记返回的 disposer 放进撤销栈,owned 的同时从 fiber 上摘下。于是 bare 登记
也随卸载、中途失败和放弃加载按 LIFO 撤销。checker 的 A 类见证(先登记一批路由、最后才统一登记撤销,中途
撞名就泄漏)和 R1(先做效应、后登记逆)在这种写法下写不出来。宿主拒绝登记时抛错,即演算中被拒的操作,
加载失败并撤销已经登记的部分。端口没有冻结部分,不能 `read`;EDSL 插件也不能 `provide` 端口键。
`tools.restrict` 要 agent 的作用域,属于交集生命期,~~还没有端口~~ 已是 agent 作用域的端口(10.9)。

改写 whale-widget 时(10.7)又加了两种端口:

| 键 | 用法 | 说明 |
|---|---|---|
| `events` | put `{ event, handler }` → `ctx.on(event, handler)`,owned | 环境端口:不是服务,不进 Cordis 的 inject,总在场。监听器是对事件总线的贡献(OPLIB 第 5 节),随卸载撤销。与 `I.on` 不同:`I.on` 的反应是子 fiber,效应入栈;这里的 handler 是载荷,只在调用期运行 |
| `credentials`、`connection`、`deepseekAccount`、`sessionTitle` | `read` 得到宿主服务本身 | 只读端口:服务作为能力交给载荷。服务换了实例,Cordis 按 inject 重载依赖者,与读一个 EDSL 提供者的 F 相同。老宿主上没有的写进 `optional`,出现或消失时重载 |

**在真实宿主上的结果**(`edsl/dsh/demo/`,场景 `checker/real/scenarios/edsl-demo.json`,npm 发布版 dsh
0.2.2-rc.5)。演示插件用 EDSL 写,登记两条路由和一个工具,载荷经 `I.lazy` 惰性构造:

| 步骤 | 结果 |
|---|---|
| 装上 | ACTIVE;`/edsl-demo/*` 两条路由,GET 200;工具已登记 |
| 停用 | 路由 0 条,GET 404;工具消失 |
| 驱动占住第 2 条路由,再启用 | FAILED(`duplicate exact route "/edsl-demo/b"`);第 1 条路由已撤销,GET 404,表上只剩驱动的占位;工具未登记 |
| 撤掉占位,停用再启用 | ACTIVE;两条路由,工具已登记 |
| 停用 webServer | 插件 PENDING,工具随之撤销 |
| 重新启用 webServer | 插件重新 ACTIVE;两条路由重新登记(新的处理器),GET 200;工具已登记 |
| 最后停用 | 路由 0 条,工具 0 个 |

适配层跟上 ViewFail 之后(10.5),又用它重跑了 checker 的 P2 序列(`scenarios/p2-edsl-demo.json`,由
`make-fault-restart.mjs` 生成):占住第 2 条路由后启用,FAILED,第 1 条已撤销;接着重启 webServer,
**ACTIVE,两条路由,GET 200**。原插件在同一序列下内层一直 FAILED,只有重启插件才恢复(checker/FINDINGS.md P2)。
演示插件没有可选依赖,是单个 fiber,所以这里的恢复来自适配层,不是来自外壳结构。

第三行是与 checker 的 A 类插件(dshmarket、dsh-remote、dsh-whale-widget 等)对照的那一步:它们在同样的
撞名下留着第 1 条路由,由已经失败的旧实例应答,直到宿主重启。

写的时候遇到一处:演示插件的 `package.json` 声明了 `"type": "module"`,同目录下 CommonJS 写的载荷要用
`.cjs` 扩展名,否则路由一被调用处理器就抛错(宿主答 400)。

**还没有做的。** ~~演示插件是手写的程序对象,前端还不知道端口键。~~ 已补上(10.8):演示插件与 whale 都由
前端生成。第 9 节第 5 步的两个插件都已改写(10.7、10.10)。

### 10.7 改写 dsh-whale-widget(2026-11-29)

`edsl/dsh/whale/` 是 dsh-whale-widget 0.4.2 的改写。原插件 4926 行,业务逻辑(余额、记账、角色、音效、
信任栅栏)占绝大部分,生命周期只是其中几十行。所以只改写生命周期,业务逻辑作为载荷**原样取自发布包**,
不复制、不改动:

- 原插件的 `apply` 本身就是生命周期代码。`engine.cjs` 把它放在一个只记录的假 ctx 上运行:登记一律只记下来,
  返回空的 disposer;记下的是业务闭包与它们共享的状态。真正的登记全由 EDSL 程序经端口完成。程序最初是手写的
  程序对象,现在写在 `edsl/racket/dsh.rkt`(OCaml 版 `edsl/ocaml/dsh_plugins.ml`),装的是前端生成的 JS(10.8)。
- 记下的状态是资源(5.2 的句柄):获取时运行原插件的 `apply`,释放时运行它 `ctx.effect` 里的清理(其中有它
  自己的计时器)。路由处理器、监听器、`tapIndex` 都是 `I.lazy(载荷, [句柄, …])`,调用期才从资源取出。
- 记下的路由、事件必须与程序声明的清单逐项相同,否则获取失败,以免原插件换了版本而程序还按旧清单登记。

程序的结构与原插件相同:

```
外层 edsl-whale        inject events
  resource dns ipv4first          原插件在模块顶层设置、从不恢复(checker B 类)
  root ← resource root            import 原插件,运行 apply(假 root),记下 index-inject 行
  put events webserver/index-inject   原插件特意不等服务:桌面端只在宿主启动时收集一次注入表
  spawn 内层
内层 edsl-whale-core   inject webServer credentials connection events,optional deepseekAccount sessionTitle
  read 四个服务;h ← resource core [服务, 路由清单, 事件清单]
  put events ×4;put webServer ×26;put webServer tapIndex
```

内层自己再跑一遍原插件的 root 部分取回调,不从外层拿:spawn 不能带参数,而 root 部分只做登记,跑两遍无害。
手写版本让内层闭包捕获外层的句柄,那在语言里写不出来;改成前端生成时(10.8)按这个结构重写了。

与原插件的差别都在生命周期上:路由撞名时已登记的部分撤销(A 类);dns 解析序随外层卸载恢复(B 类);
`deepseekAccount`、`sessionTitle` 原插件在调用期 `ctx.get`,这里是可选依赖,出现或消失时内层重载。

为此补了两样东西:资源句柄(5.2),以及 `events` 环境端口和四个只读端口(10.6)。

**在真实宿主上的结果**(场景 `checker/real/scenarios/edsl-whale.json`,npm 发布版 dsh 0.2.2-rc.5;
原插件的对照是 `whale.json`、`p2-whale.json`、`whale-index-inject.json` 与 `process-state.json`,
结果见 `checker/FINDINGS.md`):

| 步骤 | 改写 | 原插件 |
|---|---|---|
| 装上 | 外层与内层 ACTIVE;`/dsh-whale*` 26 条路由;index-inject 1 行;dns `ipv4first` | 同 |
| 停用 | 路由 0 条,GET 404;index-inject 0 行;dns 恢复 `verbatim` | dns 仍是 `ipv4first` |
| 驱动占住第 2 条路由 `rua.gif`,再启用 | 内层 FAILED(`duplicate exact route "/dsh-whale/rua.gif"`);表上只剩驱动的占位,`image.png` GET 404;外层照常,index-inject 1 行 | `image.png` 留在表上,由失败的实例应答 |
| 接着重启 webServer(P2) | 内层重新 ACTIVE,26 条路由 | 内层仍 FAILED,错误仍是那次撞名,路由 0 条;只有重启插件才恢复 |
| 撤掉占位,停用再启用 | ACTIVE,26 条路由(新的处理器) | 仍 FAILED,这次撞在自己留下的 `image.png` 上,要重启宿主 |
| 停用 webServer | 内层 PENDING;外层照常,index-inject 1 行 | 同 |
| 重新启用 webServer | 内层重新 ACTIVE,26 条路由重新登记 | 未单独测 |
| 最后停用 | 路由 0 条;`session/event` 上没有它的监听器;index-inject 0 行;dns `verbatim` | dns 仍是 `ipv4first` |

GET 已登记的路由得到 401:原插件的信任栅栏把请求交给宿主的 `connection.requestRejection`,驱动的请求不带
浏览器凭据。这说明应答的是原插件的处理器(对照演示插件(10.6)的 200)。

P2 那一行是 `errors/ViewFail.v` 的 VClear(失败只对它所在的视图有效)。这次运行时适配层还没有跟上 ViewFail,
恢复来自结构:内层有可选依赖,是一个外壳(10.5),外壳 inject 了 webServer,webServer 换了实例,Cordis 重载
外壳,失败的内层随之卸载,新的内层按新的视图加载。之后适配层对所有插件都按 ViewFail 处理(10.5),没有
可选依赖的插件也同样恢复(10.6 末尾的 P2 重跑)。

本地另有 `edsl/test/whale.mjs`(真实 Cordis,宿主服务是桩,7 项),检查同样的几步,外加一项:宿主缓存的旧
处理器在重载后调用即抛错。

**这次改写说明了什么。**

- 生命周期确实只占几十行,且能完全从业务逻辑里剥出来:程序 50 行(26 条路由逐条写出),原插件的生命周期
  bug 全在这一层。
- 原插件的业务闭包共享一大块可变状态。这在 5.1 的纪律下写不出来(载荷不能有共享的可变状态),
  资源句柄给了它一个合法的位置:状态是资源,释放随卸载。
- 原插件的两处注释正是在和 Cordis 的生命周期较劲:对象级 inject 会推迟 index-inject 行(改成局部
  `root.inject`);全部 disposer 收进一个数组、最后一个 `ctx.effect` 统一撤销(撞名时第 1 条路由就漏了)。
  EDSL 里前者是外层加 spawn,后者不用写。
- 没有覆盖的:用假 ctx 记录要求原插件的 apply 只做登记、不依赖登记的返回值;whale 满足,一般插件不一定。
  记下的业务闭包在调用期做什么(读写 `$DSH_HOME` 下的文件、请求余额接口)不归演算管(5.2)。

### 10.8 前端认端口(2026-11-29)

10.6、10.7 的插件起初是手写的程序对象,前端不知道端口:Racket 与 OCaml 的键只有一种,`read webServer`、
`provide tools`、缺 `handler` 的路由都要到运行时才出错,环境端口 `events` 也没有合适的位置。现在两个前端都
认端口,演示插件与 whale 由前端生成(`racket/dsh.rkt`、`ocaml/dsh_plugins.ml`),两边的 AST、JS、分析报告
逐字相同,`edsl/dsh/*/index.mjs` 只是把生成的插件交给 `toCordis`。

**端口表只有一份**:`edsl/hosts/dsh.json`,列出每个端口的服务名(环境端口为 null)、能否 read、put 值的
形状(必需字段与可选字段,可有几种)。Racket 在展开期读它;`runtime/dsh.js` 读它并核对每个可 put 的端口都有
登记 API;OCaml 的 `ocaml/dsh.ml` 按它手写(不一致时运行时的形状检查在 put 时抛错)。

**端口跟宿主走,不跟名字走。** 示例里的 `tools` 是普通 EDSL 键(tools-host 提供),dsh 也有一个叫 `tools`
的端口。所以插件要声明宿主:Racket 写 `#:host dsh`,OCaml 由插件用到的端口决定(端口值带宿主名);生成的
插件对象带 `host: "dsh"`,适配层只对声明了这个宿主的插件把这些键当端口(`definePort(host, key, port)`)。
没有宿主的插件,同名键照旧。

| 检查 | Racket(展开期,`lang.rkt`) | OCaml(类型,`sym.ml`、`dsh.ml`) | 运行时(`cordis.js`) |
|---|---|---|---|
| 端口只能 inject 或 optional | `#:provide` 里写端口即报错 | 端口是 `('k, 'cap) Port.t`,不是 `Key.t`,进不了 `~provide`;用 `?ports`、`?optional_ports` 声明 | provide 端口键即 `EConflict` |
| 不能 provide | `provide` 端口即报错 | `provide` 只收 `Key.t` | 同上 |
| 只有只读端口能 read | 端口表没有 `read` 时报错 | `read_port` 只收 `read_cap` 的端口 | 端口没有 `read` 即抛错 |
| put 值符合形状 | 值必须是 `record` 字面量,字段集合要符合某一种形状 | `put_port` 只收 `'sh arg`,只能由 `Dsh.Make` 的构造子(`route`、`tool`、`listener`…)造出,字段即带标签参数;把路由交给 `tools` 是类型错误 | `checkShape`:手写对象也逃不过 |
| 用到未声明的端口 | 同普通键 | 端口的 `'k` 与普通键共用 `'a`/`'o` | 同普通键 |

反例:`racket/bad/port-{read,provide,shape,literal}.rkt`、`ocaml/bad/port_{read,provide,shape}.ml`,
`check.sh` 确认它们都被拒绝,报错指向源码位置。

为了写出 whale,语言还加了两样:`(x <- resource path e …)` 绑定资源句柄(5.2),OCaml 的 `resource` 相应地
收一个续延;以及 `list` 表达式(资源参数里的路由清单)。`resource` 原来的语句形式照用,只是生成的 JS 多绑
一个变量。

验证:`check.sh` 全过(两版输出逐字相同、反例全被拒、rt.js 与真实 Cordis 上的测试、whale 测试换成生成的
插件后 7 项照过);真实宿主上用生成的插件重跑 `edsl-demo`、`p2-edsl-demo`、`edsl-whale` 三个场景,结果与
手写版相同(10.6、10.7 的表)。

### 10.9 交集生命期(2026-11-29)

插件 P 给 agent A 挂的效应(如 `tools.restrict`)要在 P 与 A 任一方结束时撤销,生命期是两者的交集。
演算的编码(EXTENSIONS.md 第 3 节,`Ext/Intersect.v`,安全、包含、活性、恢复已证):效应是 P 的反应子 fiber,
处理器按事件载荷实例化(`I-React n i e`),子 fiber 依赖 A 的条目键;P 卸载时等子 fiber 退出,A 离开时子 fiber
的目标变为 ⊥,而守卫 `held` 保证在效应撤销之前 A 一项也不撤销。

**语言。** `on` 可以带作用域:

```racket
(define-plugin edsl-dsh-gate
  #:host dsh
  (on "agent/created" (ev) #:scope agent (field ev agent)
    (put restrict (record [deny (list "edsl_demo_echo")]))))
```

`#:scope s e`:反应子 fiber 依赖作用域 `s` 的实例 `e`(`e` 可以用载荷 `ev`)。作用域及其端口在宿主的端口表里
声明(`hosts/dsh.json` 的 `scopes`;dsh 的 `agent` 作用域有一个端口 `restrict`,形状 `{deny, allow?}` 或
`{allow}`)。作用域端口只能在这样的反应里 put。OCaml 版是 `on_scoped ev agent (fun ev -> field ev "agent")
(fun _ here -> put_scoped here restrict (D.deny …) done_)`:处理器收到见证 `'s here`,`put_scoped` 要它,所以
作用域端口在反应之外用不了;`Scope.port` 也不是 `Port.t`,`put_port` 不收。插件只用作用域、不用端口时,OCaml
用 `~host` 写明宿主。两版输出逐字相同。反例 `racket/bad/scope-{outside,unknown,shape}.rkt`、
`ocaml/bad/scope_outside.ml` 都被拒绝。

生成的 JS 是 `I.on(ev, handler, { name, of, ports })`,`of` 由载荷算出作用域实例。

**rt.js。** 照演算的编码实现:子 fiber 另外 inject 键 `agent#<id>`(agent 提供它),`restrict` 的 put 是这个
绑定上的一条贡献。`test/scope.js`(5 项)检查两个方向的撤销,以及守卫:agent 卸载时,在限制撤销之前它连
比 provide 更晚的资源都不释放(50 个随机调度);把 `held` 去掉,这一项即失败。

**Cordis 适配层。** 作用域由宿主声明(`defineScope`,dsh 的在 `runtime/dsh.js`):如何从实例取上下文
(`agent.ctx`)、实例是否还在、怎样观察它结束(`agent/disposed`,载荷的 agent 是同一个对象)。反应子 fiber 是
P 的子 fiber,P 卸载时随撤销栈撤销;同时监视实例结束,结束即 dispose 子 fiber。子 fiber 里 put 到 `restrict`,
落到 `agent.ctx` 的 `tools.restrict(filter)`,返回的 disposer 进撤销栈。宿主插件的事件载荷是宿主的对象,
不冻结。`test/scope.mjs`(真实 Cordis,agent 是一个 fiber,7 项,含前端生成的 gate):两个方向的撤销、两个
agent 互不影响、宿主拒绝(空过滤器)时反应子 fiber 失败而插件与 agent 照常、形状不符在运行时拒绝;不监视
`agent/disposed` 时,agent 先结束那一项即失败。

与演算差的一点:演算保证效应撤销之前 agent 一项也不撤销;Cordis 上 agent 不是 EDSL 的 fiber,它的卸载
不等我们的子 fiber。好在 dsh 的限制登记在 agent 自己的作用域上,agent 结束时宿主连同作用域一起拆掉,
不会残留;剩下的只是次序,不是泄漏。演算里 agent 结束后子 fiber 停在 Inactive,直到 P 卸载才移除;适配层
直接 dispose 它(EXTENSIONS.md 3.2 的"一次性"语义),dsh 的 agent id 不复用,两者没有区别。

**在真实宿主上的结果**(`edsl/dsh/gate/`,场景 `checker/real/scenarios/edsl-gate.json`,先装演示插件;
驱动新增 `agentCreate`、`agentDispose`、`agentTool`:在一个属主 fiber 里 `agentLoop.create(id)` 建 agent,
dispose 属主即结束 agent,`tools.get(name, agent)` 看 agent 作用域里的工具):

| 步骤 | 结果 |
|---|---|
| 建 a1、a2 | 演示插件的工具在 a1、a2 中都看不见,全局仍在;每个 agent 一个反应子 fiber |
| a1 结束 | 它的反应子 fiber 移除;a2 仍受限 |
| 停用插件 | a2 中重新看得见;`agent/created` 上没有它的监听器 |
| 再启用 | a2(早于插件)不受限:反应只对之后的事件;新建的 a3 受限 |
| agent 都结束 | 没有残留的反应子 fiber |

对照 dsh-windows-mcp:它的限制只在 `agent/disposed` 时释放,插件卸载时不释放(PLUGIN-AUDIT,`lib/index.js`
515–566);"停用插件"那一行就是它漏掉的方向。windows-mcp 还会在启用时对已有的 agent 补上限制(经
`agents.list()`);EDSL 的反应只回应事件,这一点要另加一个"对已有实例"的入口,还没有做。

**对拍(同日)。** rt.js 的带作用域的反应已与 `Ext/Intersect.v` 逐步对拍(difftest/README.md "rt.js 对拍"末段):
`ExtractRt.v` 抽取带处理器族的组件表与 `I-React`(放在 `ViewFail` 的 `vstep` 下),驱动的脚本多了 `emit e`。
长度 4 的 182 856 次运行全部一致;反应子 fiber 不依赖作用域键、或去掉守卫 `held`,都会被查出。

还没有做的:~~rt.js 对拍接 `Intersect.v`~~(已做,见上);作用域只有 dsh 的 `agent` 一个,端口只有 `restrict`(`agent.ctx.plugin`
之类挂子插件的还没有);"对已有实例补做"的入口。

### 10.10 改写 dsh-windows-mcp(2026-11-29)

`edsl/dsh/wmcp/` 是 dsh-windows-mcp 0.2.11 的改写,程序在 `racket/dsh.rkt`(OCaml 版 `ocaml/dsh_plugins.ml`)。
做法与 whale 相同:业务逻辑原样取自发布包(`engine.cjs`),原插件的 `apply` 在只记录的假 ctx 上运行,真正的
登记由程序经端口完成。原插件做五件事:诊断工具、6 条路由、调度守卫(`tools.guard`)、展开工具,以及按 agent
限制工具的"门"(`agent/created`、`agent/disposed`、`agent/pre-step`、`tools/change` 四个监听器)。

与 whale 不同的一点:原插件的业务状态大多在模块顶层(各会话的授权、设置、`reapplyToolGate`),`apply` 只能跑
一次。所以外层获取它(`root` 资源,记下 root 上的监听器与四个 `inject` 回调,回调先不调用),经键 `wmcp`
把句柄提供给两个子 fiber;子 fiber 各自调用对应的那组回调(`part` 资源,deps 为 `tools` 或 `webServer`)。
为此 `seal` 改为让资源句柄原样通过(否则提供出去的句柄被复制成空对象)。spawn 不带参数,经提供的键把数据
交给子 fiber 正是演算的写法。

```
外层 edsl-wmcp          inject events,optional sessions agents,provide wmcp
  e ← resource root     运行原插件的 apply(假 root)
  provide wmcp {engine: e}
  put events agent/pre-step, tools/change(pre-step 是 waterfall,监听器交回 next() 的结果)
  on agent/created #:scope agent → resource agent [e, agent]   每个 agent 一个门
  spawn 两个子 fiber
edsl-wmcp-tools         inject wmcp tools          三个 ['tools'] 回调;put 诊断工具、展开工具、守卫
edsl-wmcp-web           inject wmcp webServer,optional tools connection   ['webServer'] 回调;put 6 条路由
```

两个子 fiber 分开,与原插件一样:webServer 重启只重载路由那一支,门不受影响。

**门为什么是资源而不是 `restrict` 端口的 put。** deny 集合随授权、展开与工具表变(原插件在 `tools/change`、
`agent/pre-step` 时重算),put 是一次静态的数据,写不出"随外部状态变化的贡献"。所以每个 agent 的门是带作用域
的反应里获取的资源:获取时调用原插件的 `agent/created` 监听器(算 deny,在 agent 的作用域上 restrict),
释放时调用 `agent/disposed` 监听器(撤掉)。交集生命期仍由语言保证(agent 结束或插件卸载都释放),限制的内容
归载荷。原插件的 `agent/created`、`agent/disposed` 监听器不再直接登记。插件启用之前就在的 agent 由 pre-step
监听器补上限制;外层的 `root` 资源释放时对见过的每个 agent 撤掉限制,兜住这一类。这是语言的一个缺口:
状态相关的贡献只能写成资源。

**工具的元数据照原插件重述。** put 的值在加载时必须是数据,而工具的描述、参数与输出 schema 是原插件源码里
的静态数据,所以程序重述它们(从原插件实际登记的定义导出,再生成两版前端的代码);`test/wmcp.mjs` 核对两者
一致。处理器(`execute`、`render`、守卫、路由)仍是 `I.lazy(载荷, [句柄, …])`。

端口表补了几项:`tools`、`webServer` 可以 read(载荷查询工具表与 protocol;登记一律经 put),`tools` 多一种
形状 `{guard}`,`sessions`、`agents` 是只读端口。OCaml 里同一端口的只读一面另起一个值(`tools_view`)。

**本地**(`test/wmcp.mjs`,真实 Cordis,宿主服务与 agent 是桩,7 项):装上、元数据一致、agent 出现即受限且
业务闭包照常(守卫拒绝、展开工具应答)、webServer 重启时路由重新登记而门不受影响、agent 结束即撤、插件卸载时
路由工具守卫与 agent 上的限制都撤、再装路由重新登记。

**在真实宿主上的对照**(同一个场景:`checker/real/scenarios/edsl-wmcp.json` 与 `wmcp-lifecycle.json`,
只差条目 id;原插件是 npm 的 `dsh-windows-mcp@0.2.11`):

| 步骤 | 改写 | 原插件 |
|---|---|---|
| 装上 | 6 条路由;两个工具;a1 中看不见展开工具(默认不授权) | 同 |
| 停用 | 路由 0 条;工具 0 个 | **路由 6 条残留**(旧实例的处理器);工具 0 个 |
| 停用后驱动登记一个同名的 `windows_desktop` | a1 中**看得见** | a1 中**看不见**:限制留在 agent 上 |
| 再启用 | 6 条路由(新的处理器) | 仍是旧实例的 6 个处理器,新实例一条也没登记上 |
| 重启 webServer | 6 条重新登记;a2 仍受限 | 这时才登记上新的 6 条 |
| 最后停用 | 路由 0 条 | **路由 6 条残留** |

第三行是 PLUGIN-AUDIT 记的"插件卸载时 restrict 泄漏",此前只在审计里,这是第一次在真实宿主上看到。

**这次改写说明了什么。**

- 交集生命期在真实插件上可用,但限制的内容是状态相关的,语言只能把它包成资源。要把它也放进语言,需要
  "随外部状态变化的贡献"(如以工具表为依赖,变化即重载反应子 fiber),还没有设计。
- 业务状态在模块顶层的插件,`apply` 只能跑一次;spawn 不带参数,经提供的键交句柄可行,但这个键是全局的,
  等键卫生(第 12 节)。
- 不在 EDSL 里的:安装器改写补丁文件(配置编排,不是生命周期)、后台的版本检查(载荷在调用期之外发起的异步
  工作,5.2 的"闭包作用域"之外)、对已有 agent 的补做(由 pre-step 兜住)。

## 11. 待定问题

1. **宿主语言**:第 4.2 节的两步走是否成立,取决于抽取路线。
2. **谓词贡献中的否定**:分层,还是只允许正条件?
3. ~~**异步初始化**:外部读取操作,还是一律移到反应中?~~ 已定为确定的外部读取(`errors/Async.v`,6.2 第 4 条)。
4. ~~**可选依赖的重载语义**:可选提供者出现时是否一定重载依赖者?不重载则合流取决于时机。~~
   已定为出现与消失都重载(EXTENSIONS.md 1.2);"出现时不重载"的写法不建模,运行期才读的服务放进反应。
5. **载荷隔离的强度**:只靠 lint,还是在运行时用 `vm`/Realm 之类加一层隔离?
6. **键卫生进语言的方式**(新增):`#:provide` 拆成私有与导出两个列表,还是每个 `provide` 带可见性?
   私有键按实例区分(K3),OCaml 版的多态变体键集怎样表达"实例"?

## 12. 演算之后的进展对语言的要求(2026-11-29)

原型之后,errors/、keys/ 与贡献键(CONTRIB.md)都已形式化,原型和垫片在以下几处与它们不一致。
按"演算自足、语言跟随演算"的方向,要改的是语言和垫片。

| 演算 | 现在的原型 | 要做的 |
|---|---|---|
| **失败按视图记录**(errors/DESIGN.md 第 1 节,`ViewFail.v`):target 不再是失败时的视图,失败自动清除,fiber 重新加载 | **已完成**:`rt.js` 在 `L-Unloaded` 时记下视图,Inactive 时按 `VClear` 清除失败;对拍的演算实例换成 `ViewFail.v`。Cordis 适配层也已跟上(10.5),difftest 的 edsl 写法按 `ViewFail.v` 重放 | — |
| **资源释放失败**(`Resource.v`):S 照常撤销,记入 `leaked`,只作诊断 | **已完成**:`rt.js` 维护 `released`/`leaked`,`edsl/test/run.js` 检查释放失败时其余资源照常释放、每个获取都已释放或记为泄漏 | — |
| **外部读取 `EExt`**(`Async.v`、`AsyncKind.v`) | 没有 | 签名加 `ext/r`;分析器对任意世界检查有界与完整提供(`ebounded_unfold`、`eadp_unfold`);失败报告区分外部拒绝、程序失败、操作失败 |
| **键卫生**(keys/,K1–K3):提供的键默认只给子树,显式导出;私有键按实例区分;导出名有多个提供者时冲突是确定的值 | 键是全局名字;安装时同时提供即抛错,`provide` 冲突即 `EConflict` 失败 | 签名区分私有与导出、`Local` 与 `Global` 依赖;链接期检查改为按作用域;垫片实现名字解析与 `X-Divert`/`X-Leave` 的改绑 |
| **贡献键**(CONTRIB.md,E6a–E6d):贡献带宿主填写的标记;私有名按 `(tag, name)` 区分,公开名冲突是确定的值;中间件链按规范次序 | `put` 往无标记的多重集里加;次序与冲突由 view 自己处理 | `put` 由垫片打标记;区分私有名与公开名;链式贡献按 `chain_perm` 的规范次序。谓词贡献(6.2 第 3 条)放进推导函数 |
| **带参数的反应**(`Ext/Intersect.v`) | **已完成**(10.9):`on` 带作用域时按事件载荷实例化,子 fiber 依赖作用域实例的条目键;rt.js 已与 `Intersect.v` 对拍(长度 4 全部一致) | Cordis 一侧的 difftest 还没有带载荷的事件 |

垫片的改动应当先于签名的改动做,这样上表每一行的改动都有对照物可测。`rt.js` 与抽取的 `step` 的对拍已经有了
(第 8 节),它找到并修掉了一处守卫的 bug:`_undo` 原先只在撤到 provide 那一项时才等依赖者,演算的 `held`
要求整个卸载都等。上表各行要进对拍,需要相应的演算实例:失败按视图记录要从 `errors/ViewFail.v` 抽取,
键卫生要从 `keys/Scoped.v` 抽取,贡献键要以 `Services/Contrib.v` 为服务。restart 已补上,含 restart 的用例
已进对拍;失败按视图记录已按 `ViewFail.v` 对拍(difftest/README.md "rt.js 对拍")。
