# errors：错误处理进模型

设计见 [DESIGN.md](DESIGN.md)。

目标是一个自足的演算，规则按原则取舍（DESIGN.md 0.2 节），不照搬 Cordis；Cordis 的现状是证据，
不同之处整理成给 Cordis 的建议（DESIGN.md 第 6 节）。

本目录与现有形式化隔离：

- 代码放在 `errors/theories/`，逻辑名 `CordisErr`，可以 import 核心（`Cordis.*`），核心与
  `theories/Ext/` 不 import 它（`grep -rn CordisErr theories/` 应为空）；
- 有自己的 `_CoqProject` 与 `build.sh`，根目录的构建不变；
- 每个模块给出对核心的保守性定理。

要处理的错误：调度决定的失败、外部失败、暂时的接纳冲突
（[cordiverse/cordis#358](https://github.com/cordiverse/cordis/issues/358) 是 Cordis 中的例子）、逆的失败。

## 构建

先构建核心（根目录 `sh build.sh`），再：

```sh
sh errors/build.sh
```

## 进度

| 文件 | 内容 | 状态 |
|---|---|---|
| `theories/Superseded.v` | 4.0：过时的加载不记失败；核心的精化，安全性、进展、终止直接搬过来 | 完成 |
| `theories/Admit.v` | 4.1：Cordis 接纳做法的反例（`O-Insert` 不检查冲突）下 #358 的两次执行 | 完成 |
| `theories/Queue.v` | 5.1：与已退役 fiber 冲突时排队；对应核心执行，终止，quiet 时队列为空（spawn 的静态义务之下），#358 只有一种结局 | 完成 |
| `theories/ViewFail.v` | 失败按视图记录：对应核心执行，安全性，quiet 时失败都在当前视图下，计算的对比例子 | 完成 |
| `theories/OptionalViewFail.v` | 可选依赖下的失败视图：加载失败按当前完整视图归因，清除失败按下一次启动的完整视图判断；复用原生转移并保持状态良构性 | 完成 |
| `theories/OptionalViewFailExamples.v` | 可选提供者出现后，旧的失败可被清除，正在加载的过时失败转为无错误卸载并保留撤销记录 | 完成 |
| `theories/VTermination.v` | 新度量下的终止：失败按视图记录之后生命周期步仍不会无限进行 | 完成 |
| `theories/Classify.v` | 合流包含失败，第 1 层：失败集合相同时控制状态合流 | 完成 |
| `theories/IdealFail.v`、`theories/FailCrux.v`、`theories/FailConf.v` | 合流包含失败，第 2 层：失败都是理想失败，两次执行失败集合相同；主定理 `vconfluence_failures`（不含 spawn；新义务 `HNoRej`、`HProv`） | 完成 |
| `theories/StateConfF.v` | 合流包含失败，服务状态：终态中每个绑定的服务状态 ≃（`vstate_confluence`） | 完成 |
| `theories/SpawnConfF.v` | 合流包含失败，含 spawn：沿规范名在重命名意义下一致，失败的 fiber 也对应（`vspawn_confluence`；spawn 义务 B：提供键的子组件与其他组件不交、不在根上插入、唯一的 spawner、每条路径至多一次） | 完成 |
| `theories/DynamicF.v` | 合流包含失败，与编排交错：相同存活组件的两次执行 quiet 终态一致；静态组装（`vdynamic_agree`、`vdynamic_confluence`、`vstatic_assembly`） | 完成 |
| `theories/Async.v` | 确定的外部读取：按世界展开即核心组件表，核心定理原样适用；组件义务写在扩展程序上 | 完成 |
| `theories/AsyncKind.v` | 外部失败的归因：每个理想失败恰好是被拒的读取、程序失败、操作失败之一，只取决于依赖的初始状态 | 完成 |
| `theories/Resource.v` | 外部资源的释放失败：每一步都是核心的一步；没有静默的泄漏；全部卸载后每个获取都已释放或记为泄漏 | 完成 |
| `theories/AsyncResourceReservation.v` | 对异步获取预约、入账并处理迟到结果（[模型说明](../docs/RESOURCE-RESERVATIONS.md)） | 完成 |
| `theories/AsyncResourceTermination.v`、`theories/AsyncResourceProgress.v` | 在 Core rank 前提下，自主生命周期终止。静止时仅保留已稳定的纤程和持有实际预约的当前加载 | 完成 |
| `theories/CoreLiveTokenFrame.v`, `theories/ResourceExactness.v` | 全部卸载后，每个已入账的获取操作令牌在释放与泄漏日志中恰好出现一次（[证明与条件](../docs/RESOURCE-EXACTNESS.md)） | 完成 |

### 可选依赖下的失败视图

加载中的 fiber 使用 `Optional.xtarget`，同时检查可选依赖的存在情况是否改变，以及捕获的绑定 PID 是否仍然一致。
执行到显式的 `PFail` 时，视图仍有效就用原生 `LStep` 记为用户失败，视图过时就用原生 `LDivert` 进入卸载。

清除已记录的失败时，通过 `OptTermination.bt` 计算下一次 `LBegin` 会选中的完整视图。
相同的视图保留失败。目标不同或暂时不可装配时可以通过原生 `OReset` 清除。
紧随其后成功的 `LBegin` 会捕获一个异于历史失败的视图。

以上定理涵盖显式 `PFail` 的分类、清除守卫和原生转移的良构性。与作用域扩展的组合，
以及组合演算的终止性与合流性，需要独立证明。
