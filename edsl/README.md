# 插件 EDSL 原型

设计见 [../docs/EDSL.md](../docs/EDSL.md)。同一个 tagless final 签名的两个实现,对同一组示例插件
生成逐字相同的 AST、JS 与分析报告。

| 目录 | 内容 |
|---|---|
| `racket/` | `lang.rkt`(模块语言,展开期检查键与宿主端口)、`sym.rkt`(签名与三个解释)、`examples.rkt`、`dsh.rkt`(用 dsh 端口写的演示插件与 whale)、`bad/`(反例) |
| `ocaml/` | `sym.ml`(签名,键带多态变体幻影类型,端口带能力)、`interp.ml`(三个解释)、`examples.ml`(functor)、`dsh.ml`(dsh 端口与形状构造子)、`dsh_plugins.ml`(同 `dsh.rkt`)、`bad/` 与 `negative.ml`(反例) |
| `hosts/dsh.json` | dsh 端口表:服务名、能否 read、put 值的形状;前端与 `runtime/dsh.js` 共用(见 docs/EDSL.md 10.8) |
| `runtime/rt.js` | 演算语义的 JS 运行时:LIFO 撤销、按令牌撤回、生成器逐步执行、可选依赖、资源、失败按视图记录、restart |
| `runtime/cordis.js` | 适配层:把生成的插件变成真实 Cordis 的插件(见 docs/EDSL.md 10.5) |
| `runtime/dsh.js` | dsh 服务端口:`tools`、`webServer`、`events` 上的 put 落到宿主的登记 API,只读端口交出服务本身(见 docs/EDSL.md 10.6) |
| `dsh/whale/` | dsh-whale-widget 0.4.2 的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs`),生命周期写在 `racket/dsh.rkt`,装的是生成的 `out/racket/dsh.js`(见 docs/EDSL.md 10.7);在真实宿主上运行:`checker/real/run.sh edsl-whale scenarios/edsl-whale.json link:<本目录的绝对路径>` |
| `dsh/wmcp/` | dsh-windows-mcp 0.2.11 的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs`),生命周期写在 `racket/dsh.rkt`(见 docs/EDSL.md 10.10);在真实宿主上运行:`checker/real/run.sh edsl-wmcp scenarios/edsl-wmcp.json link:<本目录的绝对路径>` |
| `dsh/gate/` | 交集生命期的示例:每个 agent 都看不到演示插件的工具(程序在 `racket/dsh.rkt`,见 docs/EDSL.md 10.9);在真实宿主上运行:`checker/real/run.sh edsl-gate scenarios/edsl-gate.json link:<demo 的绝对路径> link:<本目录的绝对路径>` |
| `dsh/demo/` | 用 EDSL 写的演示 dsh 插件(程序在 `racket/dsh.rkt`,装的是生成的 JS);在真实宿主上运行:`checker/real/run.sh edsl-demo scenarios/edsl-demo.json link:<本目录的绝对路径>` |
| `payload/` | 测试用的载荷 |
| `test/run.js` | 在 rt.js 上跑生成的插件:合流、恢复、可选依赖、反应、撤走提供者、资源不泄漏 |
| `test/scope.js` | 带作用域的反应(交集生命期)在 rt.js 上:两个方向的撤销与守卫 |
| `test/scope.mjs` | 同上,经适配层在真实 Cordis 上(agent 是桩),含前端生成的 gate |
| `test/wmcp.mjs` | windows-mcp 改写在真实 Cordis 上(宿主服务与 agent 是桩):路由与限制随卸载撤销,元数据与原插件一致 |
| `test/whale.mjs` | whale 改写在真实 Cordis 上(宿主服务是桩):撞名回滚、webServer 重启、卸载无残留、dns 解析序恢复 |
| `test/cordis.mjs` | 经适配层在真实的 Cordis(dsh 自带的版本,由 `checker/` 的加载钩子提供)上跑同样的检查,外加 LIFO 撤销 |
| `out/` | 生成结果 |

在 WSL 中运行全部检查(需要 racket、opam 的 OCaml 与 dune、node;真实 Cordis 那一步需要 `checker/setup.sh` 准备的源码):

```sh
sh check.sh
```

dune 在 `/mnt/d` 上建不了 RPC socket,`check.sh` 把构建目录放到 `/tmp/edsl-ocaml-build`。
