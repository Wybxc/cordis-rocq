# 插件 EDSL 原型

设计见 [../docs/EDSL.md](../docs/EDSL.md)。同一个 tagless final 签名的两个实现,对同一组示例插件
生成逐字相同的 AST、JS 与分析报告。

| 目录 | 内容 |
|---|---|
| `racket/` | `lang.rkt`(模块语言,展开期检查键)、`sym.rkt`(签名与三个解释)、`examples.rkt`、`bad/`(反例) |
| `ocaml/` | `sym.ml`(签名,键带多态变体幻影类型)、`interp.ml`(三个解释)、`examples.ml`(functor)、`bad/` 与 `negative.ml`(反例) |
| `runtime/rt.js` | 演算语义的 JS 运行时:LIFO 撤销、按令牌撤回、生成器逐步执行、可选依赖、资源、失败按视图记录、restart |
| `runtime/cordis.js` | 适配层:把生成的插件变成真实 Cordis 的插件(见 docs/EDSL.md 10.5) |
| `runtime/dsh.js` | dsh 服务端口:`tools`、`webServer` 上的 put 落到宿主的登记 API(见 docs/EDSL.md 10.6) |
| `dsh/whale/` | dsh-whale-widget 0.4.2 的 EDSL 改写:业务逻辑原样取自发布包,生命周期用 EDSL 写(见 docs/EDSL.md 10.7);在真实宿主上运行:`checker/real/run.sh edsl-whale scenarios/edsl-whale.json link:<本目录的绝对路径>` |
| `dsh/demo/` | 用 EDSL 写的演示 dsh 插件;在真实宿主上运行:`checker/real/run.sh edsl-demo scenarios/edsl-demo.json link:<本目录的绝对路径>` |
| `payload/` | 测试用的载荷 |
| `test/run.js` | 在 rt.js 上跑生成的插件:合流、恢复、可选依赖、反应、撤走提供者、资源不泄漏 |
| `test/whale.mjs` | whale 改写在真实 Cordis 上(宿主服务是桩):撞名回滚、webServer 重启、卸载无残留、dns 解析序恢复 |
| `test/cordis.mjs` | 经适配层在真实的 Cordis(dsh 自带的版本,由 `checker/` 的加载钩子提供)上跑同样的检查,外加 LIFO 撤销 |
| `out/` | 生成结果 |

在 WSL 中运行全部检查(需要 racket、opam 的 OCaml 与 dune、node;真实 Cordis 那一步需要 `checker/setup.sh` 准备的源码):

```sh
sh check.sh
```

dune 在 `/mnt/d` 上建不了 RPC socket,`check.sh` 把构建目录放到 `/tmp/edsl-ocaml-build`。
