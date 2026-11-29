// dsh-whale-widget 0.4.2 的 EDSL 改写. 程序写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),
// 这里装的是 Racket 前端生成的 JS (../../out/racket/dsh.js), 经适配层变成 Cordis 插件.
//
// 业务逻辑是载荷, 原样取自发布包 (engine.cjs); 程序只写生命周期, 结构与原插件相同:
//   外层 edsl-whale       dns 解析序 (资源), 原插件 root 上的 index-inject 行 (事件端口), 再 spawn 内层.
//                         原插件特意让这一行不等服务 (桌面端只在宿主启动时收集一次注入表).
//   内层 edsl-whale-core  (webServer, credentials, connection; 可选 deepseekAccount, sessionTitle)
//                         原插件 root.inject 回调的部分 (资源), 4 个监听器, 26 条路由, tapIndex.
// 与原插件的差别都在生命周期上 (docs/EDSL.md 10.7): 路由中途撞名时已登记的部分撤销 (checker A 类),
// dns 解析序随外层卸载恢复 (B 类), 失败按视图记录 (P2).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_whale } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_whale)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
