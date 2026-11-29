// dsh-windows-mcp 0.2.11 的 EDSL 改写 (docs/EDSL.md 10.10). 程序写在 ../../racket/dsh.rkt
// (OCaml 版 ../../ocaml/dsh_plugins.ml), 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件.
// 业务逻辑原样取自发布包 (engine.cjs). 与原插件的差别都在生命周期上: 6 条路由随卸载撤销 (原插件丢弃了
// disposer, checker A' 类), 每个 agent 的工具限制在插件卸载时也撤销 (原插件只在 agent 结束时撤).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_wmcp } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_wmcp)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
