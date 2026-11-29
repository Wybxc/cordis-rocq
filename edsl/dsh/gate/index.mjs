// 交集生命期的示例 (docs/EDSL.md 10.9). 程序写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),
// 这里装的是 Racket 前端生成的 JS, 经适配层变成 Cordis 插件: 对每个 agent/created, 在那个 agent 的作用域上
// tools.restrict({ deny: ['edsl_demo_echo'] }), agent 结束或本插件卸载即撤销. 要先装 edsl/dsh/demo
// (restrict 拒绝没有登记的工具名).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { toCordis } = require('../../runtime/cordis.js')
const { edsl_dsh_gate } = require('../../out/racket/dsh.js')

const plugin = toCordis(edsl_dsh_gate)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
