// 用 EDSL 写的演示插件 (手写的程序对象, 形状与 Racket/OCaml 前端生成的相同).
// 两条路由 (bare 登记) 和一个工具 (owned 登记), 用来在真实宿主上检查: 中途失败时已登记的路由撤销,
// 停用时全部撤销, webServer 重启时随之重新登记. 对照 checker 的 A 类见证 (先登记一批路由, 中途撞名就泄漏).
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { I, toCordis } = require('../../runtime/cordis.js')
require('../../runtime/dsh.js')

const demo = {
  name: 'edsl-dsh-demo',
  inject: ['webServer', 'tools'],
  optional: [],
  provide: [],
  *body() {
    yield I.put('webServer', { path: '/edsl-demo/a', handler: I.lazy('dsh/demo/payload.cjs', ['route', 'a']) })
    yield I.put('webServer', { path: '/edsl-demo/b', handler: I.lazy('dsh/demo/payload.cjs', ['route', 'b']) })
    yield I.put('tools', {
      name: 'edsl_demo_echo',
      description: 'EDSL demo tool',
      parameters: { type: 'object', properties: {} },
      output: { schema: { type: 'string' }, render: I.lazy('dsh/demo/payload.cjs', ['render']) },
      execute: I.lazy('dsh/demo/payload.cjs', ['execute', 'tool']),
    })
  },
}

const plugin = toCordis(demo)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
