// dsh-whale-widget 0.4.2 的 EDSL 改写 (手写的程序对象, 形状与 Racket/OCaml 前端生成的相同).
//
// 业务逻辑是载荷, 原样取自发布包 (engine.cjs); 这里只写生命周期, 结构与原插件相同:
//   外层 (不依赖服务)  dns 解析序 (资源), 原插件的 root 部分 (资源), index-inject 行 (事件端口),
//                      再 spawn 内层. 原插件特意让这一行不等服务 (桌面端只在宿主启动时收集一次注入表).
//   内层 (webServer, credentials, connection; 可选 deepseekAccount, sessionTitle)
//                      原插件 root.inject 回调的部分 (资源), 4 个监听器, 26 条路由, tapIndex.
// 与原插件的差别都在生命周期上:
//   - 路由中途撞名 (checker A 类): 原插件已登记的路由泄漏, 由失败的实例应答, 插件从此装不回去;
//     这里已登记的路由随失败撤销.
//   - dns 解析序 (checker B 类): 原插件卸载后不恢复; 这里随外层卸载恢复.
//   - deepseekAccount, sessionTitle: 原插件在调用期 ctx.get; 这里是可选依赖, 出现或消失时内层重载.
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { I, toCordis } = require('../../runtime/cordis.js')
require('../../runtime/dsh.js')
const engine = require('./engine.cjs')

const P = 'dsh/whale/payload.cjs'
export const ROOT_EVENTS = ['webserver/index-inject']
export const EVENTS = ['subagent/start', 'subagent/end', 'session/event', 'session/disposed']
export const PATHS = [
  'image.png', 'rua.gif', 'balance.json', 'last-turn.json', 'size.json', 'wait.json', 'about.json',
  'update-check.json', 'usage-records.json', 'balance-adjustments.json', 'usage-settings.json',
  'api-models.json', 'roles.json', 'role-pin.json', 'role-delete.json', 'role-image.png', 'audio.json',
  'audio-fragment', 'audio-fragment.wav', 'sound/press.mp3', 'sound/release.mp3', 'bubble.json',
  'bubble-imgs.json', 'bubble-img-upload.json', 'bubble-img.png', 'widget.js',
].map((p) => '/dsh-whale/' + p)

const core = (h0) => ({
  name: 'edsl-whale-core',
  inject: ['webServer', 'credentials', 'connection', 'events'],
  optional: ['deepseekAccount', 'sessionTitle'],
  provide: [],
  *body() {
    const services = {
      credentials: yield I.read('credentials'),
      connection: yield I.read('connection'),
      deepseekAccount: yield I.readOpt('deepseekAccount'),
      sessionTitle: yield I.readOpt('sessionTitle'),
    }
    const h = yield I.resource(engine.core, [h0, services, PATHS, EVENTS])
    for (const event of EVENTS) yield I.put('events', { event, handler: I.lazy(P, ['listener', h, event]) })
    for (const path of PATHS) yield I.put('webServer', { path, handler: I.lazy(P, ['route', h, path]) })
    yield I.put('webServer', { tapIndex: I.lazy(P, ['tap', h]) })
  },
})

export const whale = {
  name: 'edsl-whale',
  inject: ['events'],
  optional: [],
  provide: [],
  *body() {
    yield I.resource(engine.dns, ['ipv4first'])
    const h0 = yield I.resource(engine.root, [ROOT_EVENTS])
    for (const event of ROOT_EVENTS) yield I.put('events', { event, handler: I.lazy(P, ['listener', h0, event]) })
    yield I.spawn(core(h0))
  },
}

const plugin = toCordis(whale)
export const name = plugin.name
export const inject = plugin.inject
export const apply = plugin.apply
