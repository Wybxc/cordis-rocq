// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/whale.mjs
// dsh-whale-widget 的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/whale 装) 在真实的 Cordis 上, 宿主服务是桩:
// webServer 按 dsh 的语义 (重名抛错, 登记返回裸 disposer), credentials, connection 只给出形状.
// 原插件从 $PLUGINS_ROOT/dsh-whale-widget/0.4.2/package 读 (或 $WHALE_ORIG).
// 检查 checker 对原插件报的两类问题在改写里都没有: A 类 (路由中途撞名后泄漏), B 类 (dns 解析序不恢复).

import assert from 'node:assert'
import dns from 'node:dns'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { Context } from '@deepseek-ai/cordis'

// 原插件的数据文件写到临时的 DSH_HOME (模块顶层就读这个变量, 所以要在 import 之前设)
process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-whale-'))
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const dnsBefore = dns.getDefaultResultOrder()
const W = await import('../dsh/whale/index.mjs') // 前端生成的 out/racket/dsh.js 经 toCordis
// 期望: 原插件登记的 26 条路由 (按登记次序) 与 5 个监听器 (root 上 1 个, 回调里 4 个)
const PATHS = [
  'image.png', 'rua.gif', 'balance.json', 'last-turn.json', 'size.json', 'wait.json', 'about.json',
  'update-check.json', 'usage-records.json', 'balance-adjustments.json', 'usage-settings.json',
  'api-models.json', 'roles.json', 'role-pin.json', 'role-delete.json', 'role-image.png', 'audio.json',
  'audio-fragment', 'audio-fragment.wav', 'sound/press.mp3', 'sound/release.mp3', 'bubble.json',
  'bubble-imgs.json', 'bubble-img-upload.json', 'bubble-img.png', 'widget.js',
].map((p) => '/dsh-whale/' + p)

const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']

// webServer 桩: 与 dsh 的 WebServer 相同, exact 路由重名抛错, register 返回裸 disposer
function webServer() {
  const exact = new Map(), taps = new Set()
  return {
    exact, taps,
    register(route) {
      if (exact.has(route.path)) throw new Error(`duplicate exact route "${route.path}"`)
      exact.set(route.path, route)
      return () => { if (exact.get(route.path) === route) exact.delete(route.path) }
    },
    registerUpgrade() { throw new Error('not used') },
    tapIndex(fn) { taps.add(fn); return () => taps.delete(fn) },
  }
}
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })

function host() {
  const root = new Context()
  const fibers = new Set()
  root.on('internal/plugin', (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 500; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia)) return
    }
    throw new Error('Cordis did not settle')
  }
  const ws = webServer()
  const svc = {
    webServer: root.plugin(provider('webServer', ws)),
    credentials: root.plugin(provider('credentials', { resolve: async () => null, set: async () => {} })),
    connection: root.plugin(provider('connection', { requestRejection: () => null })),
  }
  const listeners = (ev) => (root.events._hooks?.[ev] ?? []).length
  const whaleRoutes = () => [...ws.exact.keys()].filter((p) => p.startsWith('/dsh-whale/'))
  return { root, fibers, settle, ws, svc, listeners, whaleRoutes }
}

// 模拟一次请求: 回环 Host, 记下状态码与响应体
async function get(ws, p) {
  const route = ws.exact.get(p)
  if (!route) return { status: 404 }
  const res = { statusCode: 200, headers: {}, body: '',
    writeHead(code, h) { this.statusCode = code; Object.assign(this.headers, h ?? {}) },
    setHeader(k, v) { this.headers[k] = v },
    end(b) { this.body = b === undefined ? '' : String(b) } }
  await route.handler({ method: 'GET', url: p, headers: { host: '127.0.0.1:3000' } }, res)
  return { status: res.statusCode, body: res.body }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
const EVENTS = ['webserver/index-inject', 'subagent/start', 'subagent/end', 'session/event', 'session/disposed']

{
  const h = host()
  const whale = h.root.plugin(W)
  await h.settle()
  await check('装上: 26 条路由, 1 个 tapIndex, 5 个监听器, dns 解析序 ipv4first', () => {
    assert.strictEqual(STATES[whale.state], 'ACTIVE')
    assert.deepStrictEqual(h.whaleRoutes(), PATHS)
    assert.strictEqual(h.ws.taps.size, 1)
    assert.deepStrictEqual(EVENTS.map(h.listeners), [1, 1, 1, 1, 1])
    assert.strictEqual(dns.getDefaultResultOrder(), 'ipv4first')
  })
  await check('业务闭包照常工作: widget.js 由原插件的处理器应答, tapIndex 与 index-inject 行同原插件', async () => {
    const r = await get(h.ws, '/dsh-whale/widget.js')
    assert.strictEqual(r.status, 200)
    assert.ok(r.body.length > 1000)
    const html = [...h.ws.taps][0]('<html><body></body></html>')
    assert.match(html, /<script defer src="\/dsh-whale\/widget.js"><\/script><\/body>/)
    const table = []
    h.root.emit('webserver/index-inject', table, { principal: { kind: 'owner' } })
    assert.strictEqual(table.length, 1)
    assert.match(table[0].text, /dsh-whale\/widget.js/)
  })
  const cached = h.ws.exact.get('/dsh-whale/widget.js').handler
  await check('webServer 重启: 内层的路由与监听器全部撤销, 外层的 index-inject 行仍在; 回来后重新登记', async () => {
    h.svc.webServer.dispose()
    await h.settle()
    assert.deepStrictEqual(h.whaleRoutes(), [])
    assert.strictEqual(h.ws.taps.size, 0)
    assert.deepStrictEqual(EVENTS.map(h.listeners), [1, 0, 0, 0, 0])
    const table = []
    h.root.emit('webserver/index-inject', table, {})
    assert.strictEqual(table.length, 1)
    h.svc.webServer = h.root.plugin(provider('webServer', h.ws))
    await h.settle()
    assert.deepStrictEqual(h.whaleRoutes(), PATHS)
    assert.deepStrictEqual(EVENTS.map(h.listeners), [1, 1, 1, 1, 1])
    assert.strictEqual((await get(h.ws, '/dsh-whale/widget.js')).status, 200)
  })
  await check('宿主缓存的旧处理器在重载后调用即抛错', async () => {
    await assert.rejects(async () => cached({ method: 'GET', headers: { host: '127.0.0.1' } }, {}), /revoked/)
  })
  await check('停用: 路由, tapIndex, 监听器都没有残留, dns 解析序恢复', async () => {
    whale.dispose()
    await h.settle()
    assert.deepStrictEqual(h.whaleRoutes(), [])
    assert.strictEqual(h.ws.taps.size, 0)
    assert.deepStrictEqual(EVENTS.map(h.listeners), [0, 0, 0, 0, 0])
    assert.strictEqual(dns.getDefaultResultOrder(), dnsBefore)
  })
}

{
  // A 类: 先占住第 2 条路由, 再装. 原插件此时留下第 1 条路由, 由失败的实例应答, 之后装不回去.
  const h = host()
  const squat = h.ws.register({ kind: 'exact', path: '/dsh-whale/rua.gif', handler: () => {} })
  const whale = h.root.plugin(W)
  await h.settle()
  await check('撞名: 内层失败, 已登记的第 1 条路由撤销, 监听器撤销; 外层与 index-inject 行照常', () => {
    assert.deepStrictEqual(h.whaleRoutes(), ['/dsh-whale/rua.gif']) // 只剩占位
    assert.strictEqual(h.ws.taps.size, 0)
    assert.deepStrictEqual(EVENTS.map(h.listeners), [1, 0, 0, 0, 0])
    assert.strictEqual(STATES[whale.state], 'ACTIVE')
  })
  await check('撤掉占位, 停用再启用: 正常装上', async () => {
    squat()
    whale.dispose()
    await h.settle()
    assert.strictEqual(dns.getDefaultResultOrder(), dnsBefore)
    const again = h.root.plugin(W)
    await h.settle()
    assert.deepStrictEqual(h.whaleRoutes(), PATHS)
    again.dispose()
    await h.settle()
    assert.deepStrictEqual(h.whaleRoutes(), [])
    assert.deepStrictEqual(EVENTS.map(h.listeners), [0, 0, 0, 0, 0])
    assert.strictEqual(dns.getDefaultResultOrder(), dnsBefore)
  })
}

fs.rmSync(process.env.DSH_HOME, { recursive: true, force: true })
out(`${checks} checks passed`)
process.exit(0)
