// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/wmcp.mjs
// dsh-windows-mcp 的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/wmcp 装) 在真实的 Cordis 上, 宿主服务是桩:
// tools (登记, 守卫, 工具表), webServer (重名抛错, 裸 disposer), agent (一个 fiber, 它的 ctx 上的 tools 能 restrict).
// 原插件从 $PLUGINS_ROOT/dsh-windows-mcp/0.2.11/package 读 (或 $WMCP_ORIG).
// 检查原插件的两处生命周期问题在改写里都没有: 6 条路由卸载后残留 (checker A' 类), 插件卸载时 agent 上的
// 工具限制不撤 (PLUGIN-AUDIT). 另核对程序里重述的工具元数据与原插件登记的一致.

import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

// 原插件的设置文件在 DSH_HOME 下 (模块顶层就读): 关掉后台的版本检查, 测试不碰网络
process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-wmcp-'))
fs.writeFileSync(path.join(process.env.DSH_HOME, 'dsh-windows-mcp.settings.json'), JSON.stringify({ plugin: { autoCheckUpdates: false } }))
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_wmcp } = require('../out/racket/dsh.js')
const engine = require('../dsh/wmcp/engine.cjs')

const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const ROUTES = ['state', 'prepare', 'prepare/cancel', 'bridge', 'update', 'settings'].map((p) => `/dsh-windows-mcp/${p}`)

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
  // tools: 全局工具表, 守卫, 每个 agent 的限制
  const defs = new Map(), guards = new Set(), restrictions = []
  const tools = {
    register(def) {
      if (defs.has(def.name)) throw new Error(`duplicate tool ${def.name}`)
      defs.set(def.name, def)
      return () => { if (defs.get(def.name) === def) defs.delete(def.name) }
    },
    guard(fn) { guards.add(fn); return () => guards.delete(fn) },
    schemas() { return [...defs.values()].map((d) => ({ name: d.name })) },
    get(name, agent) {
      if (agent && restrictions.some((r) => r.agent === agent.id && r.filter.deny?.includes(name))) return undefined
      return defs.get(name)
    },
  }
  const exact = new Map()
  const webServer = {
    protocol: 'http:',
    register(route) {
      if (exact.has(route.path)) throw new Error(`duplicate exact route "${route.path}"`)
      exact.set(route.path, route)
      return () => { if (exact.get(route.path) === route) exact.delete(route.path) }
    },
  }
  const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
  const svc = {
    tools: root.plugin(provider('tools', tools)),
    webServer: root.plugin(provider('webServer', webServer)),
  }
  const spawnAgent = async (id) => {
    let agent
    const fiber = root.plugin({
      name: `agent-${id}`,
      apply: (ctx) => {
        const scopedTools = {
          ...tools,
          restrict(filter) {
            const entry = { agent: id, filter }
            restrictions.push(entry)
            return () => { const i = restrictions.indexOf(entry); if (i >= 0) restrictions.splice(i, 1) }
          },
        }
        agent = { id, ctx: { get: (n) => (n === 'tools' ? scopedTools : ctx.get(n)), fiber: ctx.fiber } }
        ctx.effect(() => () => root.emit('agent/disposed', { agent }))
      },
    })
    await settle()
    root.emit('agent/created', { agent })
    await settle()
    return { agent, fiber }
  }
  const routes = () => [...exact.keys()].filter((p) => p.startsWith('/dsh-windows-mcp/'))
  const denied = (id) => restrictions.filter((r) => r.agent === id).flatMap((r) => r.filter.deny ?? []).sort()
  return { root, fibers, settle, defs, guards, restrictions, exact, svc, provider, tools, webServer, spawnAgent, routes, denied }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const w = h.root.plugin(toCordis(edsl_wmcp))
await h.settle()

await check('装上: 6 条路由, 诊断工具与展开工具, 一个调度守卫', () => {
  assert.strictEqual(STATES[w.state], 'ACTIVE')
  assert.deepStrictEqual(h.routes(), ROUTES)
  assert.deepStrictEqual([...h.defs.keys()].sort(), ['windows_desktop', 'windows_mcp_doctor'])
  assert.strictEqual(h.guards.size, 1)
})

await check('程序里重述的工具元数据 (描述, 参数, 输出 schema) 与原插件登记的一致', () => {
  const r = engine.root.acquire({}, ['agent/created', 'agent/disposed', 'agent/pre-step', 'tools/change'])
  const p = engine.part.acquire(r, { tools: h.tools }, 'tools', ['windows_mcp_doctor', 'windows_desktop'], [])
  for (const [name, d] of p.tools) {
    const got = h.defs.get(name)
    assert.strictEqual(got.description, d.description, name)
    assert.deepStrictEqual(got.parameters, d.parameters, name)
    assert.deepStrictEqual(got.output.schema, d.output.schema, name)
  }
  engine.root.release(r)
})

const a1 = await h.spawnAgent('a1')
await check('agent 出现: 原插件的门在它的作用域上限制展开工具 (默认不授权); 业务闭包照常', async () => {
  assert.deepStrictEqual(h.denied('a1'), ['windows_desktop'])
  assert.strictEqual(h.tools.get('windows_desktop', a1.agent), undefined)
  const [guard] = h.guards
  assert.match(guard({ name: 'mcp__windows__Screenshot', agent: a1.agent }), /Computer Use is switched off/)
  const res = await h.defs.get('windows_desktop').execute({}, { agent: a1.agent })
  assert.deepStrictEqual(res.revealed, [])
})

await check('webServer 重启: 路由撤销后重新登记; 门不受影响, a1 仍受限', async () => {
  h.svc.webServer.dispose()
  await h.settle()
  assert.deepStrictEqual(h.routes(), [])
  assert.deepStrictEqual([...h.defs.keys()].sort(), ['windows_desktop', 'windows_mcp_doctor'])
  h.svc.webServer = h.root.plugin(h.provider('webServer', h.webServer))
  await h.settle()
  assert.deepStrictEqual(h.routes(), ROUTES)
  assert.deepStrictEqual(h.denied('a1'), ['windows_desktop'])
})

await check('a1 结束: 它的限制撤销', async () => {
  a1.fiber.dispose()
  await h.settle()
  assert.deepStrictEqual(h.restrictions, [])
})

const a2 = await h.spawnAgent('a2')
await check('插件卸载: 路由, 工具, 守卫都没有残留, a2 上的限制撤销, a2 照常', async () => {
  assert.deepStrictEqual(h.denied('a2'), ['windows_desktop'])
  w.dispose()
  await h.settle()
  assert.deepStrictEqual(h.routes(), [])
  assert.strictEqual(h.defs.size, 0)
  assert.strictEqual(h.guards.size, 0)
  assert.deepStrictEqual(h.restrictions, [])
  assert.strictEqual(STATES[a2.fiber.state], 'ACTIVE')
})

await check('再装: 6 条路由重新登记 (原插件此时一条也登记不上)', async () => {
  const w2 = h.root.plugin(toCordis(edsl_wmcp))
  await h.settle()
  assert.deepStrictEqual(h.routes(), ROUTES)
  w2.dispose()
  await h.settle()
  assert.deepStrictEqual(h.routes(), [])
})

fs.rmSync(process.env.DSH_HOME, { recursive: true, force: true })
out(`${checks} checks passed`)
process.exit(0)
