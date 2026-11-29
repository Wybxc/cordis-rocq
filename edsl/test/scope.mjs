// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/scope.mjs
// 带作用域的反应 (交集生命期) 经适配层在真实的 Cordis 上, dsh 的 agent 用桩:
// agent 是一个 Cordis fiber, 它的 ctx 即 agent.ctx; agent/created 与 agent/disposed 的载荷带 agent 对象
// (dsh docs/subsystems/core: register 发 agent/created, agent 的 fiber dispose 时发 agent/disposed);
// tools.restrict 记下生效的限制, 返回撤销它的 disposer.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis } = require('../runtime/cordis.js')
require('../runtime/dsh.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']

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
  // tools 桩: 每条生效的限制记下 (agent id, filter)
  const restrictions = []
  const tools = {
    restrict(filter) {
      if (!filter.deny?.length && !filter.allow?.length) throw new Error('empty filter')
      const entry = { agent: this.agentId, filter }
      restrictions.push(entry)
      return () => { const i = restrictions.indexOf(entry); if (i >= 0) restrictions.splice(i, 1) }
    },
  }
  // agent: 一个 fiber; 它的 ctx 上的 tools 带着 agent id (dsh 里是 agent 作用域的 tools)
  const agents = new Map()
  const spawnAgent = async (id) => {
    let agent
    const fiber = root.plugin({
      name: `agent-${id}`,
      apply: (ctx) => {
        agent = { id, ctx: { get: (n) => (n === 'tools' ? { ...tools, agentId: id } : ctx.get(n)), fiber: ctx.fiber } }
        ctx.effect(() => () => root.emit('agent/disposed', { agent }))
      },
    })
    await settle()
    agents.set(id, fiber)
    root.emit('agent/created', { agent })
    await settle()
    return { agent, fiber }
  }
  return { root, fibers, settle, restrictions, spawnAgent }
}

const gate = {
  name: 'gate', host: 'dsh', inject: [], optional: [], provide: [],
  *body() {
    yield I.on('agent/created', function* () {
      yield I.put('restrict', { deny: ['mcp__windows__Screenshot'] })
    }, { name: 'agent', of: (ev) => ev.agent, ports: ['restrict'] })
  },
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

await check('agent 出现: 在它的作用域上登记限制', async () => {
  const h = host()
  h.root.plugin(toCordis(gate))
  await h.settle()
  await h.spawnAgent('a1')
  assert.deepStrictEqual(h.restrictions.map((r) => [r.agent, r.filter.deny]), [['a1', ['mcp__windows__Screenshot']]])
})

await check('agent 先结束: 限制撤销, 反应子 fiber 移除', async () => {
  const h = host()
  const g = h.root.plugin(toCordis(gate))
  await h.settle()
  const { fiber } = await h.spawnAgent('a1')
  const before = [...h.fibers].filter((f) => f.uid !== null).length
  fiber.dispose()
  await h.settle()
  assert.deepStrictEqual(h.restrictions, [])
  assert.strictEqual([...h.fibers].filter((f) => f.uid !== null).length, before - 2) // agent 与反应子 fiber
  assert.strictEqual(STATES[g.state], 'ACTIVE')
})

await check('插件先结束: 限制撤销, agent 照常', async () => {
  const h = host()
  const g = h.root.plugin(toCordis(gate))
  await h.settle()
  const { fiber } = await h.spawnAgent('a1')
  g.dispose()
  await h.settle()
  assert.deepStrictEqual(h.restrictions, [])
  assert.strictEqual(STATES[fiber.state], 'ACTIVE')
})

await check('两个 agent 各自一份: 结束一个只撤它的限制', async () => {
  const h = host()
  h.root.plugin(toCordis(gate))
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  await h.spawnAgent('a2')
  a1.fiber.dispose()
  await h.settle()
  assert.deepStrictEqual(h.restrictions.map((r) => r.agent), ['a2'])
})

await check('限制被宿主拒绝 (空过滤器): 反应子 fiber 失败, 插件与 agent 照常', async () => {
  const h = host()
  const bad = { ...gate, name: 'bad-gate', *body() {
    yield I.on('agent/created', function* () { yield I.put('restrict', { deny: [] }) },
      { name: 'agent', of: (ev) => ev.agent, ports: ['restrict'] })
  } }
  const g = h.root.plugin(toCordis(bad))
  await h.settle()
  const { fiber } = await h.spawnAgent('a1')
  assert.deepStrictEqual(h.restrictions, [])
  assert.strictEqual(STATES[g.state], 'ACTIVE')
  assert.strictEqual(STATES[fiber.state], 'ACTIVE')
  assert.ok([...h.fibers].some((f) => STATES[f.state] === 'FAILED'))
})

await check('形状不符 (put restrict 时多了字段): 运行时拒绝', async () => {
  const h = host()
  const typo = { ...gate, name: 'typo-gate', *body() {
    yield I.on('agent/created', function* () { yield I.put('restrict', { deny: ['x'], denny: ['y'] }) },
      { name: 'agent', of: (ev) => ev.agent, ports: ['restrict'] })
  } }
  h.root.plugin(toCordis(typo))
  await h.settle()
  await h.spawnAgent('a1')
  assert.deepStrictEqual(h.restrictions, [])
})

await check('前端生成的 edsl-dsh-gate (racket/dsh.rkt): 每个 agent 的作用域上一条限制, agent 结束即撤', async () => {
  const { edsl_dsh_gate } = require('../out/racket/dsh.js')
  const h = host()
  const g = h.root.plugin(toCordis(edsl_dsh_gate))
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  await h.spawnAgent('a2')
  assert.deepStrictEqual(h.restrictions.map((r) => [r.agent, r.filter.deny]), [['a1', ['edsl_demo_echo']], ['a2', ['edsl_demo_echo']]])
  a1.fiber.dispose()
  await h.settle()
  assert.deepStrictEqual(h.restrictions.map((r) => r.agent), ['a2'])
  g.dispose()
  await h.settle()
  assert.deepStrictEqual(h.restrictions, [])
})

out(`${checks} checks passed`)
process.exit(0)
