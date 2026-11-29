// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/cordis.mjs edsl/out/racket/examples.js
// 经适配层 runtime/cordis.js 把生成的插件放到真实的 Cordis 上 (dsh 自带的版本, 由 checker 的加载钩子提供),
// 检查 test/run.js 在 rt.js 上检查的那些性质, 外加一项 Cordis 本身不保证的: 撤销按 LIFO 串行, 子 fiber 先于父 fiber 更早的效应撤销.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import path from 'node:path'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis, contributions, resources } = require('../runtime/cordis.js')
const timer = require('../payload/timer.js')
const echo = require('../payload/echo.js')
const P = require(path.resolve(process.argv[2]))
const roots = ['tools_host', 'config', 'shell', 'alias', 'pet', 'shell_plus']

// Cordis 把插件的错误打到 logger; 测试里不要这些输出.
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
  return { root, fibers, settle }
}

// 宿主一侧的 view, 与 test/run.js 相同
function toolsView(root) {
  const C = contributions(root, 'tools')
  if (C === null) return null
  const plain = new Set(C.filter((c) => c.name && !c.when).map((c) => c.name))
  const show = (c) => (c.exec ? c.exec('x') : `alias ${c.alias}`)
  const best = {}
  for (const c of C) {
    if (!c.name || (c.when && !plain.has(c.when))) continue
    const b = best[c.name]
    if (!b || c.prio > b.prio || (c.prio === b.prio && show(c) < show(b))) best[c.name] = c
  }
  return {
    tools: Object.keys(best).sort().map((n) => `${n} -> ${show(best[n])}`),
    restrict: C.filter((c) => c.restrict).map((c) => `${c.restrict} deny ${c.deny}`).sort(),
  }
}

async function assemble(names, { rnd = null } = {}) {
  const h = host()
  const ids = {}
  for (const n of names) {
    ids[n] = h.root.plugin(toCordis(P[n]))
    if (rnd) for (let i = Math.floor(rnd() * 6); i > 0; i--) await turn()
  }
  await h.settle()
  return { ...h, ids }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const EXPECTED = ['cat -> cat x', 'dir -> alias ls', 'ls -> ls --color x', 'pet -> pet x', 'pet-help -> pet-help x']
const base = timer.live()

const m0 = await assemble(roots)
await check('加载期间没有运行载荷代码', () => assert.strictEqual(echo.made, 0))
await check('静态组装: view 符合预期', () => {
  assert.deepStrictEqual(toolsView(m0.root), { tools: EXPECTED, restrict: [] })
  assert.strictEqual(timer.live(), base + 1)
})

await check('合流: 50 个随机安装顺序 (安装之间随机让出事件循环) 到达同一终态', async () => {
  for (let seed = 1; seed <= 50; seed++) {
    let s = seed
    const rnd = () => ((s = (s * 1103515245 + 12345) % 2147483648) / 2147483648)
    const order = [...roots].sort(() => rnd() - 0.5)
    const m = await assemble(order, { rnd })
    assert.deepStrictEqual(toolsView(m.root), { tools: EXPECTED, restrict: [] }, `seed ${seed}`)
    for (const n of order) m.ids[n].dispose()
    await m.settle()
  }
  assert.strictEqual(timer.live(), base + 1) // toolsView 调用 exec, 会构造载荷, 所以这里不比 echo.made
})

await check('恢复: 卸载 pet 后与不装 pet 的终态相同, 资源已释放', async () => {
  const m = await assemble(roots)
  assert.strictEqual(timer.live(), base + 2)
  m.ids.pet.dispose()
  await m.settle()
  const m2 = await assemble(roots.filter((n) => n !== 'pet'))
  assert.deepStrictEqual(toolsView(m.root), toolsView(m2.root))
  assert.strictEqual(timer.live(), base + 1)
  for (const n of roots) m.ids[n].dispose()
  for (const n of roots.filter((n) => n !== 'pet')) m2.ids[n].dispose()
  await m.settle(); await m2.settle()
})

await check('可选依赖: config 出现/消失时 pet 重新加载', async () => {
  const m = await assemble(['tools_host', 'pet'])
  assert.deepStrictEqual(toolsView(m.root).tools, ['pet-help -> pet-help x'])
  const c = m.root.plugin(toCordis(P.config))
  await m.settle()
  assert.deepStrictEqual(toolsView(m.root).tools, ['pet -> pet x', 'pet-help -> pet-help x'])
  c.dispose()
  await m.settle()
  assert.deepStrictEqual(toolsView(m.root).tools, ['pet-help -> pet-help x'])
  assert.strictEqual(timer.live(), base + 2)
  m.ids.pet.dispose(); m.ids.tools_host.dispose()
  await m.settle()
  assert.strictEqual(timer.live(), base + 1)
})

await check('反应: agent/created 的效应随 pet 卸载而撤销', async () => {
  const m = await assemble(roots)
  m.root.emit('agent/created', { agent: 'a1' })
  m.root.emit('agent/created', { agent: 'a2' })
  await m.settle()
  assert.deepStrictEqual(toolsView(m.root).restrict, ['a1 deny rm', 'a2 deny rm'])
  m.ids.pet.dispose()
  await m.settle()
  assert.deepStrictEqual(toolsView(m.root).restrict, [])
  for (const n of roots) m.ids[n].dispose()
  await m.settle()
})

await check('撤走 tools-host: 依赖者级联卸载, 绑定消失, 资源释放', async () => {
  const m = await assemble(roots)
  m.ids.tools_host.dispose()
  await m.settle()
  assert.strictEqual(contributions(m.root, 'tools'), null)
  assert.strictEqual(timer.live(), base + 1)
  const st = (n) => STATES[m.ids[n].state]
  assert.deepStrictEqual(['alias', 'shell', 'shell_plus', 'config'].map(st), ['PENDING', 'PENDING', 'PENDING', 'ACTIVE'])
  // pet 有可选依赖, 是外壳 fiber; 外壳也 inject tools, 所以同样停在 PENDING
  assert.strictEqual(st('pet'), 'PENDING')
  for (const n of roots) m.ids[n].dispose()
  await m.settle()
})

await check('卸载后宿主缓存的 exec 调用即抛错, 重新加载得到新的闭包', async () => {
  const m = await assemble(roots)
  const petExec = () => contributions(m.root, 'tools').find((c) => c.name === 'pet').exec
  const cached = petExec()
  assert.strictEqual(cached('x'), 'pet x')
  m.ids.config.dispose()
  await m.settle()
  assert.throws(() => cached('x'), /revoked: pet put tools/)
  m.ids.config = m.root.plugin(toCordis(P.config))
  await m.settle()
  assert.strictEqual(petExec()('y'), 'pet y')
  assert.throws(() => cached('x'), /revoked/)
  for (const n of roots) m.ids[n].dispose()
  await m.settle()
})

await check('撤销按 LIFO 串行: 子 fiber 卸载完之后, 父 fiber 才撤销 spawn 之前的效应', async () => {
  // Cordis 自己用 Promise.all 并发执行 disposer (差异 e); 适配层的撤销栈要保证这里的次序
  const seen = []
  const probe = (h) => ({
    acquire: () => ({}),
    release: () => { seen.push(contributions(h.root, 'tools').map((c) => c.name).sort().join(',')) },
  })
  const h = host()
  h.root.plugin(toCordis(P.tools_host))
  const child = {
    name: 'child', inject: ['tools'], optional: [], provide: [],
    // 探针之后再登记几项: 卸载时它们先撤, 探针要多等几轮. 并发执行 (Cordis 自己的 Promise.all) 时,
    // 父 fiber 在这几轮里就撤掉了 a, 探针会看到; 串行 LIFO 时父 fiber 等子 fiber 移除之后才撤 a.
    *body() {
      yield I.put('tools', { name: 'b' }); yield I.resource(probe(h), [])
      for (let i = 0; i < 5; i++) yield I.put('tools', { name: `b${i}` })
    },
  }
  const parent = {
    name: 'parent', inject: ['tools'], optional: [], provide: [],
    *body() { yield I.put('tools', { name: 'a' }); yield I.spawn(child); yield I.put('tools', { name: 'c' }) },
  }
  const f = h.root.plugin(toCordis(parent))
  await h.settle()
  assert.deepStrictEqual(contributions(h.root, 'tools').map((c) => c.name).sort(), ['a', 'b', 'b0', 'b1', 'b2', 'b3', 'b4', 'c'])
  f.dispose()
  await h.settle()
  // 子 fiber 释放资源时: c 已撤 (在 spawn 之后), b 还在 (子 fiber 自己的, 更晚撤), a 还在 (在 spawn 之前)
  assert.deepStrictEqual(seen, ['a,b'])
  assert.deepStrictEqual(contributions(h.root, 'tools'), [])
})

await check('释放失败: 记为泄漏, fiber 照常卸载, 其余资源照常释放', async () => {
  const flaky = require('../payload/flaky.js')
  const h = host()
  const leaked = resources.leaked.length
  const before = timer.live()
  const plugin = {
    name: 'flaky', inject: [], optional: [], provide: [],
    *body() { yield I.resource(timer, ['a']); yield I.resource(flaky, ['b']); yield I.resource(timer, ['c']) },
  }
  const f = h.root.plugin(toCordis(plugin))
  await h.settle()
  assert.strictEqual(timer.live(), before + 2)
  f.dispose()
  await h.settle()
  assert.strictEqual(STATES[f.state], 'DISPOSED')
  assert.strictEqual(timer.live(), before)
  assert.strictEqual(resources.leaked.length, leaked + 1)
  assert.match(resources.leaked.at(-1).why, /cannot release b/)
})

await check('失败: 程序失败时已登记的效应撤销, fiber 停在 FAILED', async () => {
  const h = host()
  h.root.plugin(toCordis(P.tools_host))
  const plugin = {
    name: 'failing', inject: ['tools'], optional: [], provide: [],
    *body() { yield I.put('tools', { name: 'z' }); yield I.fail('boom') },
  }
  const f = h.root.plugin(toCordis(plugin))
  await h.settle()
  assert.strictEqual(STATES[f.state], 'FAILED')
  assert.deepStrictEqual(contributions(h.root, 'tools'), [])
})

await check('失败按视图记录 (ViewFail): 同一视图下停在 FAILED, restart 不清除; 提供者换了或消失即清除', async () => {
  const h = host()
  const st = (f) => STATES[f.state]
  const cfg = (bad) => ({
    name: bad ? 'cfg_bad' : 'cfg_good', inject: [], optional: [], provide: ['cfg'],
    *body() { yield I.provide('cfg', { bad }) },
  })
  const user = {
    name: 'user', inject: ['cfg'], optional: [], provide: [],
    *body() { const F = yield I.read('cfg'); if (F.bad) yield I.fail('bad config') },
  }
  const bad = h.root.plugin(toCordis(cfg(true)))
  const u = h.root.plugin(toCordis(user))
  await h.settle()
  assert.strictEqual(st(u), 'FAILED')
  u.restart().catch(() => {}) // 视图没变: 演算的 ORestart 对失败的 fiber 不起作用
  await h.settle()
  assert.strictEqual(st(u), 'FAILED')
  bad.dispose() // 依赖消失: 失败清除, 停在 PENDING
  await h.settle()
  assert.strictEqual(st(u), 'PENDING')
  const bad2 = h.root.plugin(toCordis(cfg(true))) // 新的提供者实例, 同样的 F: 再失败一次
  await h.settle()
  assert.strictEqual(st(u), 'FAILED')
  bad2.dispose()
  const good = h.root.plugin(toCordis(cfg(false))) // 换了提供者: 照常加载
  await h.settle()
  assert.strictEqual(st(u), 'ACTIVE')
  u.dispose(); good.dispose()
  await h.settle()
})

for (const n of roots) m0.ids[n].dispose()
await m0.settle()
await check('全部卸载后没有泄漏的资源', () => {
  assert.strictEqual(timer.live(), base)
  assert.strictEqual(resources.held.size, 0)
})
out(`${checks} checks passed`)
process.exit(0)
