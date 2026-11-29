// 在 edsl/runtime/rt.js 上跑 cordis/gen.mjs 的用例, 每走一步记一个事件和事件之后的快照, 交给 replay 逐步对照.
// 用法: node run.mjs <最大脚本长度> [种子, 逗号分隔, 默认 o,1,2,3]
//   RT_LIB=intersect 时换用 gen-intersect.mjs 的组件库: 带载荷的反应 (Ext/Intersect.v 的 I-React).
//   种子 o 按编号顺序调度 (rt 的默认), 数字是 rt 的随机调度种子. 每个用例对每个种子各跑一遍.
//
// 与 cordis/run.mjs 的差别:
//   - rt 本身逐步执行, 一步就是演算的一个标签, 所以比较的粒度是单个标签, 而不是 Cordis 的事件;
//   - rt 的服务只有贡献模型: ['op', k, x, v] 写成 put(k, x), 对应演算的 POp k (LOn x) (Services/Listeners.v);
//
// 输出 (replay 读):
//   case <id>/<种子>, comp <c> <deps> <provs> <body>, keys <ks>
//   ev <事件> | F <id>=<状态>[!] ... | B <k>=<owner>:<v>,<v> ...     (! 表示已 dispose)
//   事件: insert <id> <c> | refuse <c> | dispose <id> <0|1> | reset <id> <0|1> | restart <id> <0|1>
//         begin <id> | divert <id> | leave <id> | unloaded <id> | remove <id> | undo <id> | retire <id> <child>
//         step <id> done | step <id> put <k> <v> | step <id> provide <k> | step <id> spawn <child> | step <id> fail
//         react <id> <i> <e> <child>   (emit e 时 <id> 的第 i 个处理器在载荷 e 处起了反应子 fiber <child>)
//   rt 的 on 指令 (登记处理器) 与它的撤销在演算里没有标签 (处理器是组件静态的一部分), 不记事件.
//   settled | stuck
//   end

import { createRequire } from 'node:module'
const { LIB, cases, SCOPE } = await import(process.env.RT_LIB === 'intersect' ? './gen-intersect.mjs' : '../cordis/gen.mjs')

const require = createRequire(import.meta.url)
const { I, Manager } = require('../../edsl/runtime/rt.js')

const maxLen = Number(process.argv[2] ?? 3)
const seeds = (process.argv[3] ?? 'o,1,2,3').split(',').map(s => (s === 'o' ? null : Number(s)))

const STATE = { loading: 'LOADING', active: 'ACTIVE', unloading: 'UNLOADING' }
// 演算的键 -> rt 的键: 作用域实例的条目键 base + e 在 rt 里是 `${name}#${e}`
const rk = (k) => (SCOPE && k > SCOPE.base ? `${SCOPE.name}#${k - SCOPE.base}` : `${k}`)
const ck = (key) => (SCOPE && key.startsWith(`${SCOPE.name}#`) ? SCOPE.base + Number(key.slice(SCOPE.name.length + 1)) : Number(key))
// 贡献的值: 作用域端口的贡献记着端口名 ({ port, value })
const cv = (v) => (v !== null && typeof v === 'object' ? v.value : v)
const out = []

function mulberry32(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

function runCase(tc, seed) {
  const m = new Manager()
  const rnd = seed === null ? null : mulberry32(seed)
  const lines = []
  const seen = []          // rt 的 fiber 编号, 按创建顺序
  const inserted = []      // 第 i 次 insert 的 fiber 编号 (被拒为 null)
  const keys = [...new Set(LIB.flatMap(c => [...c.deps, ...c.provs]))].sort((a, b) => a - b)
  const armed = tc.script.filter(a => a.at)
  const fired = new Set()

  function snapshot() {
    const f = seen.map(id => {
      const g = m.fibers.get(id)
      if (!g) return `${id}=DISPOSED`
      const st = g.phase === 'inactive' ? (g.error ? 'FAILED' : 'PENDING') : STATE[g.phase]
      return `${id}=${st}${g.disposed ? '!' : ''}`
    })
    const b = keys.filter(k => m.bindings.has(rk(k))).map(k => {
      const bd = m.bindings.get(rk(k))
      const vs = bd.C.map(c => cv(c.value)).sort((x, y) => x - y)
      return `${k}=${bd.owner}:${vs.join(',') || '.'}`
    })
    return `| F ${f.join(' ')} | B ${b.join(' ')}`
  }
  const log = (ev) => lines.push(`ev ${ev} ${snapshot()}`)

  // 组件 c 的插件. 生成器在交出第 j 条指令之前把 st.next 设为 j + 1, 驱动据此知道下一次 gen.next
  // 会交出第几条指令, 在那之前执行挂在 (c, j) 上的编排动作 (加载中途).
  const defs = []
  // 反应子 fiber 的程序: 组件 rc 的指令, 作用域实例的条目键经作用域端口 put
  const reaction = (rc) => function* () {
    for (const [kind, ...args] of LIB[rc].body) {
      if (kind === 'op') yield I.put(args[0] > SCOPE.base ? SCOPE.port : rk(args[0]), args[1])
      else if (kind === 'fail') yield I.fail('PFail')
      else throw new Error(`reaction instruction ${kind}`)
    }
  }
  LIB.forEach((comp, c) => {
    defs.push({
      name: `c${c}`, c, inject: comp.deps.map(rk), optional: [], provide: comp.provs.map(rk),
      body: () => {
        const st = { next: 0 }
        const g = (function* () {
          // 处理器族 e ↦ b + e: 带作用域的反应, 作用域实例是载荷 e
          for (const b of comp.reacts ?? [])
            yield I.on('agent', (ev) => reaction(b + ev.agent)(), { name: SCOPE.name, of: (ev) => ev.agent, ports: [SCOPE.port] })
          for (let j = 0; j < comp.body.length; j++) {
            const [kind, ...args] = comp.body[j]
            st.next = j + 1
            if (kind === 'op') yield I.put(rk(args[0]), args[1])
            else if (kind === 'provide') yield I.provide(rk(args[0]), {})
            else if (kind === 'spawn') yield I.spawn(defs[args[0]])
            else if (kind === 'fail') yield I.fail('PFail')
          }
          st.next = comp.body.length + 1
        })()
        g.st = st
        return g
      },
    })
  })

  function act(a) {
    if (a.op === 'emit') {
      const before = new Set(m.fibers.keys())
      m.emit('agent', { agent: a.e })
      for (const child of [...m.fibers.keys()].filter(id => !before.has(id)).sort((x, y) => x - y)) {
        seen.push(child)
        log(`react ${m.fibers.get(child).parent} 0 ${a.e} ${child}`)
      }
    } else if (a.op === 'insert') {
      let id = null
      try { id = m.install(defs[a.c]) } catch (_) { lines.push(`ev refuse ${a.c} ${snapshot()}`) }
      inserted.push(id)
      if (id !== null) { seen.push(id); log(`insert ${id} ${a.c}`) }
    } else {
      const id = inserted[a.i]
      if (id === null || id === undefined) return
      const f = m.fibers.get(id)
      if (a.op === 'dispose') {
        m.dispose(id)
        log(`dispose ${id} ${f ? 1 : 0}`)
      } else if (a.op === 'reset') {
        const before = f ? f.error : null
        m.reset(id)
        log(`reset ${id} ${f && before !== null && f.error === null ? 1 : 0}`)
      } else if (a.op === 'restart') {
        log(`restart ${id} ${m.restart(id) ? 1 : 0}`)
      } else throw new Error(`unknown action ${a.op}`)
    }
  }

  function fire(f) {
    if (f.phase !== 'loading' || !f.gen?.st) return
    const j = f.gen.st.next
    for (const a of armed) {
      if (fired.has(a) || a.at[0] !== f.plugin.c || a.at[1] !== j) continue
      fired.add(a)
      act(a)
    }
  }

  // 返回 null: 演算里没有对应的标签 (on 的登记与撤销)
  function describe(id, msg) {
    if (/^on /.test(msg) || msg === 'undo on') return null
    if (msg === 'clear' || msg === 'begin' || msg === 'divert' || msg === 'leave' || msg === 'unloaded' || msg === 'remove') return `${msg} ${id}`
    if (msg === 'active') return `step ${id} done`
    if (msg.startsWith('fail:')) return `step ${id} fail`
    if (msg.startsWith('undo ')) return `undo ${id}`
    let r
    if ((r = /^retire #(\d+)$/.exec(msg))) return `retire ${id} ${r[1]}`
    if (/^put /.test(msg)) {
      const key = m.fibers.get(id).acc[0].key // 刚登记的那一项 (作用域端口落到作用域实例的条目上)
      return `step ${id} put ${ck(key)} ${cv(m.bindings.get(key).C.at(-1).value)}`
    }
    if ((r = /^provide (.+)@\d+$/.exec(msg))) return `step ${id} provide ${ck(r[1])}`
    if ((r = /^spawn c\d+#(\d+)$/.exec(msg))) { seen.push(Number(r[1])); return `step ${id} spawn ${r[1]}` }
    throw new Error(`unknown rt message ${msg}`)
  }

  // rt.settle 的调度, 外加在每步之前执行到期的中途动作. 不可走时 step 不改状态, 所以可以逐个试探.
  function settle() {
    for (let n = 0; n < 20000; n++) {
      const ids = [...m.fibers.keys()].sort((a, b) => a - b)
      if (rnd) {
        for (let i = ids.length - 1; i > 0; i--) {
          const j = Math.floor(rnd() * (i + 1)); [ids[i], ids[j]] = [ids[j], ids[i]]
        }
      }
      let moved = false
      for (const id of ids) {
        const f = m.fibers.get(id)
        if (!f) continue
        fire(f)
        const msg = m.step(id)
        if (msg) { const d = describe(id, msg); if (d !== null) log(d); moved = true; break }
      }
      if (!moved) { lines.push('settled'); return true }
    }
    lines.push('stuck')
    return false
  }

  for (const a of tc.script) {
    if (a.at) continue
    act(a)
    if (!settle()) break
  }

  const comps = LIB.map((comp, c) => {
    const body = comp.body.map(i => i.join('.')).join(';') || '-'
    const reacts = comp.reacts ? ` ${comp.reacts.join(',')}` : ''
    return `comp ${c} ${comp.deps.join(',') || '-'} ${comp.provs.join(',') || '-'} ${body}${reacts}`
  })
  out.push(`case ${tc.id}/${seed ?? 'o'}`, ...comps, `keys ${keys.join(',')}`, ...lines, 'end')
}

for (const tc of cases(maxLen)) {
  for (const seed of seeds) runCase(tc, seed)
  if (out.length > 50000) { process.stdout.write(out.join('\n') + '\n'); out.length = 0 }
}
process.stdout.write(out.join('\n') + '\n')
