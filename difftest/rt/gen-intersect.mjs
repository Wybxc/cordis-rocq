// rt.js 对拍的第二个组件库: 带载荷的反应 (交集生命期, theories/Ext/Intersect.v; docs/EDSL.md 10.9).
// 用法: rt/run.mjs 在 RT_LIB=intersect 时用它, 代替 cordis/gen.mjs.
//
// agent e 的条目键是 10 + e (rt.js 里是 agent#e). 门 G 的处理器族是 e ↦ R_e (组件 4 + e), R_e 依赖条目键
// 10 + e 并在上面登记一项; 演算里这是 Intersect 的 I-React, rt.js 里是带作用域的反应. 脚本里除了插入,
// dispose, restart, reset, 还有 emit e: 发一次 agent 事件, 载荷是 e (每个 Active 的门各起一个反应子 fiber).

export const LIB = [
  /* 0 A1  */ { deps: [], provs: [11], body: [['provide', 11], ['op', 11, 1, 1]] }, // provide 之后的效应, 检查守卫
  /* 1 A2  */ { deps: [], provs: [12], body: [['provide', 12]] },
  /* 2 G   */ { deps: [], provs: [], body: [], reacts: [4] },                       // e ↦ R_e = 4 + e
  /* 3 G'  */ { deps: [], provs: [], body: [], reacts: [7] },                       // e ↦ R'_e = 7 + e
  /* 4 Q   */ { deps: [11], provs: [], body: [['op', 11, 3, 3]] },                  // agent 1 的普通依赖者
  /* 5 R1  */ { deps: [11], provs: [], body: [['op', 11, 51, 51]] },
  /* 6 R2  */ { deps: [12], provs: [], body: [['op', 12, 52, 52]] },
  /* 7 R3  */ { deps: [13], provs: [], body: [['op', 13, 53, 53]] },                // agent 3 不存在
  /* 8 R'1 */ { deps: [11], provs: [], body: [['op', 11, 61, 61], ['fail']] },
  /* 9 R'2 */ { deps: [12], provs: [], body: [['op', 12, 62, 62], ['fail']] },
  /* 10 R'3 */ { deps: [13], provs: [], body: [['op', 13, 63, 63], ['fail']] },
]
export const NAMES = ['A1', 'A2', 'G', "G'", 'Q', 'R1', 'R2', 'R3', "R'1", "R'2", "R'3"]
// 反应子 fiber 的作用域端口: 处理器 put 到它, 落到作用域实例的条目上
export const SCOPE = { name: 'agent', port: 'r', base: 10 }
const INSERTABLE = [0, 1, 2, 3, 4]
const EVENTS = [1, 2, 3]

function* scripts(len, prefix = [], inserts = []) {
  if (prefix.length === len) { yield { script: prefix, inserts }; return }
  for (const c of INSERTABLE) yield* scripts(len, [...prefix, { op: 'insert', c }], [...inserts, c])
  for (const e of EVENTS) yield* scripts(len, [...prefix, { op: 'emit', e }], inserts)
  for (let i = 0; i < inserts.length; i++)
    for (const op of ['dispose', 'restart', 'reset']) yield* scripts(len, [...prefix, { op, i }], inserts)
}

// 加载中途的动作: 在某个会加载的组件的第 j 条指令之前执行 (反应子 fiber 不挂中途动作)
function* armedFor(inserts) {
  for (const c of new Set(inserts)) {
    for (let j = 0; j <= LIB[c].body.length; j++) {
      for (const c2 of INSERTABLE) yield { op: 'insert', c: c2, at: [c, j] }
      for (const e of EVENTS) yield { op: 'emit', e, at: [c, j] }
      for (let i = 0; i < inserts.length; i++)
        for (const op of ['dispose', 'restart']) yield { op, i, at: [c, j] }
    }
  }
}

export function* cases(maxLen = 3, maxArmedLen = Math.min(maxLen - 1, 3)) {
  let n = 0
  for (let len = 1; len <= maxLen; len++) {
    for (const { script, inserts } of scripts(len)) {
      if (!script.some(a => a.op === 'insert')) continue
      yield { id: `s${n++}`, script }
      if (len > maxArmedLen) continue
      for (const a of armedFor(inserts)) yield { id: `s${n++}`, script: [...script, a] }
    }
  }
}

export function describe(script) {
  return script.map(a => {
    const what = a.op === 'insert' ? `insert ${NAMES[a.c]}` : a.op === 'emit' ? `emit ${a.e}` : `${a.op} #${a.i}`
    return a.at ? `${what} @${NAMES[a.at[0]]}:${a.at[1]}` : what
  }).join(', ')
}
