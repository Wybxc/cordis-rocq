// 汇总 rt 对拍的结果: 按分歧种类与细节 (去掉编号) 归组, 每组给出脚本最短的见证和它到分歧为止的事件.
// 用法: node summarize.mjs <rt.txt> <trace.txt> <最大脚本长度>
import fs from 'node:fs'
import { cases, describe } from '../cordis/gen.mjs'

const [resFile, traceFile, maxLen] = process.argv.slice(2)
const res = fs.readFileSync(resFile, 'utf8').trim().split('\n')
const skipped = res.find(l => l.startsWith('skipped'))?.split(' ')[1] ?? '0'
const results = res.filter(l => !l.startsWith('skipped')).map(l => {
  const [id, verdict, ev, kind, ...rest] = l.split(' ')
  return { id, ok: verdict === 'ok', ev: Number(ev), kind, detail: rest.join(' ') }
})

const scripts = new Map()
for (const tc of cases(Number(maxLen))) scripts.set(tc.id, tc.script)
const script = (id) => scripts.get(id.split('/')[0])

const groups = new Map()
for (const r of results) {
  if (r.ok) continue
  const key = `${r.kind}: ${r.detail.replace(/\d+/g, 'N')}`
  const g = groups.get(key) ?? []
  g.push(r)
  groups.set(key, g)
}

const trace = new Map()
{
  let cur = null
  for (const line of fs.readFileSync(traceFile, 'utf8').split('\n')) {
    if (line.startsWith('case ')) { cur = line.slice(5); trace.set(cur, []) }
    else if (cur && (line.startsWith('ev ') || line === 'settled' || line === 'stuck')) trace.get(cur).push(line)
  }
}

const ok = results.filter(r => r.ok).length
const lines = [
  '# rt.js 与演算逐步对拍',
  '',
  `运行 (用例 × 种子): ${results.length}, 一致 ${ok}, 分歧 ${results.length - ok}; 含 restart 而跳过的用例 ${skipped}.`,
  '',
]
for (const [key, g] of [...groups].sort((a, b) => b[1].length - a[1].length)) {
  g.sort((a, b) => script(a.id).length - script(b.id).length || a.ev - b.ev)
  const w = g[0]
  lines.push(`## ${key}`, '', `${g.length} 次. 最短见证 ${w.id}: \`${describe(script(w.id))}\``, '', '```')
  for (const [i, l] of (trace.get(w.id) ?? []).slice(0, w.ev).entries()) lines.push(`${i + 1 === w.ev ? '>>' : '  '} ${l}`)
  lines.push(`   => ${w.detail}`, '```', '')
}
process.stdout.write(lines.join('\n') + '\n')
