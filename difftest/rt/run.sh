#!/bin/sh
# rt.js 与演算逐步对拍 (在 WSL 中运行): sh rt/run.sh [最大脚本长度, 默认 3] [种子, 默认 o,1,2,3]
# 1. 编译 replay (rt/calculus.ml 由 ExtractRt.v 抽取, 见 README.md);
# 2. 在 rt.js 上跑 cordis/gen.mjs 的用例, 轨迹交给 replay 重放;
# 3. 按分歧种类汇总, 每类给出最短见证. 结果写到 .out/rt.txt 与 .out/summary-rt.md.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEN=${1:-3}
SEEDS=${2:-o,1,2,3}
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-rt}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD" "$HERE/../.out"
cp "$HERE"/calculus.ml "$HERE"/calculus.mli "$HERE"/replay.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c calculus.mli calculus.ml &&
  ocamlopt -w +a-4-9-26-27-32..42-44-45-48-70 calculus.cmx replay.ml -o replay )
node "$HERE/run.mjs" "$LEN" "$SEEDS" > "$BUILD/trace.txt"
"$BUILD/replay" "$BUILD/trace.txt" > "$HERE/../.out/rt.txt"
node "$HERE/summarize.mjs" "$HERE/../.out/rt.txt" "$BUILD/trace.txt" "$LEN" > "$HERE/../.out/summary-rt.md"
rm -f "$BUILD/trace.txt"   # 长度 4 时约 300 MB
cat "$HERE/../.out/summary-rt.md"
