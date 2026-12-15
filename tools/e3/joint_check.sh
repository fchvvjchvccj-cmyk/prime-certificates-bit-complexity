#!/usr/bin/env bash
# 在新目录复用已核验的上轮依赖。严格编译和重放分开保留输出。
set -eu
export TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
p="${RESEARCH_PREFIX:?请指定包含 lean 和 mathlib 的工具链前缀}"
export PATH=$p/lean/bin:$PATH LEAN_PATH=$PWD/lib:$p/mathlib/lib LEAN_NUM_THREADS=3
printf 'import tools.e3.JointCases\nimport tools.e3.JointMax\n' >tmp/Audit.lean
for a in JointRoot JointOrder JointGate JointCases JointAlgebra JointCount JointMax; do
  timeout 180 lean -DautoImplicit=false -DwarningAsError=true -o lib/tools/e3/$a.olean tools/e3/$a.lean >logs/$a 2>&1
  timeout 180 leanchecker -v tools.e3.$a >logs/replay-$a 2>&1
  awk '/^theorem / {print "#print axioms BitRace.Joint." $2}' tools/e3/$a.lean >>tmp/Audit.lean
  echo 完成 $a
done
lean -DautoImplicit=false -DwarningAsError=true tmp/Audit.lean >logs/axioms
if grep -E 'sorryAx|ofReduceBool|^.*error:' logs/axioms; then exit 1; fi
wc -l logs/axioms
