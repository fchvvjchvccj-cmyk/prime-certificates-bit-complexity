#!/usr/bin/env bash
# 在独立数据盘内运行。各组证书都先读已存在的完整根片。
set -euo pipefail
p="${RESEARCH_PREFIX:?请指定包含 lean 和 mathlib 的工具链前缀}"
export TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state
export PATH=$p/lean/bin:$PATH LEAN_PATH=$PWD/lib:$p/mathlib/lib LEAN_NUM_THREADS=3
export PYTHONPATH=$PWD/tools/e3:$PWD/../work41/tools/e3:$PWD/../work39/tools/e3:$PWD/../work40/tools/e3:$PWD/../work42/tools/e3${EXTRA_PYTHONPATH:+:$EXTRA_PYTHONPATH}
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
(cd ../work42 && sha256sum --quiet -c checkpoints/verified)
mkdir -p lib/tools/e3 cache tmp state logs checkpoints upper/{tmp,checkpoints}
cp ../work42/lib/tools/e3/*.olean lib/tools/e3/
printf 'import tools.e3.SyncAll\n' >tmp/Audit.lean
for m in SyncGate SyncCount SyncAll; do
  timeout 120 lean -DautoImplicit=false -DwarningAsError=true -o lib/tools/e3/$m.olean tools/e3/$m.lean >logs/$m 2>&1
  timeout 120 leanchecker -v tools.e3.$m >logs/replay-$m 2>&1
  awk '/^theorem / {print "#print axioms BitRace.Sync." $2}' tools/e3/$m.lean >>tmp/Audit.lean
done
timeout 120 lean -DautoImplicit=false -DwarningAsError=true tmp/Audit.lean >logs/axioms
if grep -E 'sorryAx|ofReduceBool|error:' logs/axioms; then exit 1; fi
echo 已重放
gcc -shared -fPIC -O3 ../work42/tools/e3/joint_lp.c -o tmp/lp.so
cp tmp/lp.so upper/tmp/
seq 0 167 | xargs -n1 -P 10 timeout 350 python3 -B tools/e3/sync_cover.py make >logs/main-make
seq 0 167 | xargs -n1 -P 10 timeout 200 python3 -B tools/e3/sync_cover.py check >logs/check
(cd upper && seq 0 191 | xargs -n1 -P 12 timeout 420 python3 -B ../tools/e3/sync_wide.py make) >logs/upper-make
(cd upper && seq 0 191 | xargs -n1 -P 10 timeout 200 python3 -B ../tools/e3/sync_wide.py check) >logs/ucheck
echo 已核对覆盖
timeout 160 python3 -B tools/e3/sync_pressure.py 15 18 20 25 >logs/pressure
timeout 100 python3 -B tools/e3/sync_volume.py >logs/volume
timeout 180 python3 -B tools/e3/sync_test.py >logs/test
printf '79 8 200000\n99 10 400000\n119 12 1000000\n201 25 300000\n' | xargs -n3 -P 4 timeout 220 python3 -B tools/e3/sync_scale.py >logs/scales
echo 已核对整数
sha256sum tools/e3/Sync*.lean tools/e3/sync*.py tools/e3/sync_replay.sh lib/tools/e3/Sync*.olean logs/Sync* logs/replay-Sync* logs/{axioms,check,ucheck,pressure,test,scales,volume} checkpoints/{joint-*,global-*}.json upper/checkpoints/joint-*.json >checkpoints/list.part
sha256sum --quiet -c checkpoints/list.part
mv checkpoints/list.part checkpoints/verified
wc -l checkpoints/verified
sha256sum checkpoints/verified
