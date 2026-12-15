#!/usr/bin/env bash
# 仅在已核对的数据盘工作目录运行，旧检查点只读。
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1; export TMPDIR=$PWD/tmp XDG_CACHE_HOME=$PWD/cache XDG_STATE_HOME=$PWD/state; p="${RESEARCH_PREFIX:?请指定包含 lean 和 mathlib 的工具链前缀}"; export PATH=$p/lean/bin:$PATH LEAN_PATH=$PWD/lib:$p/mathlib/lib LEAN_NUM_THREADS=3 PYTHONPATH=$PWD/tools/e3:$PWD/../work41/tools/e3:$PWD/../work39/tools/e3:$PWD/../work40/tools/e3:$PWD/../work42/tools/e3:$PWD/../work43/tools/e3${EXTRA_PYTHONPATH:+:$EXTRA_PYTHONPATH};
# 设置工作盘标识后，先确认当前目录位于指定卷。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
(cd ../work43 && sha256sum --quiet -c checkpoints/verified)
mkdir -p lib/tools/e3 cache tmp state logs checkpoints
cp ../work43/lib/tools/e3/*.olean lib/tools/e3/
printf 'import tools.e3.DeltaBound\n' >tmp/Audit.lean
for m in DeltaPack DeltaThree DeltaBound; do
  timeout 120 lean -DautoImplicit=false -DwarningAsError=true -o lib/tools/e3/$m.olean tools/e3/$m.lean >logs/$m 2>&1
  timeout 120 leanchecker -v tools.e3.$m >logs/replay-$m 2>&1
  awk '/^theorem / {print "#print axioms BitRace.Delta." $2}' tools/e3/$m.lean >>tmp/Audit.lean
done
timeout 120 lean -DautoImplicit=false -DwarningAsError=true tmp/Audit.lean >logs/axioms
if grep -E 'sorryAx|ofReduceBool|error:' logs/axioms; then exit 1; fi
echo 已重放
printf '79 0 2\n99 0 2\n119 0 2\n201 0 2\n84 10 2\n105 12 2\n100 10 2\n96 8 2\n96 6 2\n119 0 1\n119 0 4\n119 0 8\n' | xargs -n3 -P4 timeout 180 python3 tools/e3/delta_scale.py >logs/samples
test "$(ls checkpoints/sample-*.json | wc -l)" = 12
for m in test cost pair word strip; do
  timeout 150 python3 -u tools/e3/delta_$m.py >logs/$m.part
  mv logs/$m.part logs/$m
  echo $m
done
grep -q 全折线可行 logs/strip
test "$(grep -c 严格排除 logs/strip)" = 2
mkdir -p legacy/checkpoints
cp ../work43/checkpoints/global-*.json legacy/checkpoints/
(cd legacy; printf '79 8 200000\n99 10 400000\n119 12 1000000\n201 25 300000\n' | xargs -n3 -P4 timeout 180 python3 ../../work43/tools/e3/sync_scale.py) >logs/legacy
sha256sum tools/e3/Delta*.lean tools/e3/delta*.py tools/e3/delta_replay.sh lib/tools/e3/Delta*.olean logs/Delta* logs/replay-Delta* logs/{legacy,axioms,samples,test,cost,pair,word,strip} checkpoints/sample-*.json >checkpoints/list.part
sha256sum --quiet -c checkpoints/list.part
mv checkpoints/list.part checkpoints/verified
wc -l checkpoints/verified
sha256sum checkpoints/verified
