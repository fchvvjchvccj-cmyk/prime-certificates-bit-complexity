#!/usr/bin/env bash
# 依赖已核验的 BlockBank。重新编译任意块长筛、整数带和冻结计时模块。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/stride.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Stride*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in StrideGap StrideCell StrideWalk StrideTest StridePlan StrideRuns StrideNumber StrideExact StridePort StrideReturn StrideClock StrideInput StrideGuard StrideFrozen; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.StrideFrozen
#print axioms BitRace.Replay.Composite.Stride.scale
#print axioms BitRace.Replay.Composite.Stride.limits
#print axioms BitRace.Replay.Composite.Stride.excludes
#print axioms BitRace.Replay.Composite.Stride.pressure
#print axioms BitRace.Replay.Composite.Stride.tick_eq
#print axioms BitRace.Replay.Composite.Stride.thin_size
#print axioms BitRace.Replay.Composite.Stride.reduce_info
#print axioms BitRace.Replay.Composite.Stride.reduce_marks
#print axioms BitRace.Replay.Composite.Stride.block
#print axioms BitRace.Replay.Composite.Stride.traverse
#print axioms BitRace.Replay.Composite.Stride.travel
#print axioms BitRace.Replay.Composite.Stride.fields
#print axioms BitRace.Replay.Composite.Stride.header
#print axioms BitRace.Replay.Composite.Stride.compare_digit
#print axioms BitRace.Replay.Composite.Stride.closed
#print axioms BitRace.Replay.Composite.Stride.verdict
#print axioms BitRace.Replay.Composite.Stride.path_exists
#print axioms BitRace.Replay.Composite.Stride.erase_reduce
#print axioms BitRace.Replay.Composite.Stride.clean_size
#print axioms BitRace.Replay.Composite.Stride.loop_connected
#print axioms BitRace.Replay.Composite.Stride.continue_loop
#print axioms BitRace.Replay.Composite.Stride.drive
#print axioms BitRace.Replay.Composite.Stride.washed
#print axioms BitRace.Replay.Composite.Stride.device_finite
#print axioms BitRace.Replay.Composite.Stride.clean_run
#print axioms BitRace.Replay.Composite.Stride.parse
#print axioms BitRace.Replay.Composite.Stride.leading
#print axioms BitRace.Replay.Composite.Stride.binary
#print axioms BitRace.Replay.Composite.Stride.rows_eq
#print axioms BitRace.Replay.Composite.Stride.rep_eq
#print axioms BitRace.Replay.Composite.Stride.hit_of_valid
#print axioms BitRace.Replay.Composite.Stride.safe
#print axioms BitRace.Replay.Composite.Stride.low_odd
#print axioms BitRace.Replay.Composite.Stride.exp_le
#print axioms BitRace.Replay.Composite.Stride.unique_raw
#print axioms BitRace.Replay.Composite.Stride.exact_test
#print axioms BitRace.Replay.Composite.Stride.dominates
#print axioms BitRace.Replay.Composite.Stride.beyond
#print axioms BitRace.Replay.Composite.Stride.entering
#print axioms BitRace.Replay.Composite.Stride.load_tail
#print axioms BitRace.Replay.Composite.Stride.load
#print axioms BitRace.Replay.Composite.Stride.leaving
#print axioms BitRace.Replay.Composite.Stride.restore_tail
#print axioms BitRace.Replay.Composite.Stride.wrap_finite
#print axioms BitRace.Replay.Composite.Stride.wrapped
#print axioms BitRace.Replay.Composite.Stride.budget
#print axioms BitRace.Replay.Composite.Stride.large_samples
#print axioms BitRace.Replay.Composite.Stride.measured
#print axioms BitRace.Replay.Composite.Stride.within
#print axioms BitRace.Replay.Composite.Stride.loaded
#print axioms BitRace.Replay.Composite.Stride.reading
#print axioms BitRace.Replay.Composite.Stride.input_odd
#print axioms BitRace.Replay.Composite.Stride.route
#print axioms BitRace.Replay.Composite.Stride.install
#print axioms BitRace.Replay.Composite.Stride.finite_front
#print axioms BitRace.Replay.Composite.Stride.accept_ticks
#print axioms BitRace.Replay.Composite.Stride.pass
#print axioms BitRace.Replay.Composite.Stride.prime_word
#print axioms BitRace.Replay.Composite.Stride.full_budget
#print axioms BitRace.Replay.Composite.Stride.rejects
#print axioms BitRace.Replay.Composite.Stride.transfer
#print axioms BitRace.Replay.Composite.Stride.prime_credit
#print axioms BitRace.Replay.Composite.Stride.frozen_hit
#print axioms BitRace.Replay.Composite.Stride.joint
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 64:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("64 项公理检查通过")
PY
sha256sum tools/e3/StrideGap.lean tools/e3/StrideCell.lean tools/e3/StrideWalk.lean tools/e3/StrideTest.lean tools/e3/StridePlan.lean tools/e3/StrideRuns.lean tools/e3/StrideNumber.lean tools/e3/StrideExact.lean tools/e3/StridePort.lean tools/e3/StrideReturn.lean tools/e3/StrideClock.lean tools/e3/StrideInput.lean tools/e3/StrideGuard.lean tools/e3/StrideFrozen.lean tools/e3/stride.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
