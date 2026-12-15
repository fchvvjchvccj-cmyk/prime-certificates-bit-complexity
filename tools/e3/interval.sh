#!/usr/bin/env bash
# 依赖已核验的 GrowClock。以下所有区间筛模块重新编译。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/interval.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Interval*.olean|Sharp*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in IntervalMass IntervalRatio IntervalCount IntervalStep IntervalBand SharpChunk SharpMass IntervalSieve IntervalLower IntervalGap IntervalPower IntervalLive IntervalTable IntervalClock; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.IntervalClock
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.factorial_sum
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.half_card
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.mass
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.factor_pos
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.density_pos
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.density_le
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.loss_ge
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.fraction
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.ratio
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.loss_exp
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.loss_bound
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.total_nonneg
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.total_le
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.start
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.split
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.err_insert
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.split_bound
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.loose
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.block
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.chunks
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.removed
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.thin
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.sharp_sum
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.sharp_mass
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.sharp_loss
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.empty
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.join
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.precise
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.cover
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.lower
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.multiple
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.survivors
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.narrow
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.polynomial
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.gap
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.deep
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.family
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.short
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.numerous
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.charge
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.too_long
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.prime_serial
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 42:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("42 项公理检查通过")
PY
sha256sum tools/e3/IntervalMass.lean tools/e3/IntervalRatio.lean tools/e3/IntervalCount.lean tools/e3/IntervalStep.lean tools/e3/IntervalBand.lean tools/e3/SharpChunk.lean tools/e3/SharpMass.lean tools/e3/IntervalSieve.lean tools/e3/IntervalLower.lean tools/e3/IntervalGap.lean tools/e3/IntervalPower.lean tools/e3/IntervalLive.lean tools/e3/IntervalTable.lean tools/e3/IntervalClock.lean tools/e3/interval.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
