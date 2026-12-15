#!/usr/bin/env bash
# 使用 R0021 的独立库与已重放的 E3 依赖，另装入 SignedBoot、LucasSweep 和 LucasWatch。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?请提供独立构建库路径}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/carry.XXXXXXXX")
echo "$out"
export LEAN_PATH="$(realpath "${2:?请指定 Lucas 库}"):$lib:${LEAN_PATH:-}:${E3_STRIP:?请指定第七轮库}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in CarryTrap CarryGate CarryEscape CarrySweep CarryStrip CarryUnit CarryWatch CarryClean; do
    lean "${strict[@]}" -o "$lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.CarryClean
#print axioms BitRace.Replay.Composite.CarryTrap.bits
#print axioms BitRace.Replay.Composite.CarryTrap.odd
#print axioms BitRace.Replay.Composite.CarryTrap.reduce
#print axioms BitRace.Replay.Composite.CarryTrap.factor
#print axioms BitRace.Replay.Composite.CarryTrap.wheel
#print axioms BitRace.Replay.Composite.CarryTrap.exact_order
#print axioms BitRace.Replay.Composite.CarryTrap.fail
#print axioms BitRace.Replay.Composite.CarryTrap.actual
#print axioms BitRace.Replay.Composite.CarryTrap.bounds
#print axioms BitRace.Replay.Composite.CarryTrap.full
#print axioms BitRace.Replay.Composite.CarryTrap.last
#print axioms BitRace.Replay.Composite.CarryTrap.family
#print axioms BitRace.Replay.Composite.CarryTrap.split
#print axioms BitRace.Replay.Composite.CarryTrap.first
#print axioms BitRace.Replay.Composite.CarryTrap.second
#print axioms BitRace.Replay.Composite.CarryTrap.safe
#print axioms BitRace.Replay.Composite.CarryTrap.caught
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.shape
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.size
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.odd
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.bypass
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.period
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.extend
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.seed
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.window
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.runs_out
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.family
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.unique
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.one
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.observed
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.too_many
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.join
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.observed_over
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.batch_over
#print axioms BitRace.Replay.Composite.CarryTrap.Clock.late
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.two_rows
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.strip_miss
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.joint
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.Unit.raw
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.Unit.divisor
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.Unit.unit
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.Unit.residue
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.Unit.actual
#print axioms BitRace.Replay.Composite.CarryTrap.Escape.Unit.family
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.final_check
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.miss
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.entire
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.drop
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.final_height
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.fused
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.joint
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.count_eq
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.cost_both
#print axioms BitRace.Replay.Composite.CarryTrap.Watch.clean_over
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 54:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("54 项公理检查通过")
PY
python3 -IB tools/e3/carry_checks.py > "$out/carry.log"
python3 -IB tools/e3/single_checks.py > "$out/single.log"
sha256sum tools/e3/CarryTrap.lean tools/e3/CarryGate.lean tools/e3/CarryEscape.lean tools/e3/CarrySweep.lean tools/e3/CarryStrip.lean tools/e3/CarryUnit.lean tools/e3/CarryWatch.lean tools/e3/carry_checks.py tools/e3/single_checks.py tools/e3/carry-check.sh tools/e3/CarryClean.lean "$lib"/tools/e3/Carry*.olean "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
