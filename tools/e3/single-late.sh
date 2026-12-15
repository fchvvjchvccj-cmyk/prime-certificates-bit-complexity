#!/usr/bin/env bash
# 输入库须含 R0034 的欧几里得筛、FrameDigest、E3 的 LiveReuse 与 CarrySweep，双轮库须配套 R0035。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/single.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，八个新模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Single*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in SingleProbe SingleRows SingleFamily SingleWord SingleLive SingleLate SingleBill SingleWheel; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.SingleBill
import tools.e3.SingleWheel
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.keep
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.finite
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.preserve
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.caught
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.remaining
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.deadline
#print axioms BitRace.Replay.Composite.SingleLate.Wheel.resolved
#print axioms BitRace.Replay.Composite.SingleLate.plus
#print axioms BitRace.Replay.Composite.SingleLate.minus
#print axioms BitRace.Replay.Composite.SingleLate.noPlus
#print axioms BitRace.Replay.Composite.SingleLate.noMinus
#print axioms BitRace.Replay.Composite.SingleLate.nsFive
#print axioms BitRace.Replay.Composite.SingleLate.nsSeven
#print axioms BitRace.Replay.Composite.SingleLate.Shape.range
#print axioms BitRace.Replay.Composite.SingleLate.Shape.mod5
#print axioms BitRace.Replay.Composite.SingleLate.Shape.left
#print axioms BitRace.Replay.Composite.SingleLate.Shape.right
#print axioms BitRace.Replay.Composite.SingleLate.Shape.middle
#print axioms BitRace.Replay.Composite.SingleLate.Shape.near
#print axioms BitRace.Replay.Composite.SingleLate.Shape.last
#print axioms BitRace.Replay.Composite.SingleLate.Shape.clear
#print axioms BitRace.Replay.Composite.SingleLate.unbounded
#print axioms BitRace.Replay.Composite.SingleLate.Period.pow
#print axioms BitRace.Replay.Composite.SingleLate.Period.res
#print axioms BitRace.Replay.Composite.SingleLate.Period.dv
#print axioms BitRace.Replay.Composite.SingleLate.Period.eight
#print axioms BitRace.Replay.Composite.SingleLate.Period.coprime
#print axioms BitRace.Replay.Composite.SingleLate.Period.large
#print axioms BitRace.Replay.Composite.SingleLate.Period.composite
#print axioms BitRace.Replay.Composite.SingleLate.Period.shape
#print axioms BitRace.Replay.Composite.SingleLate.window
#print axioms BitRace.Replay.Composite.SingleLate.select
#print axioms BitRace.Replay.Composite.SingleLate.escape
#print axioms BitRace.Replay.Composite.SingleLate.live
#print axioms BitRace.Replay.Composite.SingleLate.data
#print axioms BitRace.Replay.Composite.SingleLate.miss
#print axioms BitRace.Replay.Composite.SingleLate.layers
#print axioms BitRace.Replay.Composite.SingleLate.projected
#print axioms BitRace.Replay.Composite.SingleLate.square
#print axioms BitRace.Replay.Composite.SingleLate.family
#print axioms BitRace.Replay.Composite.SingleLate.sizeBound
#print axioms BitRace.Replay.Composite.SingleLate.depthOK
#print axioms BitRace.Replay.Composite.SingleLate.digits
#print axioms BitRace.Replay.Composite.SingleLate.projection
#print axioms BitRace.Replay.Composite.SingleLate.exceeds
#print axioms BitRace.Replay.Composite.SingleLate.no_remaining
#print axioms BitRace.Replay.Composite.SingleLate.obstruction
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 47:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("47 项公理检查通过")
PY
sha256sum tools/e3/SingleProbe.lean tools/e3/SingleRows.lean tools/e3/SingleFamily.lean tools/e3/SingleWord.lean tools/e3/SingleLive.lean tools/e3/SingleLate.lean tools/e3/SingleBill.lean tools/e3/SingleWheel.lean tools/e3/single-late.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
