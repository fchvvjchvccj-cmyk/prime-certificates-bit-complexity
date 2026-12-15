#!/usr/bin/env bash
# 依赖已核验的 ShapeJoint。重编译模 19 选择器及完整双路入口。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/extra.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Extra*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in ExtraTriple ExtraRead ExtraGate ExtraSystem ExtraFrozen; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.ExtraFrozen
#print axioms BitRace.Replay.Composite.ShapeTest.force_run
#print axioms BitRace.Replay.Composite.ShapeTest.same_gaps
#print axioms BitRace.Replay.Composite.ShapeTest.size_two
#print axioms BitRace.Replay.Composite.ShapeTest.forced_path
#print axioms BitRace.Replay.Composite.ShapeTest.checked
#print axioms BitRace.Replay.Composite.ShapeTest.register
#print axioms BitRace.Replay.Composite.ShapeTest.meter_eq
#print axioms BitRace.Replay.Composite.ShapeTest.transmit
#print axioms BitRace.Replay.Composite.ShapeTest.carryPlus
#print axioms BitRace.Replay.Composite.ShapeTest.carryPlus_odd
#print axioms BitRace.Replay.Composite.ShapeTest.condition
#print axioms BitRace.Replay.Composite.ShapeTest.sound_equal
#print axioms BitRace.Replay.Composite.ShapeTest.left_runs
#print axioms BitRace.Replay.Composite.ShapeTest.right_runs
#print axioms BitRace.Replay.Composite.ShapeTest.extra_sound
#print axioms BitRace.Replay.Composite.ShapeTest.catches
#print axioms BitRace.Replay.Composite.ShapeTest.tail_runs
#print axioms BitRace.Replay.Composite.ShapeTest.augmented_runs
#print axioms BitRace.Replay.Composite.ShapeTest.patch_insert_guard
#print axioms BitRace.Replay.Composite.ShapeTest.patch_fixed_table
#print axioms BitRace.Replay.Composite.ShapeTest.patch_fallback
#print axioms BitRace.Replay.Composite.ShapeTest.patch_unchanged
#print axioms BitRace.Replay.Composite.ShapeTest.patch_refuses
#print axioms BitRace.Replay.Composite.ShapeTest.patch_valid_of_miss
#print axioms BitRace.Replay.Composite.ShapeTest.patch_charge
#print axioms BitRace.Replay.Composite.ShapeTest.patch_compiled
#print axioms BitRace.Replay.Composite.ShapeTest.resolved
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 27:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("27 项公理检查通过")
PY
sha256sum tools/e3/ExtraTriple.lean tools/e3/ExtraRead.lean tools/e3/ExtraGate.lean tools/e3/ExtraSystem.lean tools/e3/ExtraFrozen.lean tools/e3/extra.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
