#!/usr/bin/env bash
# 依赖已核验的 StrideFrozen。重编译增强筛、读入预判和三项合数族。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/shape.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Shape*.olean|Extra*.olean|Beyond*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in ShapePrime ShapeDigit ShapeMode ShapeSpec ShapePlan ShapeRuns ShapePreview ShapeTwo ShapeRead ShapeFront ShapeFrozen ShapeTriple ShapeRough ShapeEscape ShapeJoint; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.ShapeJoint
#print axioms BitRace.Replay.Composite.ShapeTest.order_bound
#print axioms BitRace.Replay.Composite.ShapeTest.scaled_words
#print axioms BitRace.Replay.Composite.ShapeTest.restriction
#print axioms BitRace.Replay.Composite.ShapeTest.necessary
#print axioms BitRace.Replay.Composite.ShapeTest.split
#print axioms BitRace.Replay.Composite.ShapeTest.final_power
#print axioms BitRace.Replay.Composite.ShapeTest.orbit_ok
#print axioms BitRace.Replay.Composite.ShapeTest.possible
#print axioms BitRace.Replay.Composite.ShapeTest.single
#print axioms BitRace.Replay.Composite.ShapeTest.normalize
#print axioms BitRace.Replay.Composite.ShapeTest.terminal
#print axioms BitRace.Replay.Composite.ShapeTest.continue_mode
#print axioms BitRace.Replay.Composite.ShapeTest.expand
#print axioms BitRace.Replay.Composite.ShapeTest.extra_stop
#print axioms BitRace.Replay.Composite.ShapeTest.extra_next
#print axioms BitRace.Replay.Composite.ShapeTest.combined
#print axioms BitRace.Replay.Composite.ShapeTest.find_path
#print axioms BitRace.Replay.Composite.ShapeTest.exact_iff
#print axioms BitRace.Replay.Composite.ShapeTest.sound_hit
#print axioms BitRace.Replay.Composite.ShapeTest.preserves
#print axioms BitRace.Replay.Composite.ShapeTest.pair_iff
#print axioms BitRace.Replay.Composite.ShapeTest.engine_connected
#print axioms BitRace.Replay.Composite.ShapeTest.continue_engine
#print axioms BitRace.Replay.Composite.ShapeTest.execute_path
#print axioms BitRace.Replay.Composite.ShapeTest.attach_finite
#print axioms BitRace.Replay.Composite.ShapeTest.attached
#print axioms BitRace.Replay.Composite.ShapeTest.fold_eq
#print axioms BitRace.Replay.Composite.ShapeTest.shortcut
#print axioms BitRace.Replay.Composite.ShapeTest.slow_iff
#print axioms BitRace.Replay.Composite.ShapeTest.profile
#print axioms BitRace.Replay.Composite.ShapeTest.summary_raw
#print axioms BitRace.Replay.Composite.ShapeTest.forced_hit
#print axioms BitRace.Replay.Composite.ShapeTest.quick_pair
#print axioms BitRace.Replay.Composite.ShapeTest.schedule
#print axioms BitRace.Replay.Composite.ShapeTest.delivered
#print axioms BitRace.Replay.Composite.ShapeTest.stream
#print axioms BitRace.Replay.Composite.ShapeTest.stream_odd
#print axioms BitRace.Replay.Composite.ShapeTest.skip
#print axioms BitRace.Replay.Composite.ShapeTest.launch
#print axioms BitRace.Replay.Composite.ShapeTest.launch_tail
#print axioms BitRace.Replay.Composite.ShapeTest.insert_guard
#print axioms BitRace.Replay.Composite.ShapeTest.fixed_table
#print axioms BitRace.Replay.Composite.ShapeTest.copy_ticks
#print axioms BitRace.Replay.Composite.ShapeTest.fallback
#print axioms BitRace.Replay.Composite.ShapeTest.unchanged
#print axioms BitRace.Replay.Composite.ShapeTest.bounded
#print axioms BitRace.Replay.Composite.ShapeTest.refuses
#print axioms BitRace.Replay.Composite.ShapeTest.valid_of_miss
#print axioms BitRace.Replay.Composite.ShapeTest.charge
#print axioms BitRace.Replay.Composite.ShapeTest.compiled
#print axioms BitRace.Replay.Composite.ShapeTest.direct
#print axioms BitRace.Replay.Composite.ShapeTest.pair_clock
#print axioms BitRace.Replay.Composite.ShapeTest.room
#print axioms BitRace.Replay.Composite.ShapeTest.expands
#print axioms BitRace.Replay.Composite.ShapeTest.triple_odd
#print axioms BitRace.Replay.Composite.ShapeTest.triple_size
#print axioms BitRace.Replay.Composite.ShapeTest.triple_comp
#print axioms BitRace.Replay.Composite.ShapeTest.lift_three
#print axioms BitRace.Replay.Composite.ShapeTest.period
#print axioms BitRace.Replay.Composite.ShapeTest.passes
#print axioms BitRace.Replay.Composite.ShapeTest.rough
#print axioms BitRace.Replay.Composite.ShapeTest.avoids
#print axioms BitRace.Replay.Composite.ShapeTest.pretends
#print axioms BitRace.Replay.Composite.ShapeTest.camo
#print axioms BitRace.Replay.Composite.ShapeTest.raw_triple
#print axioms BitRace.Replay.Composite.ShapeTest.escapes_test
#print axioms BitRace.Replay.Composite.ShapeTest.visits
#print axioms BitRace.Replay.Composite.ShapeTest.words
#print axioms BitRace.Replay.Composite.ShapeTest.bound_all
#print axioms BitRace.Replay.Composite.ShapeTest.survivor
#print axioms BitRace.Replay.Composite.ShapeTest.plain
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 71:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("71 项公理检查通过")
PY
sha256sum tools/e3/ShapePrime.lean tools/e3/ShapeDigit.lean tools/e3/ShapeMode.lean tools/e3/ShapeSpec.lean tools/e3/ShapePlan.lean tools/e3/ShapeRuns.lean tools/e3/ShapePreview.lean tools/e3/ShapeTwo.lean tools/e3/ShapeRead.lean tools/e3/ShapeFront.lean tools/e3/ShapeFrozen.lean tools/e3/ShapeTriple.lean tools/e3/ShapeRough.lean tools/e3/ShapeEscape.lean tools/e3/ShapeJoint.lean tools/e3/shape.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
