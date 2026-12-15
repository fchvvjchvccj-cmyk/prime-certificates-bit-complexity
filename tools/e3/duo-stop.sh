#!/usr/bin/env bash
# 从 DeepWord 起复验，额外依赖 R0072 的 RaceDuoCounts 及其前置模块。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/duo.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Deep*.olean|Duo*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in DeepWord DeepFamily DeepLive DeepExtract DeepGate DeepRoute DeepClock DeepPeriodic DuoShort DuoScale DuoGap DuoLive DuoFamily DuoRaw DuoMarked DuoRounds DuoTravel DuoClock DuoDensityLimit DuoBases; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.DuoBases
#print axioms BitRace.Replay.Composite.DuoStop.small_base
#print axioms BitRace.Replay.Composite.DuoStop.split_failure
#print axioms BitRace.Replay.Composite.DuoStop.total_bill
#print axioms BitRace.Replay.Composite.DuoStop.simultaneous
#print axioms BitRace.Replay.Composite.DeepHalf.periodic
#print axioms BitRace.Replay.Composite.DeepHalf.same_slot
#print axioms BitRace.Replay.Composite.DeepHalf.same_target
#print axioms BitRace.Replay.Composite.DeepHalf.pair
#print axioms BitRace.Replay.Composite.DeepHalf.constructWith
#print axioms BitRace.Replay.Composite.DeepHalf.construct
#print axioms BitRace.Replay.Composite.DeepHalf.Trap.reduce
#print axioms BitRace.Replay.Composite.DeepHalf.Trap.choose
#print axioms BitRace.Replay.Composite.DeepHalf.Trap.live
#print axioms BitRace.Replay.Composite.DeepHalf.family
#print axioms BitRace.Replay.Composite.DeepHalf.Trap.large
#print axioms BitRace.Replay.Composite.DeepHalf.count_exact
#print axioms BitRace.Replay.Composite.DeepHalf.prior
#print axioms BitRace.Replay.Composite.DeepHalf.Trap.fit
#print axioms BitRace.Replay.Composite.DeepHalf.stages
#print axioms BitRace.Replay.Composite.DeepHalf.charge
#print axioms BitRace.Replay.Composite.DeepHalf.pick
#print axioms BitRace.Replay.Composite.DeepHalf.selected
#print axioms BitRace.Replay.Composite.DeepHalf.actual
#print axioms BitRace.Replay.Composite.DeepHalf.enters
#print axioms BitRace.Replay.Composite.DeepHalf.rejects
#print axioms BitRace.Replay.Composite.DeepHalf.run
#print axioms BitRace.Replay.Composite.DeepHalf.Route.exact
#print axioms BitRace.Replay.Composite.DeepHalf.path_time
#print axioms BitRace.Replay.Composite.DeepHalf.upfront
#print axioms BitRace.Replay.Composite.DeepHalf.prices
#print axioms BitRace.Replay.Composite.DeepHalf.clock
#print axioms BitRace.Replay.Composite.DeepHalf.obstruction
#print axioms BitRace.Replay.Composite.DeepHalf.unbounded
#print axioms BitRace.Replay.Composite.DuoStop.constant
#print axioms BitRace.Replay.Composite.DuoStop.nonzero
#print axioms BitRace.Replay.Composite.DuoStop.preserves
#print axioms BitRace.Replay.Composite.DuoStop.size_window
#print axioms BitRace.Replay.Composite.DuoStop.coefficient
#print axioms BitRace.Replay.Composite.DuoStop.solve
#print axioms BitRace.Replay.Composite.DuoStop.target_residue
#print axioms BitRace.Replay.Composite.DuoStop.gap
#print axioms BitRace.Replay.Composite.DuoStop.one_narrow
#print axioms BitRace.Replay.Composite.DuoStop.distinct
#print axioms BitRace.Replay.Composite.DuoStop.Prepared.choose
#print axioms BitRace.Replay.Composite.DuoStop.Prepared.live
#print axioms BitRace.Replay.Composite.DuoStop.zero_iff
#print axioms BitRace.Replay.Composite.DuoStop.integer
#print axioms BitRace.Replay.Composite.DuoStop.rejected
#print axioms BitRace.Replay.Composite.DuoStop.family
#print axioms BitRace.Replay.Composite.DuoStop.selected
#print axioms BitRace.Replay.Composite.DuoStop.scale_symbol
#print axioms BitRace.Replay.Composite.DuoStop.raw_eq
#print axioms BitRace.Replay.Composite.DuoStop.shifted
#print axioms BitRace.Replay.Composite.DuoStop.signs
#print axioms BitRace.Replay.Composite.DuoStop.agree
#print axioms BitRace.Replay.Composite.DuoStop.screen_eq
#print axioms BitRace.Replay.Composite.DuoStop.exact_word
#print axioms BitRace.Replay.Composite.DuoStop.cop
#print axioms BitRace.Replay.Composite.DuoStop.marked
#print axioms BitRace.Replay.Composite.DuoStop.short
#print axioms BitRace.Replay.Composite.DuoStop.old_failures
#print axioms BitRace.Replay.Composite.DuoStop.fuel
#print axioms BitRace.Replay.Composite.DuoStop.progress
#print axioms BitRace.Replay.Composite.DuoStop.many
#print axioms BitRace.Replay.Composite.DuoStop.Segment.height
#print axioms BitRace.Replay.Composite.DuoStop.Segment.join
#print axioms BitRace.Replay.Composite.DuoStop.Crossings.cost
#print axioms BitRace.Replay.Composite.DuoStop.cost
#print axioms BitRace.Replay.Composite.DuoStop.too_many
#print axioms BitRace.Replay.Composite.DuoStop.limit
#print axioms BitRace.Replay.Composite.DuoStop.no_full_scan
#print axioms BitRace.Replay.Composite.DuoStop.Density.difference
#print axioms BitRace.Replay.Composite.DuoStop.Density.recover
#print axioms BitRace.Replay.Composite.DuoStop.Density.words
#print axioms BitRace.Replay.Composite.DuoStop.Density.small
#print axioms BitRace.Replay.Composite.DuoStop.Density.reached
#print axioms BitRace.Replay.Composite.DuoStop.Density.pairs
#print axioms BitRace.Replay.Composite.DuoStop.Density.sparse
#print axioms BitRace.Replay.Composite.DuoStop.Density.threshold
#print axioms BitRace.Replay.Composite.DuoStop.Density.job
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 80:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("80 项公理检查通过")
PY
sha256sum tools/e3/DeepWord.lean tools/e3/DeepFamily.lean tools/e3/DeepLive.lean tools/e3/DeepExtract.lean tools/e3/DeepGate.lean tools/e3/DeepRoute.lean tools/e3/DeepClock.lean tools/e3/DeepPeriodic.lean tools/e3/DuoShort.lean tools/e3/DuoScale.lean tools/e3/DuoGap.lean tools/e3/DuoLive.lean tools/e3/DuoFamily.lean tools/e3/DuoRaw.lean tools/e3/DuoMarked.lean tools/e3/DuoRounds.lean tools/e3/DuoTravel.lean tools/e3/DuoClock.lean tools/e3/DuoDensityLimit.lean tools/e3/DuoBases.lean tools/e3/duo-stop.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
