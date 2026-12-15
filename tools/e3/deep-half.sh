#!/usr/bin/env bash
# 依赖含上一轮 E3、HalfBill 和 OctantGate，双轮平方库配套 R0035。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/half.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，八个新模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Deep*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in DeepWord DeepFamily DeepLive DeepExtract DeepGate DeepRoute DeepClock DeepPeriodic; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.DeepPeriodic
#print axioms BitRace.Replay.Composite.DeepHalf.same_slot
#print axioms BitRace.Replay.Composite.DeepHalf.same_target
#print axioms BitRace.Replay.Composite.DeepHalf.periodic
#print axioms BitRace.Replay.Composite.DeepHalf.pair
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
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 28:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("28 项公理检查通过")
PY
sha256sum tools/e3/DeepWord.lean tools/e3/DeepFamily.lean tools/e3/DeepLive.lean tools/e3/DeepExtract.lean tools/e3/DeepGate.lean tools/e3/DeepRoute.lean tools/e3/DeepClock.lean tools/e3/DeepPeriodic.lean tools/e3/deep-half.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
