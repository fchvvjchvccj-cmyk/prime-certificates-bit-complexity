#!/usr/bin/env bash
# 接续已重放的 DeepHalf 与 DuoStop，复验六个增长试除表模块。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/growing.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Grow*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in GrowGap GrowCRT GrowTrap GrowBound GrowLive GrowClock; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.GrowClock
#print axioms BitRace.Replay.Composite.DuoStop.Growing.elementary
#print axioms BitRace.Replay.Composite.DuoStop.Growing.avoid
#print axioms BitRace.Replay.Composite.DuoStop.Growing.seed
#print axioms BitRace.Replay.Composite.DuoStop.Growing.initial
#print axioms BitRace.Replay.Composite.DuoStop.Growing.First.skip
#print axioms BitRace.Replay.Composite.DuoStop.Growing.grow
#print axioms BitRace.Replay.Composite.DuoStop.Growing.use_bound
#print axioms BitRace.Replay.Composite.DuoStop.Growing.digits
#print axioms BitRace.Replay.Composite.DuoStop.Growing.linear
#print axioms BitRace.Replay.Composite.DuoStop.Growing.exponential
#print axioms BitRace.Replay.Composite.DuoStop.Growing.stress
#print axioms BitRace.Replay.Composite.DuoStop.Growing.unconditional
#print axioms BitRace.Replay.Composite.DuoStop.Growing.jacobsthal
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Stress.chosen
#print axioms BitRace.Replay.Composite.DuoStop.Growing.enough
#print axioms BitRace.Replay.Composite.DuoStop.Growing.serial
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Stress.post
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 17:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("17 项公理检查通过")
PY
sha256sum tools/e3/GrowGap.lean tools/e3/GrowCRT.lean tools/e3/GrowTrap.lean tools/e3/GrowBound.lean tools/e3/GrowLive.lean tools/e3/GrowClock.lean tools/e3/growing.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
