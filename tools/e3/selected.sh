#!/usr/bin/env bash
# 对接 0874438 的 HalfTrial。先严格复验两个外部入口，再验证三个 E3 模块。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/selected.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in SelectedLate.olean|ShortWitness.olean|ShortRoute.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for dep in OctantLink HalfTrial; do
    lean "${strict[@]}" -o "$lib/BitRace/Replay/$dep.olean" "BitRace/Replay/$dep.lean" > "$out/$dep.strict" 2>&1
    leanchecker -v "BitRace.Replay.$dep" > "$out/$dep.replay" 2>&1
    grep -Fx "replaying BitRace.Replay.$dep" "$out/$dep.replay"
done
for name in SelectedLate ShortWitness ShortRoute; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.ShortRoute
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.same_word
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.selected_run
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.selected_over
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.candidates
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.word
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.short_route
#print axioms BitRace.Replay.Composite.DuoStop.Growing.Interval.joint
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 7:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("7 项公理检查通过")
PY
sha256sum tools/e3/SelectedLate.lean tools/e3/ShortWitness.lean tools/e3/ShortRoute.lean tools/e3/selected.sh BitRace/Replay/{OctantLink,HalfTrial}.lean "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
