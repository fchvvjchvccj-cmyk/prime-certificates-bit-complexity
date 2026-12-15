#!/usr/bin/env bash
# 复验任意固定补筛模数下的无界合数族。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/beyond.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Beyond*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in BeyondSeed BeyondWheel BeyondPass BeyondRun; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.BeyondRun
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.large
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.sum
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.growth
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.base_lift
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.product
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.once
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.total
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.raw_eq
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.bits
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.odd_rep
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.factor
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.evade
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.composite
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.clean
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.avoids_length
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.pretend
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.mimic
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.misses
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.digits
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.visits
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.run_tail
#print axioms BitRace.Replay.Composite.ShapeTest.Beyond.family
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 22:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("22 项公理检查通过")
PY
sha256sum tools/e3/BeyondSeed.lean tools/e3/BeyondWheel.lean tools/e3/BeyondPass.lean tools/e3/BeyondRun.lean tools/e3/beyond.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
