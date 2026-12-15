#!/usr/bin/env bash
# 在 R0011 的独立库构建 CompletePrefix、ReuseOrder，运行 live.sh 和 semiprime.sh，并提供主仓第五轮依赖库。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?请提供独立构建库路径}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/cross.XXXXXXXX")
echo "$out"
export LEAN_PATH="$lib:${LEAN_PATH:-}:${E3_CROSS:?请指定第五轮联合依赖路径}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in DensePrime Balanced CrossPair; do
    lean "${strict[@]}" -o "$lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.CrossPair
open BitRace.Replay.Composite.Semiprime
#print axioms prime_mass
#print axioms crowd
#print axioms balanced
#print axioms Balanced.range
#print axioms Balanced.mod12
#print axioms Balanced.unit
#print axioms Balanced.rate
#print axioms Balanced.window
#print axioms balanced_family
#print axioms second
#print axioms both
#print axioms Both.six
#print axioms Both.live
#print axioms Both.miss
#print axioms Both.joint
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 15:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("15 项公理检查通过")
PY
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
