#!/usr/bin/env bash
# R0021 构建 FixedFraction，继承上一阶段已重放的依赖，第二参数是 Lucas 的库。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?请提供独立构建库路径}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/ready.XXXXXXXX")
echo "$out"
export LEAN_PATH="$(realpath "${2:?请指定 Lucas 库}"):$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in SemiprimeBill Balanced LucasLink ReadyProfile; do
    lean "${strict[@]}" -o "$lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.ReadyProfile
open BitRace.Replay.Composite.ReadyProfile
#print axioms cost
#print axioms frame
#print axioms exact_limit
#print axioms budget
#print axioms cap
#print axioms paid
#print axioms ledger
#print axioms intersect
#print axioms passing
#print axioms obstruction
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 10:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("10 项公理检查通过")
PY
sha256sum tools/e3/ReadyProfile.lean tools/e3/ready-profile.sh "$lib/tools/e3/ReadyProfile.olean" "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
