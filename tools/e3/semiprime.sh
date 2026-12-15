#!/usr/bin/env bash
# 在 R0011 的独立库构建 CompletePrefix、ReuseOrder，并运行 live.sh 后使用。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?请提供独立构建库路径}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/semiprime.XXXXXXXX")
echo "$out"
export LEAN_PATH="$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in Semiprime SemiprimeRate LargeFactor SemiprimeBill MoreScreens; do
    lean "${strict[@]}" -o "$lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.MoreScreens
open BitRace.Replay.Composite.Semiprime
#print axioms family
#print axioms Pair.reduce
#print axioms Pair.late
#print axioms Late.calls
#print axioms words_card
#print axioms mem_words
#print axioms rare
#print axioms density
#print axioms abundant
#print axioms force
#print axioms Side.twelve
#print axioms Side.absolute
#print axioms Pair.period
#print axioms Pair.all_live
#print axioms Pair.exact
#print axioms Pair.first
#print axioms split_length
#print axioms short_length
#print axioms Span.slope
#print axioms Span.frozen
#print axioms charged
#print axioms fast_cap
#print axioms wheel
#print axioms Pair.few_nonunits
#print axioms Pair.sharp
#print axioms Pair.screens
#print axioms Pair.survives
#print axioms robust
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
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
