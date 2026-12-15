#!/usr/bin/env bash
# 先运行 live.sh，再传入主仓 R0023 四个 Lucas 源文件所在目录。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?请提供独立构建库路径}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/lucas.XXXXXXXX")
echo "$out"
out=$(realpath "$out")
src=$(realpath "${2:?请提供主仓 Lucas 源码路径}")
mkdir -p "$out/lib"
export LEAN_PATH="$out/lib:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in LucasFusion LucasFlex LucasGap LucasBarrier; do
    (cd "$src" && lean "${strict[@]}" -o "$out/lib/$name.olean" "$name.lean") > "$out/$name.strict" 2>&1
    leanchecker -v "$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $name" "$out/$name.replay"
done
test -f "$lib/tools/e3/LiftReuse.olean"
lean "${strict[@]}" -o "$lib/tools/e3/LucasLink.olean" tools/e3/LucasLink.lean > "$out/LucasLink.strict" 2>&1
leanchecker -v tools.e3.LucasLink > "$out/LucasLink.replay" 2>&1
grep -Fx "replaying tools.e3.LucasLink" "$out/LucasLink.replay"
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.LucasLink
open BitRace.Replay.Composite.LucasLink
#print axioms six
#print axioms shortPrefix
#print axioms same
#print axioms linked
#print axioms direct
#print axioms shifted
#print axioms gap
#print axioms shifted_bill
#print axioms fallback
#print axioms actual
#print axioms separation
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 11:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("11 项公理检查通过")
PY
sha256sum tools/e3/LucasLink.lean tools/e3/lucas-link.sh "$src"/Lucas{Fusion,Flex,Gap,Barrier}.lean "$out"/lib/*.olean "$lib"/tools/e3/LucasLink.olean "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
