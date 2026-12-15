#!/usr/bin/env bash
# 传入 R0011 的独立构建目录。只写入该构建库中新模块的编译产物。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?请提供独立构建库路径}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/live.XXXXXXXX")
echo "$out"
export LEAN_PATH="$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in MarkedCRT LiveReuse LiveUnits LiftReuse; do
    lean "${strict[@]}" -o "$lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.LiveUnits
import tools.e3.LiftReuse
open BitRace.Replay.Composite
#print axioms MarkedCRT.choose
#print axioms MarkedCRT.escapes
#print axioms MarkedCRT.nonunit
#print axioms LiveReuse.reach
#print axioms LiveReuse.trace
#print axioms LiveReuse.budget
#print axioms LiveReuse.octave
#print axioms LiveReuse.spaced
#print axioms LiveReuse.half
#print axioms LiveReuse.incompatible
#print axioms LiveReuse.composite
#print axioms LiveReuse.unbounded
#print axioms LiveReuse.ready
#print axioms LiveReuse.by_factor
#print axioms LiveReuse.units
#print axioms LiftReuse.negative
#print axioms LiftReuse.exact_cube
#print axioms LiftReuse.recover
#print axioms LiftReuse.report
#print axioms LiftReuse.on_frame
#print axioms LiftReuse.failed
#print axioms LiftReuse.budget
#print axioms LiftReuse.cube
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 23:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("23 项公理检查通过")
PY
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
