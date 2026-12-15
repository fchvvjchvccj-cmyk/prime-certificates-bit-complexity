#!/usr/bin/env bash
# 复用 count.sh 的严格编译产物。在联合库中另行构建 SquareBudget 后执行。
set -euo pipefail
cd "$(dirname "$0")/../.."
base=${1:?请指定 count.sh 的输出目录}
sha256sum --quiet -c "$base/SHA256SUMS"
out=$(mktemp -d "$base/stop.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
export LEAN_PATH="$base/lib:${E3_PREFIX:?请指定联合库路径}:$(lake "${args[@]}" env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${strict[@]}" -o "$base/lib/tools/e3/OctaveStop.olean" tools/e3/OctaveStop.lean > "$out/stop.strict" 2>&1
leanchecker -v tools.e3.OctaveStop > "$out/stop.replay" 2>&1
grep -Fx "replaying tools.e3.OctaveStop" "$out/stop.replay"
cat > "$out/Stop.lean" <<'EOF'
import tools.e3.OctaveStop
open BitRace.Replay.Composite
#print axioms Octave.fits
#print axioms Octave.fifth
#print axioms Octave.stopped
#print axioms Octave.exposed
#print axioms Octave.late
EOF
lean "${strict[@]}" "$out/Stop.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 5:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("5 项公理检查通过")
PY
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
