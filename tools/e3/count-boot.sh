#!/usr/bin/env bash
# 仅用于独立的联合库。第二个参数是包含四个协作模块的归档，禁止覆盖已有源码。
set -euo pipefail
cd "$(dirname "$0")/../.."
base=${1:?请指定 count.sh 的输出目录}
sha256sum --quiet -c "$base/SHA256SUMS"
out=$(mktemp -d "$base/boot.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lib=$(realpath "$E3_PREFIX")
export LEAN_PATH="$(realpath "$base/lib"):$lib:$(lake "${args[@]}" env printenv LEAN_PATH)"
mkdir -p "$out/src"
for name in SignedShift SignedBoot SignedTrack SignedCheck; do
    tar -xf "${2:?请指定协作归档}" -C "$out/src" "BitRace/Replay/$name.lean"
done
# 协作端的 Zero 与本分支 tools/e3/Zero 逐字相同。用导入文件消除重名。
echo "import tools.e3.Zero" > "$out/src/BitRace/Replay/Zero.lean"
for name in Zero SignedShift SignedBoot SignedTrack SignedCheck; do
    mod=BitRace.Replay.$name
    (cd "$out/src" && lean "${strict[@]}" -o "$lib/BitRace/Replay/$name.olean" "BitRace/Replay/$name.lean") > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
lean "${strict[@]}" -o "$base/lib/tools/e3/OctaveBoot.olean" tools/e3/OctaveBoot.lean > "$out/boot.strict" 2>&1
leanchecker -v tools.e3.OctaveBoot > "$out/boot.replay" 2>&1
grep -Fx "replaying tools.e3.OctaveBoot" "$out/boot.replay"
cat > "$out/Boot.lean" <<'EOF'
import tools.e3.OctaveBoot
open BitRace.Replay.Composite
#print axioms Octave.fourth
#print axioms Octave.halt
#print axioms Octave.rejected
EOF
lean "${strict[@]}" "$out/Boot.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 3:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("3 项公理检查通过")
PY
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
