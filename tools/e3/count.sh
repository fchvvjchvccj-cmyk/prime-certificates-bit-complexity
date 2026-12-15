#!/usr/bin/env bash
# 在独立目录构建 R0088 的 PrefixOrder、Barriers 及本分支的 CountPlan，传入其绝对库路径。
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/count.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
ns=BitRace.Replay.Composite
lake "${args[@]}" build "$ns.CountPlan" > "$out/build.log" 2>&1
tail -1 "$out/build.log"
export LEAN_PATH="$(lake "${args[@]}" env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in CountGap CountTracks CountInput CountSeries CountPass CountPlan; do
    mod="$ns.$name"
    lean "${strict[@]}" "${mod//.//}.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
mkdir -p "$out/lib/tools/e3"
base="$LEAN_PATH"
export LEAN_PATH="$out/lib:${E3_PREFIX:?请指定新版库路径}:$LEAN_PATH"
for name in Request ReachPrefix Zero Thirty LucasPath OddLucas WordGate Octave; do
    mod=tools.e3.$name
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import BitRace.Replay.Composite.CountPlan
open BitRace.Replay.Composite
#print axioms CountGap.swapped
#print axioms CountGap.count
#print axioms CountGap.recover
#print axioms CountGap.sound
#print axioms CountGap.catches
#print axioms CountGap.scans
#print axioms CountGap.pass
#print axioms CountGap.automatic
#print axioms CountGap.charged
#print axioms CountGap.short
#print axioms CountGap.safe
#print axioms CountGap.clock
#print axioms CountGap.reject_all
#print axioms CountGap.prime_credit
#print axioms CountGap.rescued
EOF
LEAN_PATH="$base" lean "${strict[@]}" "$out/Audit.lean" > "$out/gap.log" 2>&1
cat > "$out/CheckPrefix.lean" <<'EOF'
import tools.e3.Octave
open BitRace.Replay.Composite
#print axioms Octave.family
#print axioms Octave.high
#print axioms Octave.sizes
#print axioms Octave.interval
#print axioms Octave.word
#print axioms Octave.no_top
#print axioms Octave.missed
#print axioms Octave.squared
#print axioms Octave.powers
#print axioms Octave.root
#print axioms Octave.decline
#print axioms Octave.drop
#print axioms Octave.cap
#print axioms Octave.index
#print axioms Octave.covered
#print axioms Octave.slow
#print axioms Octave.direct
#print axioms Octave.barrier
EOF
lean "${strict[@]}" "$out/CheckPrefix.lean" > "$out/prefix.log" 2>&1
cat "$out/gap.log" "$out/prefix.log" > "$out/audit.log"
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 33:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("33 项公理检查通过")
PY
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
