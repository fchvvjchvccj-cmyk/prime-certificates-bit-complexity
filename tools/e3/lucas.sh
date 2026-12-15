#!/usr/bin/env bash
# 在独立目录构建 R0088 的 PrefixOrder、Barriers 及本分支的 GapPlan，传入其绝对库路径。
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/lucas.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
ns=BitRace.Replay.Composite
lake "${args[@]}" build "$ns.GapPlan" > "$out/build.log" 2>&1
tail -1 "$out/build.log"
export LEAN_PATH="$(lake "${args[@]}" env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in GapCheck GapPass GapPlan; do
    mod="$ns.$name"
    lean "${strict[@]}" "${mod//.//}.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
mkdir -p "$out/lib/tools/e3"
base="$LEAN_PATH"
export LEAN_PATH="$out/lib:${E3_PREFIX:?请指定新版库路径}:$LEAN_PATH"
for name in Request ReachPrefix Zero Thirty LucasPath OddLucas WordGate; do
    mod=tools.e3.$name
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import BitRace.Replay.Composite.GapPlan
open BitRace.Replay.Composite
#print axioms GapCheck.sound
#print axioms GapCheck.catches
#print axioms GapCheck.pass
#print axioms GapCheck.automatic
#print axioms GapCheck.safe
#print axioms GapCheck.clock
#print axioms GapCheck.reject
#print axioms GapCheck.prime_credit
#print axioms GapCheck.rescued
EOF
LEAN_PATH="$base" lean "${strict[@]}" "$out/Audit.lean" > "$out/gap.log" 2>&1
cat > "$out/CheckPrefix.lean" <<'EOF'
import tools.e3.WordGate
open BitRace.Replay.Composite
#print axioms Thirty.split_bound
#print axioms Thirty.factor_cap
#print axioms Thirty.index_general
#print axioms Thirty.index_bound
#print axioms Thirty.cost
#print axioms Thirty.covered
#print axioms Thirty.slow
#print axioms Thirty.family
#print axioms Thirty.barrier
#print axioms Thirty.swapped
#print axioms Thirty.odd_index
#print axioms Thirty.odd_family
#print axioms Thirty.exposed
#print axioms WordGate.small
#print axioms WordGate.order_small
#print axioms WordGate.check_eq
#print axioms WordGate.matches_rep
#print axioms WordGate.quotient_index
#print axioms WordGate.quotient_slow
EOF
lean "${strict[@]}" "$out/CheckPrefix.lean" > "$out/prefix.log" 2>&1
cat "$out/gap.log" "$out/prefix.log" > "$out/audit.log"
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
