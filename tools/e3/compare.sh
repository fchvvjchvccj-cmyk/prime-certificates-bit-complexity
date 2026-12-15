#!/usr/bin/env bash
# 在独立目录构建 R0088 的 PrefixOrder 及与本分支一致的 WideGap，传入其绝对库路径。
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/compare.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
ns=BitRace.Replay.Composite
lake "${args[@]}" build "$ns.SquareBudget" > "$out/build.log" 2>&1
tail -1 "$out/build.log"
export LEAN_PATH="$(lake "${args[@]}" env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in SquareTest SquarePass SquareChain SquareLoad SquarePlan SquareBudget; do
    mod="$ns.$name"
    lean "${strict[@]}" "${mod//.//}.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
mkdir -p "$out/lib/tools/e3"
base="$LEAN_PATH"
export LEAN_PATH="$out/lib:${E3_PREFIX:?请指定新版库路径}:$LEAN_PATH"
for name in Request ReachPrefix Zero; do
    mod=tools.e3.$name
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import BitRace.Replay.Composite.SquareBudget
open BitRace.Replay.Composite
#print axioms SquareTest.clock
#print axioms SquareTest.reject
#print axioms SquareTest.exact
#print axioms SquareTest.prime_credit
EOF
LEAN_PATH="$base" lean "${strict[@]}" "$out/Audit.lean" > "$out/square.log" 2>&1
cat > "$out/CheckPrefix.lean" <<'EOF'
import tools.e3.ReachPrefix
import tools.e3.Zero
open BitRace.Replay.Composite
#print axioms Request.family
#print axioms Request.on_composites
#print axioms Request.over_budget
#print axioms Request.low_test
#print axioms BitRace.ShortOrder.Prefix.Zero.final_zero
#print axioms BitRace.ShortOrder.Prefix.Zero.check_eq
EOF
lean "${strict[@]}" "$out/CheckPrefix.lean" > "$out/prefix.log" 2>&1
cat "$out/square.log" "$out/prefix.log" > "$out/audit.log"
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
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
