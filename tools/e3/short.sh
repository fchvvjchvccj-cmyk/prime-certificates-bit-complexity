#!/usr/bin/env bash
# 短字前缀的独立核验。可选的 E3_OVERLAY 指向交叉核验用的只读编译视图。
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/short.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
ns=BitRace.Replay.Composite
lake "${args[@]}" build "$ns.Prefix" "$ns.Repunit" > "$out/build.log" 2>&1
tail -1 "$out/build.log"
export LEAN_PATH="$(lake "${args[@]}" env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in ShortWord Twelve JointPath Alternating Repunit Prefix; do
    mod="$ns.$name"
    lean "${strict[@]}" "${mod//.//}.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import BitRace.Replay.Composite.Prefix
import BitRace.Replay.Composite.Repunit
#print axioms BitRace.Replay.Composite.ShortWord.fits
#print axioms BitRace.Replay.Composite.ShortWord.square_excluded
#print axioms BitRace.Replay.Composite.ShortWord.cubes
#print axioms BitRace.Replay.Composite.ShortWord.Cube.order
#print axioms BitRace.Replay.Composite.ShortWord.Cube.facts
#print axioms BitRace.Replay.Composite.ShortWord.twelve
#print axioms BitRace.Replay.Composite.ShortWord.short_main
#print axioms BitRace.Replay.Composite.ShortWord.key_bound
#print axioms BitRace.Replay.Composite.ShortWord.nonsquare
#print axioms BitRace.Replay.Composite.ShortWord.together_high
#print axioms BitRace.Replay.Composite.ShortWord.longest_pass
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.small
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.runs
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.credit
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.live
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.reject
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.cut
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.fast
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.lost
#print axioms BitRace.Replay.Composite.ShortWord.Prefix.rescued
#print axioms BitRace.Replay.Composite.Alternating.composite
#print axioms BitRace.Replay.Composite.Alternating.catches
#print axioms BitRace.Replay.Composite.Alternating.power
#print axioms BitRace.Replay.Composite.Alternating.avoid
#print axioms BitRace.Replay.Composite.Alternating.escapes
#print axioms BitRace.Replay.Composite.Alternating.fast
#print axioms BitRace.Replay.Composite.Alternating.boundary
#print axioms BitRace.Replay.Composite.Alternating.dyadic_fast
EOF
lean "$out/Audit.lean" > "$out/core.log" 2>&1
logs=("$out/core.log")
count=28
if [[ -n ${E3_OVERLAY:-} ]]; then
    mkdir -p "$out/obj/tools/e3"
    export LEAN_PATH="$out/obj:$E3_OVERLAY:$LEAN_PATH"
    for name in StripPath SlackPath SharedPath LastWord; do
        mod=tools.e3.$name
        lean "${strict[@]}" -o "$out/obj/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.log" 2>&1
        leanchecker -v "$mod" > "$out/$name.replay" 2>&1
        grep -Fx "replaying $mod" "$out/$name.replay"
        logs+=("$out/$name.log")
    done
    count=$((count+13))
fi
python3 -IB - "$count" "${logs[@]}" <<'PY'
import re
import sys
from pathlib import Path

log = "\n".join(Path(f).read_text(encoding="utf8") for f in sys.argv[2:])
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != int(sys.argv[1]):
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print(sys.argv[1], "项公理检查通过")
PY
sha256sum "$out"/*.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
