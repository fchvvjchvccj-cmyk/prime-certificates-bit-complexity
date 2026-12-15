#!/usr/bin/env bash
# 间距族和短字筛的独立核验。E3_OVERLAY 对应 R0097，E3_BATCH 对应 R0087。
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/gap.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
ns=BitRace.Replay.Composite
lake "${args[@]}" build "$ns.PrefixTrace" "$ns.PrefixBudget" "$ns.OddWord" > "$out/build.log" 2>&1
tail -1 "$out/build.log"
export LEAN_PATH="$(lake "${args[@]}" env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in Spaced WideGap Monotone PrefixBudget GapWord SixPath PrefixTrace Bookend OddGap OddWord; do
    mod="$ns.$name"
    lean "${strict[@]}" "${mod//.//}.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "$mod" > "$out/$name.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import BitRace.Replay.Composite.PrefixTrace
import BitRace.Replay.Composite.PrefixBudget
import BitRace.Replay.Composite.OddWord
#print axioms BitRace.Replay.Composite.Spaced.oct_power
#print axioms BitRace.Replay.Composite.Spaced.double
#print axioms BitRace.Replay.Composite.Spaced.even_index
#print axioms BitRace.Replay.Composite.Spaced.auto_factor
#print axioms BitRace.Replay.Composite.Spaced.odd_select
#print axioms BitRace.Replay.Composite.Spaced.odd_miss
#print axioms BitRace.Replay.Composite.Spaced.odd_image
#print axioms BitRace.Replay.Composite.Spaced.odd_span
#print axioms BitRace.Replay.Composite.Spaced.odd_word
#print axioms BitRace.Replay.Composite.Spaced.bookend_family
#print axioms BitRace.Replay.Composite.ShortWord.Bookend.parts
#print axioms BitRace.Replay.Composite.ShortWord.Bookend.unique
#print axioms BitRace.Replay.Composite.ShortWord.Bookend.split
#print axioms BitRace.Replay.Composite.ShortWord.Bookend.inject
#print axioms BitRace.Replay.Composite.ShortWord.Bookend.range
#print axioms BitRace.Replay.Composite.ShortWord.Bookend.avoids
#print axioms BitRace.Replay.Composite.Spaced.geom
#print axioms BitRace.Replay.Composite.Spaced.bounds
#print axioms BitRace.Replay.Composite.Spaced.size_eq
#print axioms BitRace.Replay.Composite.Spaced.composite_base
#print axioms BitRace.Replay.Composite.Spaced.composite
#print axioms BitRace.Replay.Composite.Spaced.cancel
#print axioms BitRace.Replay.Composite.Spaced.choose
#print axioms BitRace.Replay.Composite.Spaced.prime_dvd
#print axioms BitRace.Replay.Composite.Spaced.base_order
#print axioms BitRace.Replay.Composite.Spaced.exact_order
#print axioms BitRace.Replay.Composite.Spaced.width_residue
#print axioms BitRace.Replay.Composite.Spaced.word
#print axioms BitRace.Replay.Composite.Spaced.negative_miss
#print axioms BitRace.Replay.Composite.Spaced.misses
#print axioms BitRace.Replay.Composite.Spaced.family
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.lifted
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.runs
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.ones_reject
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.reject
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.length
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.top
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.power
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.guarded
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.fast
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.right_credit
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.exact_credit
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.exact_mass
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.mass_bounds
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.loss
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.sharp
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.credit_cap
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.priced
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.transfer
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.pays
#print axioms BitRace.Replay.Composite.Spaced.high_ones
#print axioms BitRace.Replay.Composite.Spaced.near
#print axioms BitRace.Replay.Composite.Spaced.close
#print axioms BitRace.Replay.Composite.Spaced.separate
#print axioms BitRace.Replay.Composite.Spaced.span
#print axioms BitRace.Replay.Composite.Spaced.pick
#print axioms BitRace.Replay.Composite.Spaced.six_eq
#print axioms BitRace.Replay.Composite.Spaced.select
#print axioms BitRace.Replay.Composite.Spaced.six_power
#print axioms BitRace.Replay.Composite.Spaced.through
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.ones_take
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.live
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.take
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.whole
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.short_ones
#print axioms BitRace.Replay.Composite.ShortWord.Monotone.short
EOF
lean "$out/Audit.lean" > "$out/core.log" 2>&1
logs=("$out/core.log")
base=$LEAN_PATH
count=66
if [[ -n ${E3_OVERLAY:-} ]]; then
    mkdir -p "$out/obj/tools/e3"
    export LEAN_PATH="$out/obj:$E3_OVERLAY:$LEAN_PATH"
    for name in StripPath SlackPath SharedPath LastWord GapPath; do
        mod=tools.e3.$name
        lean "${strict[@]}" -o "$out/obj/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.log" 2>&1
        leanchecker -v "$mod" > "$out/$name.replay" 2>&1
        grep -Fx "replaying $mod" "$out/$name.replay"
        logs+=("$out/$name.log")
    done
    count=$((count+17))
fi
if [[ -n ${E3_BATCH:-} ]]; then
    mkdir -p "$out/batch/tools/e3"
    export LEAN_PATH="$out/batch:$E3_BATCH:$base"
    for name in BatchPath PrimePath BookendRate; do
        mod=tools.e3.$name
        lean "${strict[@]}" -o "$out/batch/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.log" 2>&1
        leanchecker -v "$mod" > "$out/$name.replay" 2>&1
        grep -Fx "replaying $mod" "$out/$name.replay"
        logs+=("$out/$name.log")
    done
    count=$((count+10))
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
