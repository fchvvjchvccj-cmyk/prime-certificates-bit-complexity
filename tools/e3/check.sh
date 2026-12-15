#!/usr/bin/env bash
# 在已锁定的 Lean 环境中核验。用独立目录保留每次审计的输出。
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/run.XXXXXXXX")
echo "$out"
args=()
if [[ -n ${E3_LAKE_FILE:-} ]]; then args=(-f "$E3_LAKE_FILE"); fi
base=BitRace.Replay.Composite
modules=(BitRace.EF.Criterion.Witness "$base".{Structure,Power,Screen,Adversarial,Late,Sparse,Digits,Columns,LastGcd,Integration}
         "$base".{Affine,Radix,Advance,Stream,Discriminant,Dispatch,Clock,Prelude,Checked,Front,Loader,Dyadic,DyadicPlan,DyadicFamily,Reach})
lake "${args[@]}" build "${modules[@]}" > "$out/build.log" 2>&1
tail -1 "$out/build.log"
export LEAN_PATH="$(lake "${args[@]}" env printenv LEAN_PATH)"
for mod in "${modules[@]}"; do
    file="${mod//.//}.lean"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$file" > "$out/$mod.strict" 2>&1
    leanchecker -v "$mod" > "$out/$mod.replay" 2>&1
    grep -Fx "replaying $mod" "$out/$mod.replay"
    echo "import $mod" >> "$out/Audit.lean"
done
cat >> "$out/Audit.lean" <<'EOF'
open BitRace.Replay.Composite
#print axioms Columns.roundtrip
#print axioms Columns.series_runs
#print axioms LastGcd.family
#print axioms unrestricted
#print axioms exact_e3
#print axioms sufficient
#print axioms cubic
#print axioms two_carries
#print axioms hit_sound
#print axioms cubic_power
#print axioms prefix_power
#print axioms Screen.clock
#print axioms Screen.prime_path
#print axioms Screen.all_nonprimes
#print axioms escape
#print axioms Late.family
#print axioms Late.full_width
#print axioms Late.k_two
#print axioms Sparse.cost
#print axioms Sparse.miss_cube
#print axioms Digits.quotient_step
#print axioms Digits.root_step
#print axioms Digits.root_final
#print axioms Digits.test_iff
#print axioms Digits.small_share
#print axioms BitRace.Replay.Composite.Affine.scan
#print axioms BitRace.Replay.Composite.Affine.Path.runs
#print axioms BitRace.Replay.Composite.Affine.Path.dispatch
#print axioms BitRace.Replay.Composite.Radix.finite_search
#print axioms BitRace.Replay.Composite.Radix.stream
#print axioms BitRace.Replay.Composite.Radix.parity
#print axioms BitRace.Replay.Composite.Radix.hit_iff
#print axioms BitRace.Replay.Composite.Radix.upto_clear
#print axioms BitRace.Replay.Composite.Radix.compiled
#print axioms BitRace.Replay.Composite.Radix.finite
#print axioms BitRace.Replay.Composite.Radix.verify
#print axioms BitRace.Replay.Composite.Radix.hit_clock
#print axioms BitRace.Replay.Composite.Radix.share
#print axioms BitRace.Replay.Composite.Radix.Pre.sound
#print axioms BitRace.Replay.Composite.Radix.Pre.path
#print axioms BitRace.Replay.Composite.Radix.Pre.compiled
#print axioms BitRace.Replay.Composite.Radix.Pre.verify
#print axioms BitRace.Replay.Composite.Radix.Pre.reject
#print axioms BitRace.Replay.Composite.Radix.Pre.finite
#print axioms BitRace.Replay.Composite.Radix.Pre.share
#print axioms BitRace.Replay.Composite.Radix.Pre.budget
#print axioms BitRace.Replay.Composite.Loader.runs
#print axioms BitRace.Replay.Composite.Dyadic.spec
#print axioms BitRace.Replay.Composite.Dyadic.loaded
#print axioms BitRace.Replay.Composite.Dyadic.safe
#print axioms BitRace.Replay.Composite.Dyadic.finite
#print axioms BitRace.Replay.Composite.Dyadic.clock
#print axioms BitRace.Replay.Composite.Dyadic.accept
#print axioms BitRace.Replay.Composite.Dyadic.prime_credit
#print axioms BitRace.Replay.Composite.Dyadic.caught
#print axioms BitRace.Replay.Composite.Dyadic.exact
#print axioms BitRace.Replay.Composite.Dyadic.family
#print axioms BitRace.Replay.Composite.Dyadic.cube
#print axioms BitRace.Replay.Composite.Dyadic.early
#print axioms BitRace.Replay.Composite.Dyadic.late
#print axioms BitRace.Replay.Composite.Dyadic.longest_bound
#print axioms BitRace.Replay.Composite.Dyadic.reach
#print axioms BitRace.Replay.Composite.Dyadic.gap
#print axioms BitRace.Replay.Composite.Dyadic.both
#print axioms BitRace.Replay.Composite.Dyadic.attainable
#print axioms BitRace.Replay.Composite.Dyadic.no_witness
EOF
lean "$out/Audit.lean" > "$out/axioms.log" 2>&1
python3 -IB - "$out/axioms.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 66:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("66 项公理依赖检查通过")
PY
sha256sum "$out"/*.log "$out"/*.replay "$out"/*.strict > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
