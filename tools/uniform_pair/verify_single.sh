#!/usr/bin/env bash
# 从仓库的 Lake 环境加载依赖，按原研究版的定理清单核对公理。
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "用法：bash $0 [--full]" >&2
  exit 2
fi
base=Conjectures.PrimeCertificates.UniformPairResearch
lake build "$base"
out=$(mktemp -d "$PWD/.lake/uniform-pair.XXXXXXXX")
echo "复验目录 $out"
flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072)
for test in Reduced Single; do
  audit="$out/$test.log"
  lake env lean "${flags[@]}" "tools/uniform_pair/Check$test.lean" | tee "$audit"
  if grep -Ei 'sorryAx|native_decide|ofReduceBool' "$audit"; then exit 1; fi
done
audit="$out/Reduced.log"
for thm in divides peaks_lcm quartic smaller checks_le shifts_enough mulRow_eq indices test_iff isPrime_spec agrees; do
    grep -F "'UniformPair.Reduced.$thm' depends on axioms: " "$audit" |
      grep -Eq 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
audit="$out/Single.log"
for thm in babies_spec giants_spec blocks_iff shared_spec distinct exists_long select_bounds select_long \
    good_cofactor point_bounds balanced_bound values_injective prime_of_rows test_iff accumulate_eq square_sum line_eq \
    square_eq twist_eq \
    fastPow_eq run_spec isPrime_spec agrees agrees_original table_size sharedMuls_le searchBudget_le \
    checks_sq_le squareMuls_eq; do
    grep -F "'UniformPair.Single.$thm' depends on axioms: " "$audit" |
        grep -Eq 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
# 逐个重放优化模块，避免对同名入口及其子目录重复扫描。
for src in lean/Conjectures/PrimeCertificates/UniformPairResearch/*.lean; do
  name=$(basename "$src" .lean)
  lake env leanchecker -v "$base.$name" >"$out/$name.replay" 2>&1 ||
    { tail -30 "$out/$name.replay"; exit 1; }
  grep -Fxq "replaying $base.$name" "$out/$name.replay"
  echo "已重放 $name"
done
if [[ ${1:-} == --full ]]; then
  lake env lean "${flags[@]}" tools/uniform_pair/CheckFullScan.lean | tee "$out/full.log"
fi
echo '优化判据核验完成'
