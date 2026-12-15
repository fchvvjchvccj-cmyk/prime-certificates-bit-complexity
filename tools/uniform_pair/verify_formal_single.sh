#!/usr/bin/env bash
# 独立导入优化后的固定机器，避免与位竞速原机器的同名声明冲突。
set -euo pipefail
cd "$(dirname "$0")/../.."
base=Conjectures.PrimeCertificates.UpperUniformPolynomialPair
lake build "$base"
out=$(mktemp -d "$PWD/.lake/uniform-machine.XXXXXXXX")
echo "复验目录 $out"
audit="$out/axioms.log"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 \
  tools/uniform_pair/CheckFormal.lean | tee "$audit"
grep -Fxq "'Conjectures.PrimeCertificates.UpperUniformPolynomialPair' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
test "$(grep -Ec 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$' "$audit")" -eq 12
if grep -Ei 'sorryAx|native_decide|ofReduceBool' "$audit"; then exit 1; fi
lib="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
replay() {
  local mod=$1
  leanchecker -v "$mod" >"$out/$mod.replay" 2>&1 || { tail -30 "$out/$mod.replay"; exit 1; }
  grep -Fxq "replaying $mod" "$out/$mod.replay"
  echo "已重放 $mod"
}
for src in lean/Conjectures/PrimeCertificates/UpperUniformPolynomialPair/*.lean; do
  replay "$base.$(basename "$src" .lean)"
done
# 单独重放入口，避免检查器按目录前缀并发重放所有辅助模块。
for suffix in .olean .olean.server .olean.private; do
  file="$lib/${base//.//}$suffix"
  if [[ -f "$file" ]]; then ln "$file" "$out/EntryOnly$suffix"; fi
done
replay EntryOnly
echo '单模数双栈机和冻结入口复核完成'
