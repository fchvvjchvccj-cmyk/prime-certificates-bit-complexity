#!/usr/bin/env bash
# 在仓库根目录使用 Lake 的已锁定工具链。每次运行保留自己的审计文件。
set -euo pipefail
cd "$(dirname "$0")/../.."
stage=d3
if [[ ${1:-} == --d2 ]]; then stage=d2; shift; fi
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --replay ) ]]; then
  echo "用法：bash $0 [--replay]" >&2
  exit 2
fi
base=Conjectures.PrimeCertificates.FasterUniformBitRace
if [[ $stage == d2 ]]; then
  lake build "$base.OneBitPair"
else
  lake build BitRace.BatchRace BitRace.CompressionBarrier BitRace.Replay.Composite.CountPlan BitRace.PrefixRace BitRace.Replay.Composite.GapPlan BitRace.EF.Criterion BitRace.Replay.Composite.SquareBudget BitRace.ShortRace BitRace.Replay.Composite.PrefixTrace BitRace.Replay.Composite.PrefixBudget BitRace.Replay.Composite.OddWord BitRace.Replay.Composite.Prefix BitRace.Replay.Composite.Repunit
fi
out=$(mktemp -d "$PWD/.lake/bit-race-$stage.XXXXXXXX")
echo "核对目录 $out"
audit="tools/bit-race-$stage/audit.py"
python3 -I -X utf8 "$audit" "$out"
if ! lake env lean -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true --tstack=131072 -o "$out/Audit.olean" "$out/Audit.lean" >"$out/axioms.log" 2>&1; then
  tail -60 "$out/axioms.log" >&2
  exit 1
fi
python3 -I -X utf8 "$audit" "$out" "$out/axioms.log"
if [[ ${1:-} != --replay ]]; then exit 0; fi

# 逐个重放，避免按模块名前缀重复扫描整棵子树。
lib="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
replay() {
  local target=$1 source=$1 suffix
  if [[ $target == "$base" || $target == BitRace || $target == BitRace.EF.Criterion ]]; then
    source="Entry${target##*.}"
    for suffix in .olean .olean.server .olean.private; do
      if [[ -f "$lib/${target//.//}$suffix" ]]; then
        ln "$lib/${target//.//}$suffix" "$out/$source$suffix"
      fi
    done
  fi
  if ! leanchecker -v "$source" >"$out/$target.replay" 2>&1 ||
      ! grep -Fxq "replaying $source" "$out/$target.replay"; then
    tail -30 "$out/$target.replay" >&2
    exit 1
  fi
  echo "已重放 $target"
}
replay BitRace.Model
for src in lean/Conjectures/PrimeCertificates/FasterUniformBitRace/{Uniform/,}*.lean; do
  mod=${src#lean/}
  mod=${mod%.lean}
  if [[ $stage == d2 && ( $mod == */CMPath || $mod == */Reduction ) ]]; then continue; fi
  replay "${mod//\//.}"
done
if [[ $stage == d3 ]]; then
  for mod in "$base" BitRace.Correctness BitRace.Miller BitRace.MillerLower BitRace BitRace.Integration BitRace.ABCD; do
    replay "$mod"
  done
  for mod in Conjectures.PrimeCertificates.UniformPairResearch.{SharedPowers,SelectModulus,BalancedOrbit,SingleCriterion}; do
    replay "$mod"
  done
  for src in BitRace/EF/Criterion/*.lean BitRace/EF/*.lean; do
    mod=${src%.lean}
    replay "${mod//\//.}"
  done
  replay BitRace.Speed
  for src in BitRace/Replay/Composite/*.lean BitRace/Replay/*.lean; do
    mod=${src%.lean}
    replay "${mod//\//.}"
  done
  replay BitRace.ReplayRace
  replay BitRace.Generator
  replay BitRace.Budget
  replay BitRace.Handoff
  replay BitRace.OrderTeam
  replay BitRace.OrderHandoff
  replay BitRace.WordMachine
  replay BitRace.OrderRace
  replay BitRace.ShortOrder
  replay BitRace.SquareOrder
  replay BitRace.PrefixOrder
  replay BitRace.MarkedOrder
  replay BitRace.RawOrder
  replay BitRace.GuardMachine
  replay BitRace.FrameGuard
  replay BitRace.CompletePrefix
  replay tools.e3.Zero
  replay BitRace.ReuseOrder
  replay BitRace.RequestBarrier
  replay BitRace.CompressionBarrier
  replay BitRace.ExactRace
  replay BitRace.FixedFraction
  replay BitRace.SignedRace
  replay BitRace.BoxRace
  replay BitRace.CutRace
  replay BitRace.OctantRace
  replay BitRace.RelationRace
  replay BitRace.GramRace
  replay BitRace.OffsetRace
  replay BitRace.SeedRace
  replay BitRace.FiberRace
  replay BitRace.GapRace
  replay BitRace.FourthRace
  replay BitRace.ColumnRace
  replay BitRace.SharedRace
  replay BitRace.AtomRace
  replay BitRace.BriefRace
  replay BitRace.ClassRace
  replay BitRace.DigitRace
  replay BitRace.LiftingRace
  replay BitRace.NormRace
  replay BitRace.SmallNormRace
  replay BitRace.FoldRace
  replay BitRace.OrbitRace
  replay BitRace.CentredRace
  replay BitRace.ScalarRace
  replay BitRace.ResolventRace
  replay BitRace.TransferRace
  replay BitRace.CharacterRace
  replay BitRace.SignBasis
  replay BitRace.OrbitBound
  replay BitRace.ShiftRace
  replay BitRace.HalfRace
  replay BitRace.PackedRace
  replay BitRace.CyclicRace
  replay BitRace.GuardedRace
  replay BitRace.AccumulateRace
  replay BitRace.LocalSlotRace
  replay BitRace.TernaryRace
  replay BitRace.CoinRace
  replay BitRace.DegreeRace
  replay BitRace.ProjectiveRace
  replay BitRace.WideSlotRace
  replay BitRace.BatchRace
  replay BitRace.PrefixRace
  for src in lean/Race*.lean; do
    mod=${src#lean/}
    replay "${mod%.lean}"
  done
  replay BitRace.ShortRace
fi
replay Audit
