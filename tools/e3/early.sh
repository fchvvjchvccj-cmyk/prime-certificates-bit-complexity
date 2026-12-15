#!/usr/bin/env bash
# 依赖已核验的 ShortRoute。重新编译写入下界及结构早拒模块。
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=$(realpath "${1:?缺少 E3 基础库}")
pair=$(realpath "${2:?缺少双轮库}")
out=${E3_LOG_DIR:-.local/e3}
mkdir -p "$out"
out=$(mktemp -d "$out/early.XXXXXXXX")
echo "$out"
mkdir -p "$out/lib/tools/e3"
# Lean 按首级包选择目录。只链接既有 E3 依赖，本轮相关模块必须重新生成。
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in WheelBits.olean|WheelTrace.olean|WheelLimit.olean|Block*.olean) continue ;; esac
    ln -s "$dep" "$out/lib/tools/e3/"
done
export LEAN_PATH="$(realpath "$out/lib"):$pair:$lib:${LEAN_PATH:-}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for name in WheelBits WheelTrace WheelLimit BlockShape BlockStrong BlockFamily BlockReach BlockDigit BlockFrame BlockJob BlockResult BlockSelect BlockAuto BlockBank; do
    lean "${strict[@]}" -o "$out/lib/tools/e3/$name.olean" "tools/e3/$name.lean" > "$out/$name.strict" 2>&1
    leanchecker -v "tools.e3.$name" > "$out/$name.replay" 2>&1
    grep -Fx "replaying tools.e3.$name" "$out/$name.replay"
done
cat > "$out/Audit.lean" <<'EOF'
import tools.e3.BlockBank
#print axioms BitRace.Replay.Composite.Early.bits
#print axioms BitRace.Replay.Composite.Early.primorial_dvd
#print axioms BitRace.Replay.Composite.Early.missed
#print axioms BitRace.Replay.Composite.Early.write_cost
#print axioms BitRace.Replay.Composite.Early.available
#print axioms BitRace.Replay.Composite.Early.pack
#print axioms BitRace.Replay.Composite.Early.compressed
#print axioms BitRace.Replay.Composite.Early.batches
#print axioms BitRace.Replay.Composite.Early.roll_eq
#print axioms BitRace.Replay.Composite.Early.roll_test
#print axioms BitRace.Replay.Composite.Early.no_hit
#print axioms BitRace.Replay.Composite.Early.one
#print axioms BitRace.Replay.Composite.Early.exponent
#print axioms BitRace.Replay.Composite.Early.low
#print axioms BitRace.Replay.Composite.Early.composite
#print axioms BitRace.Replay.Composite.Early.sound
#print axioms BitRace.Replay.Composite.Early.odd_rep
#print axioms BitRace.Replay.Composite.Early.index
#print axioms BitRace.Replay.Composite.Early.part
#print axioms BitRace.Replay.Composite.Early.strong
#print axioms BitRace.Replay.Composite.Early.factor
#print axioms BitRace.Replay.Composite.Early.away
#print axioms BitRace.Replay.Composite.Early.family
#print axioms BitRace.Replay.Composite.Early.Liar.cop
#print axioms BitRace.Replay.Composite.Early.Liar.live
#print axioms BitRace.Replay.Composite.Early.selected
#print axioms BitRace.Replay.Composite.Early.power
#print axioms BitRace.Replay.Composite.Early.split_power
#print axioms BitRace.Replay.Composite.Early.split_color
#print axioms BitRace.Replay.Composite.Early.fold
#print axioms BitRace.Replay.Composite.Early.check
#print axioms BitRace.Replay.Composite.Early.run
#print axioms BitRace.Replay.Composite.Early.fused
#print axioms BitRace.Replay.Composite.Early.gate_iff
#print axioms BitRace.Replay.Composite.Early.finite
#print axioms BitRace.Replay.Composite.Early.prime
#print axioms BitRace.Replay.Composite.Early.caught
#print axioms BitRace.Replay.Composite.Early.separate
#print axioms BitRace.Replay.Composite.Early.escapes
#print axioms BitRace.Replay.Composite.Early.killer
#print axioms BitRace.Replay.Composite.Early.range_span
#print axioms BitRace.Replay.Composite.Early.coef_bound
#print axioms BitRace.Replay.Composite.Early.chosen
#print axioms BitRace.Replay.Composite.Early.auto_iff
#print axioms BitRace.Replay.Composite.Early.follow
#print axioms BitRace.Replay.Composite.Early.result
#print axioms BitRace.Replay.Composite.Early.run_auto
#print axioms BitRace.Replay.Composite.Early.fuse_auto
#print axioms BitRace.Replay.Composite.Early.cabinet_finite
#print axioms BitRace.Replay.Composite.Early.quantity
#print axioms BitRace.Replay.Composite.Early.tracker_size
#print axioms BitRace.Replay.Composite.Early.keeps
#print axioms BitRace.Replay.Composite.Early.stops
#print axioms BitRace.Replay.Composite.Early.survives
EOF
lean "${strict[@]}" "$out/Audit.lean" > "$out/audit.log" 2>&1
python3 -IB - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf8")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items) + log.count("does not depend on any axioms") != 54:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print("54 项公理检查通过")
PY
sha256sum tools/e3/WheelBits.lean tools/e3/WheelTrace.lean tools/e3/WheelLimit.lean tools/e3/BlockShape.lean tools/e3/BlockStrong.lean tools/e3/BlockFamily.lean tools/e3/BlockReach.lean tools/e3/BlockDigit.lean tools/e3/BlockFrame.lean tools/e3/BlockJob.lean tools/e3/BlockResult.lean tools/e3/BlockSelect.lean tools/e3/BlockAuto.lean tools/e3/BlockBank.lean tools/e3/early.sh "$out"/lib/tools/e3/*.olean "$out"/Audit.lean "$out"/audit.log "$out"/*.strict "$out"/*.replay > "$out/SHA256SUMS"
sha256sum --quiet -c "$out/SHA256SUMS"
