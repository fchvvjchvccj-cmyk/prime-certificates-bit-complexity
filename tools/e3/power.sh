#!/usr/bin/env bash
# 在独立目录重编整组模块。保留每个成功单元的摘要，便于中断后核验。
set -euo pipefail
root=$PWD
lib=$(realpath "${1:?缺少上轮验证库}")
out=$(mktemp -d logs/power.XXXXXXXX)
echo "$out"
mkdir -p "$out"/{lib/tools/e3,tools/e3,steps}
ln -s "$root/peer" "$out/peer"
cp tools/e3/Power*.lean tools/e3/power_peer.py "$out/tools/e3/"
cd "$out"
for dep in "$lib"/tools/e3/*.olean; do
    case ${dep##*/} in Power*.olean) continue ;; esac
    ln -s "$dep" lib/tools/e3/
done
export LEAN_PATH="$PWD/lib:${LEAN_PATH:?}"
python3 -IB tools/e3/power_peer.py
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
check_module() {
    local name=$1 src=tools/e3/Power$1
    lean "${strict[@]}" -o lib/$src.olean $src.lean > "$name.strict" 2>&1
    leanchecker -v "tools.e3.Power$name" > "$name.replay" 2>&1
    grep -Fx "replaying tools.e3.Power$name" "$name.replay"
    sha256sum "$src.lean" "lib/$src.olean" "$name.strict" "$name.replay" > steps/"$name.tmp"
    mv steps/"$name.tmp" steps/"$name.sha"
    sha256sum --quiet -c steps/"$name.sha"
}
check_module Tri &
tri=$!
check_module Scout &
scout=$!
for n in Digit Walk Vote Path Runs Preview Table System Frozen Reach Ones Scale; do check_module "$n"; done
wait "$tri"
wait "$scout"
for n in Coin Route Family Limit Period Example Five; do check_module "$n"; done
python3 -IB - <<'PY'
import re
from pathlib import Path
names = []
for p in sorted(Path("tools/e3").glob("Power*.lean")):
    if p.stem in {"PowerTri", "PowerScout", "PowerCoin"}:
        continue
    src = p.read_text()
    if re.search(r"\b(?:sorry|admit|axiom)\b", src):
        raise SystemExit(p)
    names.extend(re.findall(r"^theorem (\w+)", src, re.M))
assert names and len(names)==len(set(names))
prefix = "#print axioms BitRace.Replay.Composite.ShapeTest.Power."
Path("Audit.lean").write_text("import tools.e3.PowerFive\n" + "".join(prefix+n+"\n" for n in names))
PY
lean "${strict[@]}" Audit.lean > audit.log 2>&1
python3 -IB - <<'PY'
import re
from pathlib import Path
log = Path("audit.log").read_text()
n = Path("Audit.lean").read_text().count("#print axioms")
items = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
if len(items)+log.count("does not depend on any axioms") != n:
    raise SystemExit(log)
for item in items:
    if set(re.findall(r"[\w.]+", item)) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(item)
print(n, "项公理检查通过")
PY
sha256sum steps/*.sha tools/e3/* "$root/tools/e3/power.sh" lib/tools/e3/*.olean *.strict *.replay Audit.lean audit.log > SHA256SUMS.tmp
mv SHA256SUMS.tmp SHA256SUMS
sha256sum --quiet -c SHA256SUMS
