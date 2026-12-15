#!/usr/bin/env bash
# 在独立目录重编整组模块。保留每个成功单元的摘要，便于中断后核验。
set -euo pipefail
root=$PWD
lib=$(realpath "${1:?缺少上轮验证库}")
out=$(mktemp -d logs/duo.XXXXXXXX)
echo "$out"
mkdir -p "$out"/{lib/tools/e3,tools/e3,steps}
for n in Shape Cells Spin Reset Count Load Engine Round Run Test Bound Route Frozen Budget Ledger Close Floor Reduced Compare Example Orbit Deadline; do
    cp "tools/e3/Duo$n.lean" "$out/tools/e3/"
done
cd "$out"
for dep in "$lib"/tools/e3/*.olean; do
    obj=${dep##*/}
    if [[ -f tools/e3/${obj%.olean}.lean ]]; then continue; fi
    ln -s "$dep" lib/tools/e3/
done
export LEAN_PATH="$PWD/lib:${LEAN_PATH:?}"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
check_module() {
    local name=$1 src=tools/e3/Duo$1
    lean "${strict[@]}" -o lib/$src.olean $src.lean > "$name.strict" 2>&1
    leanchecker -v "tools.e3.Duo$name" > "$name.replay" 2>&1
    grep -Fx "replaying tools.e3.Duo$name" "$name.replay"
    sha256sum "$src.lean" "lib/$src.olean" "$name.strict" "$name.replay" > steps/"$name.tmp"
    mv steps/"$name.tmp" steps/"$name.sha"
    sha256sum --quiet -c steps/"$name.sha"
}
for n in Shape Cells Spin Reset Count Load Engine Round Run Test Bound Route Frozen Budget Ledger Close Floor Reduced Compare Example Orbit Deadline; do
    check_module "$n"
done
python3 -IB - <<'PY'
import re
from pathlib import Path
names = []
for p in sorted(Path("tools/e3").glob("Duo*.lean")):
    src = p.read_text()
    if re.search(r"\b(?:sorry|admit|axiom)\b", src):
        raise SystemExit(p)
    for line in src.splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
        if line.startswith("theorem "):
            names.append(ns + "." + line.split()[1])
assert names and len(names)==len(set(names))
prefix = "#print axioms "
Path("Audit.lean").write_text("import tools.e3.DuoDeadline\n" + "".join(prefix+n+"\n" for n in names))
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
sha256sum steps/*.sha tools/e3/* "$root/tools/e3/duo.sh" lib/tools/e3/*.olean *.strict *.replay Audit.lean audit.log > SHA256SUMS.tmp
mv SHA256SUMS.tmp SHA256SUMS
sha256sum --quiet -c SHA256SUMS
