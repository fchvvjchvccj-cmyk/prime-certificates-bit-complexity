#!/usr/bin/env bash
# 接受单独检出的 E3 源码和本次输出目录。先构建当前工作树，再从根目录运行本脚本。
set -euo pipefail
work=$(pwd)
src=$(realpath "${1:?缺少 E3 根目录}")
dst=$(realpath -m "${2:?缺少输出目录}")
mkdir -p "$dst/lib/tools/e3" "$dst/lib/tools/e0a" "$dst/logs"
# Lean 先选首级包目录，补上 E0a 自有的同名前缀基础依赖。
cp "$work/.lake/build/lib/lean/tools/e3/Zero.olean" "$dst/lib/tools/e3/"
cp "$work/.lake/build/lib/lean/tools/e0a/BandEscape.olean" "$dst/lib/tools/e0a/"
export LEAN_PATH="$dst/lib:$(lake env printenv LEAN_PATH)"
strict=(-j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
python3 -IB - "$src" > "$dst/order" <<'PY'
import pathlib
import sys
base = pathlib.Path(sys.argv[1])
seen = set()
def visit(name):
    if name in seen or not name.startswith("tools.e3."):
        return
    seen.add(name)
    path = base / (name.replace(".", "/") + ".lean")
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("import "):
            visit(line.split()[1])
    print(name)
visit("tools.e3.StrideFrozen")
PY
# 重建时不覆盖同机的 E3 工作树、已有输出或其他人用的依赖。
compile_one() {
    local mod="$1" dir="$2" rel="${1//./\/}"
    local o="$dst/lib/$rel.olean"
    lean "${strict[@]}" -R "$dir" -o "$o" "$dir/$rel.lean" > "$dst/logs/$mod.strict" 2>&1 || {
        tail -40 "$dst/logs/$mod.strict"
        exit 1
    }
    leanchecker -v "$mod" > "$dst/logs/$mod.replay" 2>&1 || {
        tail -20 "$dst/logs/$mod.replay"
        exit 1
    }
    grep -Fx "replaying $mod" "$dst/logs/$mod.replay"
    (cd "$dir" && sha256sum "$rel.lean") >> "$dst/sources.sha256"
}
if [[ ${3:-all} != own ]]; then
    : > "$dst/sources.sha256"
    while read -r mod; do
        compile_one "$mod" "$src"
    done < "$dst/order"
    cp "$dst/sources.sha256" "$dst/theirs.sha256"
fi
if [[ ${3:-all} != deps ]]; then
    (cd "$src" && sha256sum -c --quiet "$dst/theirs.sha256")
    cp "$dst/theirs.sha256" "$dst/sources.sha256"
    for mod in JoinSame JoinShape JoinAuto JoinStride JoinPath JoinBudget LucasFocus JoinLimit JoinAudit; do
        compile_one "tools.e0a.$mod" "$work"
    done
    cat "$dst/logs/tools.e0a.JoinAudit.strict"
    python3 -IB - "$dst/logs/tools.e0a.JoinAudit.strict" <<'PY'
import pathlib
import re
import sys
s = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
groups = re.findall(r"depends on axioms: \[([^\]]*)\]", s)
if len(groups) + s.count("does not depend on any axioms") != 30:
    raise SystemExit("联合入口的公理检查条数不匹配")
for group in groups:
    if not set(map(str.strip, group.split(","))) <= {"Classical.choice", "propext", "Quot.sound"}:
        raise SystemExit("联合入口出现额外公理")
PY
fi
