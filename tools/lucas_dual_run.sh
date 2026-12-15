#!/usr/bin/env bash
# 云端独立运行。每片成功后才替换校验清单。
set -eu -o pipefail
source env.sh
# 设置工作盘标识后，先确认当前目录位于指定卷。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -v 4194304
sha256sum -c --quiet checkpoints/init
(cd ../lucas-42 && sha256sum -c --quiet checkpoints/final.sha256)
for id in "$@"; do
  case "$id" in
    edge|growth|mixed|legacy) cmd="math $id";;
    spectra|windows|adaptive) cmd="freq $id";;
    tri*) cmd="tri ${id#tri}";;
    bit|bad|long) cmd="stack $id";;
    *) exit 2;;
  esac
  (
    exec 9>"tmp/$id.lock"
    flock -n 9 || exit 2
    file="checkpoints/$id.sha256"
    if test -s "$file" && sha256sum -c --quiet "$file"; then
      echo "resumed $id"
      exit
    fi
    sha256sum env.sh checkpoints/init lean/lucas_dual_run.sh lean/lucas_dual_math.py "lean/lucas_dual_${cmd%% *}.py" >"tmp/$id.inputs"
    /usr/bin/time -o "logs/$id.time" -f '%e %M' timeout 1200 python3 -u \
      "lean/lucas_dual_${cmd%% *}.py" ${cmd#* } >"logs/$id.log" 2>&1 || {
      tail -18 "logs/$id.log"
      exit 1
    }
    sha256sum -c --quiet "tmp/$id.inputs"
    cat "tmp/$id.inputs" >"tmp/$id.sha256"
    sha256sum \
      "logs/$id.time" "logs/$id.log" >>"tmp/$id.sha256"
    sha256sum -c --quiet "tmp/$id.sha256"
    mv "tmp/$id.sha256" "$file"
    echo "checked $id"
  )
done
