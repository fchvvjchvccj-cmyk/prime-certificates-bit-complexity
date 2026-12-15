#!/usr/bin/env bash
# 云端独立运行。每片成功后才替换校验清单。
set -eu -o pipefail
source env.sh
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -v 4194304
sha256sum -c --quiet checkpoints/init
(cd ../lucas-40-1214 && sha256sum -c --quiet checkpoints/final.sha256)
for id in "$@"; do
  case "$id" in
    mixed) cmd="math mixed 275 347";;
    exclude) cmd="math exclude 8192";;
    directions|weave) cmd="math $id";;
    grid|kernel|leak) cmd="grid $id";;
    bit|bad|long) cmd="stack $id";;
    chain) cmd="chain $id";;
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
    /usr/bin/time -o "logs/$id.time" -f '%e %M' timeout 1200 python3 -u \
      "lean/lucas_weave_${cmd%% *}.py" ${cmd#* } >"logs/$id.log" 2>&1 || {
      tail -18 "logs/$id.log"
      exit 1
    }
    sha256sum env.sh checkpoints/init lean/lucas_weave_run.sh "lean/lucas_weave_${cmd%% *}.py" \
      "logs/$id.time" "logs/$id.log" >"tmp/$id.sha256"
    sha256sum -c --quiet "tmp/$id.sha256"
    mv "tmp/$id.sha256" "$file"
    echo "checked $id"
  )
done
