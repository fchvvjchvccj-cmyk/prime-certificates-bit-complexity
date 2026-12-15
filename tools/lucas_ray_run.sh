#!/usr/bin/env bash
# 在第三十九轮云盘目录内执行。每个逻辑分片均允许独立恢复。
set -eu -o pipefail
source env.sh
ulimit -c 0
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
sha256sum -c --quiet checkpoints/init
(cd ../lucas-38-1214; sha256sum -c --quiet checkpoints/{final,extended}.sha256)
for tag in "$@"; do
  (
    exec 9>"tmp/$tag.lock"
    flock -n 9 || exit 2
    list="checkpoints/$tag"
    if test -s "$list" && sha256sum -c --quiet "$list"; then echo "已恢复 $tag";exit 0;fi
    input="lean/lucas_ray_stack.py lean/lucas_ray_check.py"
    case "$tag" in
      double|single|bit|scalar|inverse|reject)
        args=(lean/lucas_ray_check.py "$tag" 2) ;;
      auto)
        input="lean/lucas_ray_auto.py lean/lucas_ray_math.py $input"
        args=(lean/lucas_ray_auto.py) ;;
      math|height|jump)
        input="lean/lucas_ray_math.py $input"
        args=(lean/lucas_ray_math.py "$tag") ;;
      *) echo "未知分片";exit 1 ;;
    esac
    /usr/bin/time -f '%e %M' -o "tmp/$tag.time" timeout 600 python3 -B "${args[@]}" >"tmp/$tag.out"
    mv "tmp/$tag.out" "logs/$tag"
    mv "tmp/$tag.time" "logs/$tag.time"
    sha256sum $input lean/lucas_ray_run.sh checkpoints/init "logs/$tag" "logs/$tag.time" >"tmp/$tag.list"
    sha256sum -c --quiet "tmp/$tag.list"
    mv "tmp/$tag.list" "$list"
    echo "完成 $tag"
    cat "logs/$tag.time"
  )
done
