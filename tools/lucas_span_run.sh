#!/usr/bin/env bash
# 在独立数据盘上启动。每个任务按输入哈希续算，默认串行，不替换研究台租约。
set -eu -o pipefail
source env.sh
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
ulimit -c 0
sha256sum -c --quiet checkpoints/init
(cd ../lucas-39-1214 && sha256sum -c --quiet checkpoints/{strict,Lucas*,final,read,shape,unit}.sha256)
all="tests cuts reject large pipetests pipecuts pipereject slimtests slimcuts slimreject orbit rings primes more realtests realsearch rank long0 long1 single bit scalar legacy"
if test "$#" = 0; then
  bash lean/lucas_span_verify.sh
  set -- $all final
fi
for tag in "$@"; do
  exec 8>"tmp/$tag.lock"
  flock -n 8 || exit 3
  if test "$tag" = final; then
    sha256sum -c --quiet checkpoints/strict.sha256 checkpoints/Lucas*.sha256
    for t in $all; do sha256sum -c --quiet "checkpoints/$t"; done
    (cd checkpoints && sha256sum init strict.sha256 $all) >tmp/summary
    sha256sum env.sh lean/Lucas*.lean lean/lucas_span* checkpoints/{init,strict.sha256} \
      $(printf 'checkpoints/%s\n' $all) tmp/summary >tmp/final.sha256
    sha256sum -c --quiet tmp/final.sha256
    mv tmp/final.sha256 checkpoints/final.sha256
    sha256sum checkpoints/{strict,final}.sha256
    for f in lean/Lucas*.lean lean/lucas_span*; do echo "$(git hash-object "$f") $f"; done
    continue
  fi
  case "$tag" in
    tests|cuts|reject|large) src=check; args=$tag; dep="check stack" ;;
    pipe*) src=pipe; args=${tag#pipe}; dep="check stack pipe" ;;
    slim*) src=narrow; args=${tag#slim}; dep="check stack pipe narrow" ;;
    legacy) src=legacy; args=""; dep="check stack projection legacy" ;;
    orbit) src=orbit; args=""; dep="check stack pipe narrow orbit" ;;
    rings|primes|more)
      src=math; dep=math
      case "$tag" in rings) args=rings;; primes) args=680;; more) args=3000;; esac ;;
    real*) src=real; args=${tag#real}; dep=real ;;
    rank) src=rank; args=""; dep=rank ;;
    long*) src=projection; args=${tag#long}; dep=projection ;;
    single|bit|scalar) src=old; args="$tag 2"; dep="" ;;
    *) echo "未识别的分片 $tag"; exit 2 ;;
  esac
  file="lean/lucas_span_$src.py"
  inputs=""
  if test "$src" = old; then
    file=../lucas-39-1214/lean/lucas_ray_check.py
    inputs="$file ../lucas-39-1214/lean/lucas_ray_stack.py"
  else
    for d in $dep; do inputs="$inputs lean/lucas_span_$d.py"; done
  fi
  if test -s "checkpoints/$tag" && sha256sum -c --quiet "checkpoints/$tag"; then
    echo "resumed $tag"
    continue
  fi
  /usr/bin/time -f "%e %M" -o "logs/$tag.time" timeout 1200 python3 -B "$file" $args >"logs/$tag.out"
  sha256sum checkpoints/init $inputs "logs/$tag.out" "logs/$tag.time" >"tmp/$tag.list"
  sha256sum -c --quiet "tmp/$tag.list"
  mv "tmp/$tag.list" "checkpoints/$tag"
  echo "verified $tag"
done
