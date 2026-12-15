#!/usr/bin/env bash
# 在第四十轮独立数据盘目录执行。脚本和输入均放 lean 子目录，旧检查点只读。
set -eu -o pipefail
source env.sh
ulimit -c 0
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
exec 9>tmp/verify.lock
flock -n 9 || { echo "已有核验进程"; exit 2; }
sha256sum -c --quiet checkpoints/init
(cd ../lucas-39-1214 && sha256sum -c --quiet checkpoints/{strict,Lucas*,final,read,shape,unit}.sha256)
mods="LucasSpan LucasSpanGate LucasSpanLink LucasSpanEquiv LucasReal LucasSpanFold LucasSpanJac LucasSpanFamily LucasSpanOrbit"
checked="env.sh lean/lucas_span_verify.sh checkpoints/init ../lucas-39-1214/checkpoints/unit.sha256"
for m in $mods; do
  checked="$checked lean/$m.lean"
  if test -s "checkpoints/$m.sha256" && sha256sum -c --quiet "checkpoints/$m.sha256"; then
    echo "resumed $m"
    continue
  fi
  # 每次只运行一个新编译进程，限制心跳、进程驻留内存和墙钟。
  (
    cd lean
    timeout 180 lean -j2 -M11000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
       -DwarningAsError=true -o "../build/$m.olean" "$m.lean" &
    child=$!
    while kill -0 "$child" 2>/dev/null; do
      mem=$(ps --ppid "$child" -o rss= | awk '{s+=$1} END{print s+0}') || mem=0
      if test "$mem" -gt 12582912; then
        kill -TERM "$child"
        echo "超过本轮内存上限"
        exit 1
      fi
      sleep 1
    done
    wait "$child"
  ) >"logs/$m.strict" 2>&1 || { tail -80 "logs/$m.strict"; exit 1; }
  timeout 180 leanchecker -v "$m" >"logs/$m.replay" 2>&1 || { tail "logs/$m.replay";exit 1; }
  grep -q "replaying $m" "logs/$m.replay"
  sha256sum $checked "build/$m.olean" "logs/$m.replay" >"tmp/$m.sha256"
  sha256sum -c --quiet "tmp/$m.sha256"
  mv "tmp/$m.sha256" "checkpoints/$m.sha256"
  echo "verified $m"
  if test "${1:-finish}" = "$m"; then exit 0; fi
done
{
  for m in $mods; do echo "import $m"; done
  for m in $mods; do
    awk '/^namespace / {ns=$2} /^theorem / {print "#print axioms "ns"."$2}' "lean/$m.lean"
  done
  echo "#print axioms LucasSpan.accepts"
} >tmp/Audit.lean
lean -j2 -DwarningAsError=true tmp/Audit.lean >logs/audit.log || { tail logs/audit.log;exit 1; }
if grep -Ev 'does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]' logs/audit.log;then exit 1;fi
wc -l logs/audit.log
sha256sum $checked tmp/Audit.lean logs/audit.log checkpoints/Lucas*.sha256 >tmp/strict.sha256
sha256sum -c --quiet tmp/strict.sha256
mv tmp/strict.sha256 checkpoints/strict.sha256
sha256sum checkpoints/strict.sha256
