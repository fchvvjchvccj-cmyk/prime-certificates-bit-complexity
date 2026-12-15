#!/usr/bin/env bash
# 追加检查点观察证明，原十二模块和十个分片的清单保持只读。
set -eu -o pipefail
source env.sh
ulimit -c 0
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
exec 9>tmp/verify.lock
flock -n 9 || exit 2
sha256sum -c --quiet checkpoints/{init,final.sha256,strict.sha256,Lucas*.sha256}
(cd ../lucas-38-1214 && sha256sum -c --quiet checkpoints/{strict,final,extended}.sha256)
if test -s checkpoints/read.sha256 && sha256sum -c --quiet checkpoints/read.sha256;then
  echo "已恢复检查点观察"
  exit 0
fi
m=LucasRayRead
(cd lean && /usr/bin/time -f '%e %M' -o ../logs/read.lean.time timeout 180 \
  lean -j2 -M11000 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "../build/$m.olean" "$m.lean") >logs/read.strict 2>&1
timeout 180 leanchecker -v "$m" >logs/read.replay 2>&1
grep -q "replaying $m" logs/read.replay
{
  echo "import $m"
  awk '/^theorem / {print "#print axioms LucasRayRead."$2}' "lean/$m.lean"
} >tmp/ReadAudit.lean
lean -j2 -DwarningAsError=true tmp/ReadAudit.lean >logs/read.audit
test "$(wc -l <logs/read.audit)" = 3
if grep -Ev 'does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]' logs/read.audit;then exit 1;fi
/usr/bin/time -f '%e %M' -o logs/read.py.time timeout 300 python3 -B lean/lucas_ray_read.py >logs/read.out
sha256sum checkpoints/final.sha256 lean/lucas_ray_read.{sh,py} "lean/$m.lean" "build/$m.olean" \
  ../lucas-38-1214/lean/lucas_blend_splice.py tmp/ReadAudit.lean \
  logs/read.{strict,replay,audit,out,lean.time,py.time} >tmp/read.sha256
sha256sum -c --quiet tmp/read.sha256
mv tmp/read.sha256 checkpoints/read.sha256
cat logs/read.{audit,out,lean.time,py.time}
sha256sum checkpoints/read.sha256
