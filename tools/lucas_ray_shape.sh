#!/usr/bin/env bash
# 只检查后补的正负方向。保留前面的检查点。
set -eu -o pipefail
source env.sh
ulimit -c 0
# 可按部署环境指定工作盘，指定后必须匹配。
if [[ -n "${EXPECTED_VOLUME_UUID:-}" ]]; then
  test "$(findmnt -nr -o UUID -T .)" = "$EXPECTED_VOLUME_UUID" || exit 1
fi
exec 9>tmp/verify.lock
flock -n 9
sha256sum -c --quiet checkpoints/{strict,final,read,LucasRayGate}.sha256
if test -s checkpoints/shape.sha256 && sha256sum -c --quiet checkpoints/shape.sha256;then
  echo "已恢复正负方向核验"
  exit 0
fi
m=LucasRayShape
(cd lean && timeout 180 lean -j2 -M11000 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "../build/$m.olean" "$m.lean") >logs/shape.strict 2>&1
timeout 180 leanchecker -v "$m" >logs/shape.replay 2>&1
grep -q "replaying $m" logs/shape.replay
{ echo "import $m"; awk '/^theorem / {print "#print axioms LucasRayShape."$2}' "lean/$m.lean"; } >tmp/ShapeAudit.lean
lean -j2 -DwarningAsError=true tmp/ShapeAudit.lean >logs/shape.audit
cat logs/shape.audit
test "$(wc -l <logs/shape.audit)" = 4
if grep -Ev 'does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]' logs/shape.audit;then exit 1;fi
sha256sum lean/lucas_ray_shape.sh checkpoints/{final,read}.sha256 "lean/$m.lean" "build/$m.olean" tmp/ShapeAudit.lean logs/shape.{audit,replay,strict} >tmp/shape.sha256
sha256sum -c --quiet tmp/shape.sha256
mv tmp/shape.sha256 checkpoints/shape.sha256
sha256sum checkpoints/shape.sha256
git hash-object "lean/$m.lean"
