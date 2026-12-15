#!/usr/bin/env bash
# 仅复核 D2 及其依赖，共用同一套构建与重放流程。
set -euo pipefail
exec bash "$(dirname "$0")/../bit-race-d3/check.sh" --d2 "$@"
