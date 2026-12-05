#!/usr/bin/env bash
# 在本地复跑 11 个模块的守卫脚本。
# 用法：LEAN_CHECK=/path/to/lean_check.sh bash verify.sh
# lean_check.sh 需接受：lean_check.sh <Module>.lean -o <输出 olean 路径>
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
LEAN_CHECK=${LEAN_CHECK:-$root/lean_check.sh}
if [[ ! -f $LEAN_CHECK ]]; then
  echo "找不到 lean_check.sh：请设置 LEAN_CHECK 指向你的守卫脚本" >&2
  exit 2
fi
run=$(mktemp -d "$root/run.XXXXXX")
mkdir -p "$run/src" "$run/logs"
cp "$root"/*.lean "$run/src/"
cd "$run"
sha256sum src/*.lean > input.sha256
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by' src/*.lean; then
  echo "源码含禁用关键字" >&2
  exit 1
fi
mkdir -p src/.lake/build/lib/lean
cd src
for m in RouteA SpectralZetaCore ShellSum SpectralZetaComplete ZetaGrowth \
         GammaLower SpectralTail MellinContinuation RouteBParams HeatGrowth LiteratureGrowth; do
  bash "$LEAN_CHECK" "$m.lean" -o .lake/build/lib/lean/"$m".olean
  test -s ".lake/build/lib/lean/$m.olean"
done
cd ..
sha256sum -c input.sha256
printf 'ALL ELEVEN MODULES OK\n'
