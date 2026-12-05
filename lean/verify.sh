#!/usr/bin/env bash
# Local replay script for the 11 modules.
# Usage: LEAN_CHECK=/path/to/lean_check.sh bash verify.sh
# lean_check.sh must accept: lean_check.sh <Module>.lean -o <output olean path>
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
LEAN_CHECK=${LEAN_CHECK:-$root/lean_check.sh}
if [[ ! -f $LEAN_CHECK ]]; then
  echo "lean_check.sh not found: set LEAN_CHECK to your guard script" >&2
  exit 2
fi
run=$(mktemp -d "$root/run.XXXXXX")
mkdir -p "$run/src" "$run/logs"
cp "$root"/*.lean "$run/src/"
cd "$run"
sha256sum src/*.lean > input.sha256
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by' src/*.lean; then
  echo "source contains forbidden keywords" >&2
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
