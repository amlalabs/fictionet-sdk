#!/bin/bash
# Checks the RFC acceptance file of the Lean package in the current folder,
# after `lake build --wfail` has built the package: builds this test
# (RfcAcceptance, in this script's folder) and the package modules
# Acceptance.lean imports, then runs it with warnings as errors, the test's
# build output added to the package's LEAN_PATH. The test is no Lake
# dependency of the package, so no package's manifest changes for it.
# Exits 0 when the package has no Acceptance.lean. See ../README.md.
set -uo pipefail
[ -f Acceptance.lean ] || exit 0
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd) || exit 2
echo "acceptance: lake build --wfail in $here"
(cd "$here" && lake build --wfail) || exit $?
mods=()
while read -r mod; do
  case "${mod%%.*}" in
    Init | Lean | Std | Lake | RfcAcceptance) ;;
    *) mods+=("+$mod") ;;
  esac
done < <(sed -n 's/^import[[:space:]]\+\([A-Za-z0-9_.]\+\).*/\1/p' Acceptance.lean)
if [ "${#mods[@]}" -gt 0 ]; then
  echo "acceptance: lake build --wfail ${mods[*]}"
  lake build --wfail "${mods[@]}" || exit $?
fi
echo 'acceptance: lean -DwarningAsError=true Acceptance.lean'
lake env bash -c 'LEAN_PATH="$LEAN_PATH:$1" exec lean -DwarningAsError=true Acceptance.lean' _ "$here/.lake/build/lib/lean"
