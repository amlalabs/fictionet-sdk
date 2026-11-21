#!/bin/bash
# Checks the RFC acceptance file of the Lean package in the current folder,
# after `lake build --wfail` has built the package: builds the modules
# Acceptance.lean imports, then runs it with warnings as errors.
# Exits 0 when the package has no Acceptance.lean. See ../README.md.
set -uo pipefail
[ -f Acceptance.lean ] || exit 0
mods=()
while read -r mod; do
  case "${mod%%.*}" in
    Init | Lean | Std | Lake) ;;
    *) mods+=("+$mod") ;;
  esac
done < <(sed -n 's/^import[[:space:]]\+\([A-Za-z0-9_.]\+\).*/\1/p' Acceptance.lean)
echo "acceptance: lake build --wfail ${mods[*]}"
lake build --wfail "${mods[@]}" || exit $?
echo 'acceptance: lake env lean -DwarningAsError=true Acceptance.lean'
lake env lean -DwarningAsError=true Acceptance.lean
