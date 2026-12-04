#!/bin/bash
# Checks RFC acceptance files from the SDK's root Lake workspace, where Aeneas
# and every package resolve. The arguments are package folders, from anywhere
# (default: the current folder); --all checks every Acceptance.lean in the
# tree. One `lake build --wfail` builds this test (RfcAcceptance) and every
# module the files import, then each file is run with
# `lake env lean -DwarningAsError=true`. A folder with no Acceptance.lean
# passes. Exits 1 when a file fails. See base/core/verification/README.md.
set -uo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd) || exit 2
files=()
if [ "${1:-}" = --all ]; then
  while read -r f; do files+=("$f"); done < <(cd "$root" && git ls-files '*Acceptance.lean' | grep '/Acceptance\.lean$')
else
  [ $# -gt 0 ] || set -- .
  for dir in "$@"; do
    dir=$(cd "$dir" && pwd) || exit 2
    [ -f "$dir/Acceptance.lean" ] && files+=("${dir#"$root"/}/Acceptance.lean")
  done
fi
[ "${#files[@]}" -gt 0 ] || exit 0
cd "$root" || exit 2
mods=(+RfcAcceptance)
for f in "${files[@]}"; do
  while read -r mod; do
    case "${mod%%.*}" in
      Init | Lean | Std | Lake | RfcAcceptance) ;;
      *) mods+=("+$mod") ;;
    esac
  done < <(sed -n 's/^import[[:space:]]\+\([A-Za-z0-9_.]\+\).*/\1/p' "$f")
done
mapfile -t mods < <(printf '%s\n' "${mods[@]}" | sort -u)
echo "acceptance: lake build --wfail (${#mods[@]} modules)"
lake build --wfail "${mods[@]}" || exit $?
failed=()
for f in "${files[@]}"; do
  echo "acceptance: lean -DwarningAsError=true $f"
  lake env lean -DwarningAsError=true "$f" || failed+=("$f")
done
echo "acceptance: $((${#files[@]} - ${#failed[@]})) of ${#files[@]} passed${failed[*]:+; failed: ${failed[*]}}"
[ "${#failed[@]}" -eq 0 ]
