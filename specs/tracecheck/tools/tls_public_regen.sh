#!/bin/bash
# Turn public TLS captures (tls_capture.py --sites tools/tls_sites.txt) into
# TlsTrace/Traces/Public/<Site>.lean and Http1Trace/Traces/<Site>.lean.
# Usage: tls_public_regen.sh <capture-dir> [<tls-verdict-log> <http1-verdict-log>]
#   Without a verdict log the modules print their verdicts and failures
#   (#eval); build them and pass their build output to write the theorems.
set -euo pipefail

tools=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd -- "$tools/.." && pwd)
captures=$1
tls_verdicts=() http_verdicts=()
[ "$#" -ge 3 ] && tls_verdicts=(--verdicts "$2") && http_verdicts=(--verdicts "$3")

mkdir -p "$pkg/TlsTrace/Traces/Public" "$pkg/Http1Trace/Traces"
grep -v '^#' "$tools/tls_sites.txt" | grep . | while read -r site host scenarios; do
  names=()
  for scenario in Keep Hrr Resume Keyupdate H2 Badsuite Badname Expect; do
    found=$(find "$captures" -mindepth 1 -maxdepth 2 -type d -name "$site$scenario" | head -1)
    [ -n "$found" ] && names+=("$(basename "$found")")
  done
  [ "${#names[@]}" -gt 0 ] || continue
  dir=$(dirname "$(find "$captures" -mindepth 1 -maxdepth 2 -type d -name "${names[0]}" | head -1)")
  module=${site^}
  python3 -I "$tools/tls_to_lean.py" "$dir" "$pkg/TlsTrace/Traces/Public/$module.lean" \
    --module "Public.$module" --names "$(IFS=,; echo "${names[*]}")" "${tls_verdicts[@]}"
done
python3 -I "$tools/http1_to_lean.py" "$captures" "$pkg/Http1Trace/Traces" \
  --sites "$tools/tls_sites.txt" "${http_verdicts[@]}"
