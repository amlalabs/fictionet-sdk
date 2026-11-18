#!/bin/bash
# Instructions per iteration for each bench workload: perf at R and 2R
# iterations, (I(2R) - I(R)) / R, which leaves out start-up.
# Usage: measure.sh <bench binary> <workload>:<R>...
set -u
bin=$1
shift
count() {
    perf stat -x, -e instructions:u "$bin" "$1" "$2" 2>&1 >/dev/null | grep instructions | cut -d, -f1
}
printf 'workload\tR\tinstructions_R\tinstructions_2R\tper_iteration\n'
for spec in "$@"; do
    workload=${spec%%:*}
    r=${spec##*:}
    one=$(count "$workload" "$r")
    two=$(count "$workload" $((2 * r)))
    hundredths=$(( (two - one) * 100 / r ))
    per=$(printf "%d.%02d" $((hundredths / 100)) $((hundredths % 100)))
    printf '%s\t%s\t%s\t%s\t%s\n' "$workload" "$r" "$one" "$two" "$per"
done
