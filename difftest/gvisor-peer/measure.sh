#!/usr/bin/env bash
# Instructions (user space, every thread) and wall time per call of each
# row, for fictionet, smoltcp and gVisor, the same way for all three:
# perf stat around the whole process at two call counts; one call is the
# difference divided by the difference in calls. Three runs each, on one
# core; prints "row stack instr/call ns/call" per run.
#
#   measure.sh WORKLOADS_BIN AGAINST_BIN GVISOR_BENCH_BIN [CORE]
set -euo pipefail
workloads=$1 against=$2 gvisor=$3 core=${4:-7}
# row: calls at the larger count (the smaller is a fifth of it).
declare -A rust_calls=([bulk]=200000 [stream]=20000 [rpc]=200000 [lifecycle]=100000 [many16]=200000 [many256]=100000)
declare -A go_calls=([bulk]=20000 [stream]=2000 [rpc]=20000 [lifecycle]=10000 [many16]=20000 [many256]=20000)
count() { # prints "instructions nanoseconds"
  local out
  out=$(perf stat -x, -e instructions:u -e duration_time -- taskset -c "$core" "$@" 2>&1 >/dev/null)
  local ins ns
  ins=$(grep 'instructions' <<<"$out" | cut -d, -f1)
  ns=$(grep 'duration_time' <<<"$out" | cut -d, -f1)
  echo "$ins $ns"
}
for row in bulk stream rpc lifecycle many16 many256; do
  bin=$workloads; [[ $row == many* ]] && bin=$against
  for stack in fictionet smoltcp gvisor; do
    for run in 1 2 3; do
      if [[ $stack == gvisor ]]; then
        n2=${go_calls[$row]}; n1=$((n2 / 5))
        read -r i1 t1 < <(count "$gvisor" "$row" "$n1")
        read -r i2 t2 < <(count "$gvisor" "$row" "$n2")
      else
        n2=${rust_calls[$row]}; n1=$((n2 / 5))
        read -r i1 t1 < <(count env FICTIONET_LOOP="$row $stack $n1" "$bin")
        read -r i2 t2 < <(count env FICTIONET_LOOP="$row $stack $n2" "$bin")
      fi
      echo "$row $stack $(( (i2 - i1) / (n2 - n1) )) $(( (t2 - t1) / (n2 - n1) ))"
    done
  done
done
