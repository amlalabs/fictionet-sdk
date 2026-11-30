import TcpLayerTopDataGeneralGoOut
import TcpLayerTopDataGeneralGoStage
import TcpLayerTopDataGeneralGoText
import TcpLayerTopDataGeneralGoRecv
import TcpLayerTopDataGeneralGoUrgent
import TcpLayerTopDataGeneralGoRecvHost
import TcpLayerTopDataGeneralGoDuplicate
import TcpLayerTopDataGeneralGoKarn
import TcpLayerTopDataGeneralGoAcks
import TcpLayerTopDataGeneralGoSliceOut
import TcpLayerTopDataGeneralGoTake
import TcpLayerTopDataGeneralGoTsFrame
import TcpLayerTopDataGeneralGoTsSync
import TcpLayerTopDataGeneralGoIdle
import TcpLayerTopDataGeneralGoKeep
import TcpLayerTopDataGeneralGoAckArm
import TcpLayerTopDataGeneralGoSliceArm
import TcpLayerTopDataGeneralGoRtoArmed

/-! # The processed row of an open-row arrival: statement (`TcpLayerTopDataGeneralGo`)

`ProcOut`: what the row-level half of a `.process` arrival hands the host
step (`TcpLayerTopDataGeneralProcHost.arrive_process_step_rel`): the burst
`rest` after `procEv nm inc.pair x m`, the record's new last log `inc'` with
the host's reading of the new log, the record's ACK deadlines after the
events, and the row `row'` with every per-slot clause (`ProcRowOk`). The
report part says whether the burst queued an urgent report (`urg`).

`GoStep`: the statement of the row-level half on an ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose segment passed the
ACK check (`arrive_ack_with` answered `Go`) and ran the rest of
`arrive_open_general_with`: the receiver's decision is `.process`, it meets
`RecvOk`, and the processed row meets `ProcOut`.

`arrive_process_step_rel_of_out`: `ProcOut` and the host's actual row
writeback give the host step, including a queued urgent report when present.

`aogw_go_tail`: what `arrive_open_general_with` does after `arrive_ack_with`
answered `Go`, read from the translated body: `heard`, `note_timestamp` on an
acceptable segment with Timestamps on, the ECN steps (`tailEcn`), `arrive_text`,
and on an acceptable segment the final `owes` (`tailOwes`).

The ESTABLISHED, accepted, pre-FIN slice (a segment without RST, SYN or FIN,
with ACK, verdict `.accept`, on a row with `recv.fin = false`):

* `go_slice_recv`, `goStep_slice_recv`: the processed decision, with the CE
  mark taken when ECN is on and the out-of-order positions `arrive_text`
  leaves, meets `RecvOk`; the row `arrive_text` leaves meets the receive-side
  clauses against the log with the arrival appended.
* `go_slice_row`: with no URG, the row clauses of `ProcOut` (generation,
  ends, state, clock, deferred bit, reports, negative advice).
* `go_slice_trace`, `go_slice_reads`: with no URG and SEG.ACK = SND.UNA, the
  record's log with the arrival and no reaction meets the endpoint rules, and
  the host reads it (`ProcOut.reads`).
* `go_slice_acks`: `ProcOut.acks` from `Recoverable` and the strict historic
  timing premise of the record's log.
* `goStep_slice`, `goStep_slice_fresh`: `GoStep`'s conclusion on that
  same-ACK slice, every clause of `ProcOut` proved except `ProcRowOk` of the
  processed row, which they take. `goStep_slice_take` proves the ports of the
  extended log and the dispatch to the row's TCB from the invariant. The inputs `GoStep` does not carry (the CE
  mark read back, the pair's network, ports and dispatch, the IP layer's
  `RecvMore`) are named hypotheses. `GoStep` and `goStep_slice_take` take
  the decode `Tcp.take_general` runs on `bytes`; `segRel_of_take` gives `SegRel` and the payload bounds from it.

`ProcRowOk` of the processed row on the same-ACK slice, as far as this module
goes:

* timestamps: `arrive_text_ts_at` (the text stage keeps when TS.Recent was
  recorded), `tsSync_snoc_open_take` (RFC 7323 section 4.3: the log's
  timestamp state after the arrival matches the row `note_timestamp`
  leaves), `go_slice_ts_sync` (`RowMatchesInc.ts_sync` of the processed row);
* timers: `go_slice_keep`, `goStep_slice_timers` (`persist_floor`,
  `persist_at_una`, `time_wait_exact`, `rtt_min_floor`); `time_wait_only` and
  `timers_wake_eq` from `go_slice_keep` (the TIME-WAIT timer and far flag
  kept, the wake time exact or the timers as they were, through
  `arrive_ack_with_sync_total_persist_spec`, `heard`, `note_timestamp`, the
  ECN steps and `arrive_text`) and the old row's `NotBeforeInv`;
  `rto_floor`, `user_timeout_valid`, `idle_positive_and_eligible`,
  `idle_deadlines_exact`, `from_tw_clear` and the RTO, clock and idle-setting
  parts of `slot_wf` from `go_slice_keep` (`IdleView`, `IdleClauses`,
  `heard_on_clauses`) and the old row's invariants;
* ACK arming: `text_taken_arm`, `take_text_arm`, `arrive_text_arm`,
  `go_slice_arm`, `goStep_slice_ack_armed` (`ack_deadline_armed` and
  `ack_timer_unacked`; `arrive_ack_with` leaves the delayed-ACK timer by
  `arrive_ack_with_sync_total_persist_spec`);
`TcpLayerTopDataGeneralGoSameAckReact.same_ack_procRowOk_react` assembles
`ProcRowOk` from those.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoOut`: the statement: ProcOut, the arrival step from it, SegRel from the decode, GoStep
- `TcpLayerTopDataGeneralGoStage`: the ESTABLISHED accepted pre-FIN slice: the decision, the receive stage and the mask
- `TcpLayerTopDataGeneralGoText`: the text stage of the slice
- `TcpLayerTopDataGeneralGoRecv`: the receive tail of the slice (open and zero window)
- `TcpLayerTopDataGeneralGoUrgent`: the urgent report and the slice's row
- `TcpLayerTopDataGeneralGoRecvHost`: GoStep's receive tail on the slice
- `TcpLayerTopDataGeneralGoDuplicate`: the third duplicate ACK: history, recovery, loss trigger and fast retransmit
- `TcpLayerTopDataGeneralGoKarn`: Karn's state on the slice: third duplicate, write-back and RTT reactions
- `TcpLayerTopDataGeneralGoAcks`: the ACK deadlines of the slice's record
- `TcpLayerTopDataGeneralGoSliceOut`: the slice's endpoint log and host reading with SEG.ACK = SND.UNA, and GoStep on the slice for ProcRowOk (one module: the urgent steps restate the reads' match)
- `TcpLayerTopDataGeneralGoTake`: the slice with the ports and the dispatch proved
- `TcpLayerTopDataGeneralGoTsFrame`: the Timestamps frame through the text stage (tsKeep)
- `TcpLayerTopDataGeneralGoTsSync`: ts_sync on the slice
- `TcpLayerTopDataGeneralGoIdle`: IdleView and IdleClauses
- `TcpLayerTopDataGeneralGoKeep`: the slice keeps the idle clauses: go_slice_keep and the timers
- `TcpLayerTopDataGeneralGoAckArm`: AckKeep through the text stage and the reset paths
- `TcpLayerTopDataGeneralGoSliceArm`: the ACK deadline armed on the slice and at the host
- `TcpLayerTopDataGeneralGoRtoArmed`: the retransmission deadline and hold source armed at the host
-/
