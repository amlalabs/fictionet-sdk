import TcpLayerTopCloseArrivePeerFinResidualSlotRows
import TcpLayerTopCloseArrivePeerFinResidualTimers
import TcpLayerTopCloseArrivePeerFinResidualRecvFields
import TcpLayerTopCloseArrivePeerFinResidualOpenFields
import TcpLayerTopCloseArrivePeerFinResidualBurstLists
import TcpLayerTopCloseArrivePeerFinResidualRowMatch
import TcpLayerTopCloseArrivePeerFinResidualPin
import TcpLayerTopCloseArrivePeerFinResidualEcn
import TcpLayerTopCloseArrivePeerFinResidualNonAdv
import TcpLayerTopCloseArrivePeerFinResidualBareFields
import TcpLayerTopCloseArrivePeerFinResidualFinWait2
import TcpLayerTopCloseArrivePeerFinResidualAdvAck
import TcpLayerTopCloseArrivePeerFinResidualCloseWaitDup
import TcpLayerTopCloseArrivePeerFinResidualCongSync
import TcpLayerTopCloseArrivePeerFinResidualEstBareAdv
import TcpLayerTopCloseArrivePeerFinResidualRtoEst
import TcpLayerTopCloseArrivePeerFinResidualEstBareNonAdv
import TcpLayerTopCloseArrivePeerFinResidualFinWait1
import TcpLayerTopCloseArrivePeerFinResidualLeafFields
import TcpLayerTopCloseArrivePeerFinResidualLeaf

/-! # Discharging `PeerFinGoInputsResidual` for open-data peer-`<FIN>` arrivals

Discharges the remaining `ProcRowOk`, `RowMatchesInc`, and `AdvReactionOk` / `ReactionStep`
obligations inside `TcpLayerTopCloseArrivePeerFinInputs.PeerFinGoInputsResidual` across open-data
peer-`<FIN>` arrivals (`CloseWait` duplicate `<FIN>`, `Established` bare in-order `<FIN>` on
advancing/same/old ACK, `FinWait2 → TimeWait`, and `FinWait1 → Closing / TimeWait`):

2. **Unified open-data peer-`<FIN>` `ProcRowOk` & `RowMatchesInc` infrastructure**:
   - `peerFin_slot_rows`, `peerFin_send_window`, `peerFin_send_max_le_buf_and_fin_wf`:
     discharges all 13 ACK-stage `slot_wf` clauses, send window bound, `send_max_le_buf`,
     and `fin_wf` directly from `FinTailKeep c2 c'` and `arrive_ack_with`.
   - `peerFin_closeWait_dup_timers`, `peerFin_bare_in_order_timers`: discharges
     `ColdMaskSound c'`, all 10 `NotBeforeInv` timer clauses (`rto_floor`, `persist_floor`,
     `persist_at_una`, `time_wait_exact`/`time_wait_only`, `user_timeout_valid`,
     `idle_positive_and_eligible`, `idle_deadlines_exact`, `timers_wake_eq`), `from_tw_clear`,
     and all 9 `slot_wf` timer/clock clauses.
   - `peerFin_ts_sync`, `peerFin_closeWait_dup_recv_fields`, `peerFin_bare_recv_fields`,
     `peerFin_log_and_send_fields`, `PeerFinOpenFields`, `peerFin_rowMatchesInc`,
     `peerFin_procRowOk_of_open`: discharges all 34 outer `ProcRowOk` fields (including
     `gen_mono`, `ack_deadline_armed` via `c'.ack_owed = true ∧ c'.owes = true`,
     `unacked_rto_armed`, `pending_report_pullable`) and 49/59 `RowMatchesInc` fields
     (all 33 log fields, all 5 receive fields, `no_pending_obl`, `ts_sync`, `snd_sync`,
     `state_sync`, `tw_*`, `written_eq`, `send_buf_bytes`, `sent_before`,
     `ack_allowance_sync`, `ack_timer_unacked`, `syn_probe_unanswered`, `settings_reads`,
     `crossing_offers`).
3. **Per-slice discharges of `PeerFinOpenFields` & `AdvReactionOk` / `ReactionStep`**:
   - **Non-advancing ACK shared bundle** (`peerFin_nonAdv_advReactionOk`,
     `peerFin_nonAdv_rto_last_karn_urgent`): unconditionally discharges `AdvReactionOk`
     (with `optRtt = none, optUrg = none, optCong = none, emitCwndRed = false`),
     `ReactionStep ... []`, `Fld.rto_sync`, `Fld.last_send_rto`, `Fld.karn_sync`, and
     `Fld.urgent_sync` whenever `ack.val ≤ c.send.una.val`.
   - **`FinWait2 → TimeWait`** (`TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`, `peerFin_finWait2_procRowOk`):
     proves `c.send.una = c.send.max` (hence `ack ≤ c.send.una` always), discharging
     `AdvReactionOk`, `ReactionStep`, all 34 outer `ProcRowOk` fields, and 56/59
     `RowMatchesInc` fields (including `alive_sync`, `retrans_sync`,
     `retrans_timer_ge_lastSend`, `rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync`,
     `time_wait_exact`).
   - **`Established` bare in-order advancing ACK** (`peerFin_est_bare_adv_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus `cong_sync` (all 4 paths),
     `retrans_sync`, `last_send_rto`, `retrans_timer_ge_lastSend`, and `urgent_sync`
     (55/59 `RowMatchesInc` fields).
   - **`Established` bare in-order same-ACK** (`peerFin_est_bare_same_ack_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus `cong_sync`, `rto_sync`,
     `last_send_rto`, `karn_sync`, `urgent_sync`, and `retrans_timer_ge_lastSend`
     (56/59 `RowMatchesInc` fields) and `AdvReactionOk` when quiet.
   - **`Established` bare in-order old-ACK** (`peerFin_est_bare_old_ack_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus `rto_sync`, `last_send_rto`,
     `karn_sync`, `urgent_sync`, and `AdvReactionOk` when quiet (53/59 `RowMatchesInc` fields).
   - **`CloseWait` duplicate `<FIN>`** (`peerFin_closeWait_dup_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus unconditional `owed_sync` and
     50/59 `RowMatchesInc` fields (54/59 + `AdvReactionOk` on non-advancing ACK).
   - **`FinWait1` bare in-order `<FIN>`** (`peerFin_finWait1_bare_state_sync`):
     discharges `FinWait1 → Closing` and `FinWait1 → TimeWait` (`StateSyncAt`, `TwEntered`,
     `TwExactAt`) via `finWait1_fin_closing` and `finWait1_fin_timeWait`.
4. **Minimal `PeerFinGoLeafResidual` & drop-in `peerFin_arrival_plus_of_leaf`**:
   - Exports `PeerFinGoLeafResidual`, `peerFinGoInputsResidual_of_leaf`,
     `peerFinGoPlusStep_of_leaf`, `peerFin_arrival_quiet_plus_of_leaf`, and
     `peerFin_arrival_plus_of_leaf`.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArrivePeerFinResidualSlotRows`: the 13 ACK-stage slot_wf clauses, the send window, send_max_le_buf and fin_wf
- `TcpLayerTopCloseArrivePeerFinResidualTimers`: the timer and clock clauses (NotBeforeInv, ColdMaskSound, slot_wf timers) after the ACK stage
- `TcpLayerTopCloseArrivePeerFinResidualRecvFields`: Timestamps sync and the receive fields of the duplicate and bare in-order FIN
- `TcpLayerTopCloseArrivePeerFinResidualOpenFields`: the PeerFinOpenFields bundle, sent_before and the send buffer
- `TcpLayerTopCloseArrivePeerFinResidualBurstLists`: burst entry and reaction list lemmas
- `TcpLayerTopCloseArrivePeerFinResidualRowMatch`: CUBIC sync, RowMatchesInc, ECN hold clock, retransmit armed and ProcRowOk from a match
- `TcpLayerTopCloseArrivePeerFinResidualPin`: the pinned reaction, congestion and cwnd-reduction values of the leaf
- `TcpLayerTopCloseArrivePeerFinResidualEcn`: the ECN state on an accepted peer FIN (tail, advancing, entry and non-advancing)
- `TcpLayerTopCloseArrivePeerFinResidualNonAdv`: the non-advancing ACK bundle: AdvReactionOk, RTO, Karn and urgent fields
- `TcpLayerTopCloseArrivePeerFinResidualBareFields`: owed ACK, Timestamps, probes and outstanding data on a bare in-order FIN
- `TcpLayerTopCloseArrivePeerFinResidualFinWait2`: FIN-WAIT-2 to TIME-WAIT: ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualAdvAck`: advancing ACK stage facts: sequence ranges, ACK stage, entry epoch
- `TcpLayerTopCloseArrivePeerFinResidualCloseWaitDup`: CLOSE-WAIT duplicate FIN: owed sync, Timestamps and probes, ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualCongSync`: Fld.cong_sync and ReactionStep on a bare ESTABLISHED FIN
- `TcpLayerTopCloseArrivePeerFinResidualEstBareAdv`: ESTABLISHED bare in-order FIN on an advancing ACK: ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualRtoEst`: the RTO estimate after a general peer FIN receive (other_fin)
- `TcpLayerTopCloseArrivePeerFinResidualEstBareNonAdv`: ESTABLISHED bare in-order FIN on a non-advancing ACK: ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualFinWait1`: FIN-WAIT-1 to CLOSING or TIME-WAIT: state sync and ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualLeafFields`: the PeerFinGoLeafResidual fields the slices leave open
- `TcpLayerTopCloseArrivePeerFinResidualLeaf`: the drop-in assembly of PeerFinGoInputsResidual from the leaf residual
-/
