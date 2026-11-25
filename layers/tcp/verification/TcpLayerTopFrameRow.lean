import TcpLayerTopFrameFields

/-! # What each field of `RowMatchesInc` reads of the row (`TcpLayerTopFrameRow`)

`Part`: the parts of a `conn.Conn` row that some field of `RowMatchesInc`
reads. Most are one row field; a part groups fields that the same
`RowMatchesInc` fields read together (`sendWl` is SND.WL1 and SND.WL2,
`ecnState` the ECN flags other than `enabled`, `sendColdLoss` the loss
episode bookkeeping). `Part.Same p row row'` says `row'` keeps part `p` of
`row`: equal, except `now`, which only has to grow (every field reads the
row's clock only through upward-closed facts: `sent_le_now` and `ts_sync`).

`Fld.rowReads f`: the parts field `f` reads. `Fld.row_frame`: a field holds
for `row'` against the same log when it holds for `row` and `row'` keeps every
part it reads. Lean checks each `rowReads` list: a part left out of it makes
`row_frame` fail for that field.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- A part of a row read by some field of `RowMatchesInc`. -/
inductive Part where
  | state | ends | bound | now | opened | reopenFromTw | agreed | offerTs
  | ecnEnabled | ecnState
  | sendIss | sendUna | sendNext | sendMax | sendWindow | sendWl | sendMaxWindow | sendFin
  | sendBuffer
  | recvNext | recvEdge | recvIrs | recvFin | recvBuffer | recvEarly | recvUrgent | recvUnack
  | recvColdUrgent | recvColdTs
  | sendColdTs | sendColdLoss | sendColdUrgent
  | rxAckWindow | tsRecent | lastAckSent | ackOwed
  | nagle | ccAlgorithm | retransLimits | retransState | userTimeoutMs | keepAliveMs
  | reportsEnabled | tos | hopLimit
  | congestion | timersRetransmit
  | probesUnanswered | idle | lastHeard | keepAliveFrom | probeAnswered | outstandingSince
  | rtt | karn
  deriving DecidableEq, Repr

/-- `row'` keeps part `p` of `row`. -/
def Part.Same {Bf Rn : Type} : Part → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .state, r, r' => r'.state = r.state
  | .ends, r, r' => r'.ends = r.ends
  | .bound, r, r' => r'.bound = r.bound
  | .now, r, r' => r.now.val ≤ r'.now.val
  | .opened, r, r' => r'.opened = r.opened
  | .reopenFromTw, r, r' => r'.reopen.from_tw = r.reopen.from_tw
  | .agreed, r, r' => r'.agreed = r.agreed
  | .offerTs, r, r' => r'.offer_timestamps = r.offer_timestamps
  | .ecnEnabled, r, r' => r'.ecn.enabled = r.ecn.enabled
  | .ecnState, r, r' =>
    r'.ecn.ece_owed = r.ecn.ece_owed ∧ r'.ecn.cwr_owed = r.ecn.cwr_owed ∧
    r'.ecn.reduced_until = r.ecn.reduced_until ∧ r'.ecn.timer_hold = r.ecn.timer_hold
  | .sendIss, r, r' => r'.send.iss = r.send.iss
  | .sendUna, r, r' => r'.send.una = r.send.una
  | .sendNext, r, r' => r'.send.next = r.send.next
  | .sendMax, r, r' => r'.send.max = r.send.max
  | .sendWindow, r, r' => r'.send.window = r.send.window
  | .sendWl, r, r' => r'.send.wl1 = r.send.wl1 ∧ r'.send.wl2 = r.send.wl2
  | .sendMaxWindow, r, r' => r'.send.max_window = r.send.max_window
  | .sendFin, r, r' => r'.send.fin = r.send.fin
  | .sendBuffer, r, r' => r'.send.buffer = r.send.buffer
  | .recvNext, r, r' => r'.recv.next = r.recv.next
  | .recvEdge, r, r' => r'.recv.edge = r.recv.edge
  | .recvIrs, r, r' => r'.recv.irs = r.recv.irs
  | .recvFin, r, r' => r'.recv.fin = r.recv.fin
  | .recvBuffer, r, r' => r'.recv.buffer = r.recv.buffer
  | .recvEarly, r, r' => r'.recv.early = r.recv.early
  | .recvUrgent, r, r' => r'.recv.urgent = r.recv.urgent
  | .recvUnack, r, r' => r'.recv.unacknowledged = r.recv.unacknowledged
  | .recvColdUrgent, r, r' =>
    r'.recv_cold.urgent_signaled = r.recv_cold.urgent_signaled ∧
    r'.recv_cold.consumed = r.recv_cold.consumed
  | .recvColdTs, r, r' => r'.recv_cold.ts_recent_at = r.recv_cold.ts_recent_at
  | .sendColdTs, r, r' =>
    r'.send_cold.ts_bytes = r.send_cold.ts_bytes ∧ r'.send_cold.ts_bytes_at = r.send_cold.ts_bytes_at
  | .sendColdLoss, r, r' =>
    r'.send_cold.loss_flight = r.send_cold.loss_flight ∧
    r'.send_cold.ep_seg_budget = r.send_cold.ep_seg_budget ∧
    r'.send_cold.ep_seg_sent = r.send_cold.ep_seg_sent ∧
    r'.send_cold.ep_round_end = r.send_cold.ep_round_end ∧
    r'.send_cold.prev_loss_start = r.send_cold.prev_loss_start ∧
    r'.send_cold.prev_loss_end = r.send_cold.prev_loss_end
  | .sendColdUrgent, r, r' =>
    r'.send_cold.urgent = r.send_cold.urgent ∧ r'.send_cold.urgent_active = r.send_cold.urgent_active
  | .rxAckWindow, r, r' =>
    r'.has_rx_ack_window = r.has_rx_ack_window ∧ r'.last_rx_ack_window = r.last_rx_ack_window
  | .tsRecent, r, r' => r'.ts_recent = r.ts_recent
  | .lastAckSent, r, r' => r'.last_ack_sent = r.last_ack_sent
  | .ackOwed, r, r' => r'.ack_owed = r.ack_owed
  | .nagle, r, r' => r'.nagle = r.nagle
  | .ccAlgorithm, r, r' => r'.cc.algorithm = r.cc.algorithm
  | .retransLimits, r, r' => r'.retrans.r1_ms = r.retrans.r1_ms ∧ r'.retrans.r2_ms = r.retrans.r2_ms
  | .retransState, r, r' =>
    r'.retrans.una_since = r.retrans.una_since ∧ r'.retrans.probe_since = r.retrans.probe_since ∧
    r'.retrans.r1_advised = r.retrans.r1_advised
  | .userTimeoutMs, r, r' => r'.user_timeout_ms = r.user_timeout_ms
  | .keepAliveMs, r, r' => r'.keep_alive_ms = r.keep_alive_ms
  | .reportsEnabled, r, r' => r'.reports.enabled = r.reports.enabled
  | .tos, r, r' => r'.tos = r.tos
  | .hopLimit, r, r' => r'.hop_limit = r.hop_limit
  | .congestion, r, r' => r'.congestion = r.congestion
  | .timersRetransmit, r, r' => r'.timers.retransmit = r.timers.retransmit
  | .probesUnanswered, r, r' => r'.probes_unanswered = r.probes_unanswered
  | .idle, r, r' => r'.idle = r.idle
  | .lastHeard, r, r' => r'.last_heard = r.last_heard
  | .keepAliveFrom, r, r' => r'.keep_alive_from = r.keep_alive_from
  | .probeAnswered, r, r' => r'.probe_answered = r.probe_answered
  | .outstandingSince, r, r' => r'.outstanding_since = r.outstanding_since
  | .rtt, r, r' => r'.rtt = r.rtt
  | .karn, r, r' => r'.karn = r.karn

/-- Every part in `ps` is kept from `row` to `row'`. -/
def RowAgree {Bf Rn : Type} (ps : List Part) (row row' : conn.Conn Bf Rn) : Prop :=
  ∀ p ∈ ps, p.Same row row'

/-- Every part is kept by a row and itself. -/
theorem Part.same_refl {Bf Rn : Type} (p : Part) (row : conn.Conn Bf Rn) : p.Same row row := by
  cases p <;> simp [Part.Same]

/-- Keeping parts composes. -/
theorem Part.same_trans {Bf Rn : Type} (p : Part) {r1 r2 r3 : conn.Conn Bf Rn}
    (h1 : p.Same r1 r2) (h2 : p.Same r2 r3) : p.Same r1 r3 := by
  cases p <;> simp only [Part.Same] at h1 h2 ⊢ <;>
    first
    | omega
    | simp only [h2, h1]

/-- The parts of the row field `f` reads. -/
def Fld.rowReads : Fld → List Part
  | .in_names | .not_ended | .not_awaiting_rst | .not_pending_abort | .no_abort_call
  | .no_owed_rst | .no_pending_obl | .our_syns_ws | .path_room => []
  | .sent_le_now => [.now]
  | .pair_eq => [.state, .ends]
  | .phase_eq => [.state, .sendIss, .sendMax]
  | .listening_eq | .syn_recv_not_resumed | .live_sync | .state_sync => [.state]
  | .listen_sync => [.state, .bound, .ends]
  | .syn_sent_syns => [.state, .agreed, .offerTs, .ecnEnabled]
  | .syn_recv_passive => [.state, .opened, .reopenFromTw]
  | .syn_recv_reopened => [.state, .reopenFromTw]
  | .syn_recv_listen_carried => [.state, .opened, .reopenFromTw, .bound, .ends]
  | .agreed_scaling_sync | .receive_mss_ok => [.state, .agreed]
  | .fin_called_iff | .fin_in_closing | .fin_sent_iff => [.state, .sendFin]
  | .snd_sync =>
    [.state, .sendIss, .sendMax, .sendUna, .sendMaxWindow, .sendWl, .sendWindow]
  | .unsent_syn_no_syns => [.state, .sendMax, .sendIss]
  | .rcv_sync => [.state, .recvNext, .recvFin, .recvEdge, .recvEarly]
  | .rx_ack_window_sync => [.state, .rxAckWindow]
  | .rx_urgent_sync | .rx_urgent_floor =>
    [.state, .recvFin, .recvColdUrgent, .recvUrgent, .recvIrs]
  | .agreed_sync => [.state, .agreed, .ends]
  | .ts_sync =>
    [.state, .agreed, .sendColdTs, .now, .tsRecent, .lastAckSent, .recvColdTs, .recvNext,
      .recvEdge]
  | .settings_sync =>
    [.nagle, .ccAlgorithm, .retransLimits, .userTimeoutMs, .keepAliveMs, .reportsEnabled,
      .tos, .hopLimit, .opened]
  | .cong_sync =>
    [.state, .congestion, .agreed, .ends, .sendUna, .sendMax, .sendColdLoss, .rxAckWindow]
  | .ecn_sync => [.state, .agreed, .ecnState, .sendUna, .sendMax, .timersRetransmit]
  | .owed_sync => [.state, .ackOwed, .recvNext, .sendNext, .sendIss]
  | .syn_unacked_no_text => [.state, .sendUna, .sendIss, .sendBuffer]
  | .syn_ack_peer_sync => [.state, .sendUna, .sendIss, .recvNext]
  | .ecn_setup_syn_ack => [.state, .agreed, .sendUna, .sendIss]
  | .urgent_sync => [.state, .sendColdUrgent, .sendIss]
  | .alive_sync =>
    [.state, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom, .sendWindow, .probeAnswered]
  | .ack_allowance_sync =>
    [.state, .recvUnack, .ackOwed, .recvBuffer, .recvEdge, .recvNext, .agreed]
  | .retrans_sync =>
    [.state, .sendUna, .sendMax, .retransState, .idle, .outstandingSince, .sendWindow]
  | .rto_sync => [.state, .rtt]
  | .retrans_timer_ge_lastSend => [.state, .timersRetransmit, .sendUna, .sendMax]
  | .karn_sync => [.state, .karn, .sendUna, .sendMax, .agreed]
  | .sent_before | .written_eq => [.state, .sendUna, .sendIss, .sendBuffer, .sendMax]
  | .send_buf_bytes => [.state, .sendFin, .sendUna, .sendIss, .sendBuffer]
  | .recv_buf_bytes => [.state, .recvBuffer, .recvNext, .recvFin, .recvIrs, .recvColdUrgent]
  | .recv_early_bytes => [.state, .recvEarly, .recvBuffer, .recvNext, .recvIrs]
  | .early_above_next => [.state, .recvEarly, .recvNext]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A field holds for `row'` against the same log when it holds for `row` and
`row'` keeps every part the field reads. -/
theorem Fld.row_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree f.rowReads row row') (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l nm row' inc := by
  cases f
  case sent_le_now =>
    have enow : row.now.val ≤ row'.now.val := hs .now (by decide)
    dsimp only [Fld.holds] at h ⊢
    intro t ht
    show bytesSent inc.proto t = bytesSent inc.proto row'.now.val
    rw [h t (le_trans enow ht), h _ enow]
  case ts_sync =>
    have est : row'.state = row.state := hs .state (by decide)
    have eag : row'.agreed = row.agreed := hs .agreed (by decide)
    have ets : row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := hs .sendColdTs (by decide)
    have enow : row.now.val ≤ row'.now.val := hs .now (by decide)
    have etr : row'.ts_recent = row.ts_recent := hs .tsRecent (by decide)
    have elas : row'.last_ack_sent = row.last_ack_sent := hs .lastAckSent (by decide)
    have erts : row'.recv_cold.ts_recent_at = row.recv_cold.ts_recent_at :=
      hs .recvColdTs (by decide)
    have enx : row'.recv.next = row.recv.next := hs .recvNext (by decide)
    have eed : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide)
    dsimp only [Fld.holds] at h ⊢
    intro hft hstamps
    rw [est] at hft
    rw [eag] at hstamps
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hstamps
    refine ⟨fun hss => p1 (by rw [← est]; exact hss), by rw [ets.1]; exact p2,
      by rw [ets.2]; exact le_trans p3 enow, p4, by rw [ets.1, ets.2]; exact p5,
      by rw [ets.2]; exact p6, fun tc htc => ?_⟩
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
    refine ⟨by rw [etr]; exact q1, by rw [elas]; exact q2, by rw [erts]; exact q3,
      fun hv => ?_, by rw [elas, enx]; exact q5, by rw [eed, elas]; exact q6⟩
    have := q4 hv
    rw [erts]
    omega
  all_goals
    simp only [RowAgree, Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, Part.Same, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true] at hs
    first
    | simpa only [Fld.holds, hs, textStart, rowPhase] using h
    | simpa only [Fld.holds] using h

/-- A row that keeps every part read by `RowMatchesInc` matches the same log. -/
theorem rowMatchesInc_row_frame {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : ∀ f : Fld, RowAgree f.rowReads row row') (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm row' inc :=
  RowMatchesInc.ofFields fun f => f.row_frame (hs f) (h.field f)

end

end TcpLayerTopFrame
