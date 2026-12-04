import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Data.Rfc
/-! # What each field of `RowMatchesInc` reads (`TcpLayerTopFrameReads`)

## The row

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
  | recvColdUrgent | recvColdTs | recvColdFin
  | sendColdTs | sendColdLoss | sendColdUrgent
  | rxAckWindow | tsRecent | lastAckSent | ackOwed
  | nagle | ccAlgorithm | retransLimits | retransState | userTimeoutMs | keepAliveMs
  | reportsEnabled | tos | hopLimit
  | congestion | cubic | repair | timersAck | timersRetransmit
  | probesUnanswered | idle | lastHeard | keepAliveFrom | keepAliveOwed | probeAnswered | outstandingSince
  | rtt | karn | settingsRead | crossing
  | probeAt | resend | recvColdLast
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
  | .offerTs, r, r' => TcpLayerUser.connSynTimestampOffer r' = TcpLayerUser.connSynTimestampOffer r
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
  | .sendBuffer, r, r' => r'.send_buffer = r.send_buffer
  | .recvNext, r, r' => r'.recv.next = r.recv.next
  | .recvEdge, r, r' => r'.recv.edge = r.recv.edge
  | .recvIrs, r, r' => r'.recv.irs = r.recv.irs
  | .recvFin, r, r' => r'.recv.fin = r.recv.fin
  | .recvBuffer, r, r' => r'.recv_buffer = r.recv_buffer
  | .recvEarly, r, r' => r'.early = r.early
  | .recvUrgent, r, r' => r'.recv.urgent = r.recv.urgent
  | .recvUnack, r, r' => r'.recv.unacknowledged = r.recv.unacknowledged
  | .recvColdUrgent, r, r' =>
    r'.recv_cold.urgent_signaled = r.recv_cold.urgent_signaled ∧
    r'.recv_cold.consumed = r.recv_cold.consumed
  | .recvColdFin, r, r' => r'.recv_cold.early_fin = r.recv_cold.early_fin
  | .recvColdTs, r, r' => r'.recv_cold.ts_recent_at = r.recv_cold.ts_recent_at
  | .sendColdTs, r, r' =>
    r'.send_cold.ts_bytes = r.send_cold.ts_bytes ∧ r'.send_cold.ts_bytes_at = r.send_cold.ts_bytes_at
  | .sendColdLoss, r, r' =>
    r'.send_cold.loss_flight = r.send_cold.loss_flight ∧
    r'.send_cold.ep_seg_budget = r.send_cold.ep_seg_budget ∧
    r'.send_cold.ep_seg_sent = r.send_cold.ep_seg_sent ∧
    r'.send_cold.ep_last_seq = r.send_cold.ep_last_seq ∧
    (r'.send_cold.ep_min_until, r'.send_cold.ep_round_until) =
    (r.send_cold.ep_min_until, r.send_cold.ep_round_until) ∧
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
  | .ccAlgorithm, r, r' => r'.settings.algorithm = r.settings.algorithm
  | .retransLimits, r, r' => r'.settings.r2_ms = r.settings.r2_ms
  | .retransState, r, r' =>
    r'.retrans.una_since = r.retrans.una_since ∧ r'.retrans.probe_since = r.retrans.probe_since ∧
    r'.retrans.r1_advised = r.retrans.r1_advised
  | .userTimeoutMs, r, r' => r'.user_timeout_ms = r.user_timeout_ms
  | .keepAliveMs, r, r' => r'.keep_alive_ms = r.keep_alive_ms
  | .reportsEnabled, r, r' => r'.settings.reports = r.settings.reports
  | .tos, r, r' => r'.tos = r.tos
  | .hopLimit, r, r' => r'.hop_limit = r.hop_limit
  | .congestion, r, r' => r'.congestion = r.congestion
  | .cubic, r, r' => r'.cc.cubic = r.cc.cubic
  | .repair, r, r' => r'.congestion.repair = r.congestion.repair
  | .timersAck, r, r' => r'.timers.ack = r.timers.ack
  | .timersRetransmit, r, r' => r'.timers.retransmit = r.timers.retransmit
  | .probesUnanswered, r, r' => r'.probes_unanswered = r.probes_unanswered
  | .idle, r, r' => r'.idle = r.idle
  | .lastHeard, r, r' => r'.last_heard = r.last_heard
  | .keepAliveFrom, r, r' =>
    r'.keep_alive_from = r.keep_alive_from ∧ r'.last_keep_alive = r.last_keep_alive
  | .keepAliveOwed, r, r' => r'.keep_alive_owed = r.keep_alive_owed
  | .probeAnswered, r, r' => r'.probe_answered = r.probe_answered
  | .outstandingSince, r, r' => r'.outstanding_since = r.outstanding_since
  | .rtt, r, r' => r'.rtt = r.rtt
  | .karn, r, r' => r'.karn = r.karn
  | .settingsRead, r, r' =>
    r'.settings.offer_timestamps = r.settings.offer_timestamps ∧
    r'.settings.challenge_limit = r.settings.challenge_limit ∧
    r'.settings.challenge_interval_ms = r.settings.challenge_interval_ms
  | .crossing, r, r' => r'.send_cold.crossing = r.send_cold.crossing
  | .probeAt, r, r' => r'.retrans.probe_at = r.retrans.probe_at
  | .resend, r, r' => r'.incarnation.resend = r.incarnation.resend
  | .recvColdLast, r, r' => r'.recv_cold.early_last = r.recv_cold.early_last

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
    | simp only [h2, h1, and_self]

/-- The parts of the row field `f` reads. -/
def Fld.rowReads : Fld → List Part
  | .in_names | .not_ended | .not_awaiting_rst | .not_pending_abort | .no_abort_call
  | .no_owed_rst | .no_pending_obl | .our_syns_ws | .path_room | .stream_closed => []
  | .sent_le_now => [.now]
  | .pair_eq => [.state, .ends]
  | .phase_eq => [.state, .sendIss, .sendMax]
  | .listening_eq | .syn_recv_not_resumed | .live_sync | .state_sync => [.state]
  | .listen_sync => [.state, .bound, .ends]
  | .syn_sent_syns => [.state, .agreed, .offerTs, .ecnEnabled, .recvBuffer]
  | .syn_recv_crossing_offer => [.state, .offerTs, .crossing]
  | .syn_recv_passive => [.state, .opened, .reopenFromTw]
  | .syn_recv_reopened => [.state, .reopenFromTw]
  | .syn_recv_listen_carried => [.state, .opened, .reopenFromTw, .bound, .ends]
  | .agreed_scaling_sync | .agreed_sack_sync | .receive_mss_ok | .crossing_offers =>
    [.state, .agreed]
  | .repair_sack_sync => [.state, .agreed, .repair]
  | .fin_called_iff | .fin_in_closing | .fin_sent_iff => [.state, .sendFin]
  | .snd_sync =>
    [.state, .sendIss, .sendMax, .sendUna, .sendMaxWindow, .sendWl, .sendWindow, .recvIrs]
  | .unsent_syn_no_syns => [.state, .sendMax, .sendIss, .sendMaxWindow, .sendWl, .recvIrs]
  | .rcv_sync => [.state, .recvNext, .recvFin, .recvEdge, .recvEarly, .recvColdFin]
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
  | .cubic_sync => [.state, .cubic, .ccAlgorithm, .congestion, .sendIss, .sendUna]
  | .ecn_sync =>
    [.state, .agreed, .ecnState, .sendUna, .sendIss, .sendMax, .sendFin, .timersRetransmit]
  | .owed_sync =>
    [.state, .ackOwed, .recvNext, .recvEdge, .sendNext, .sendIss, .sendUna, .sendMax, .resend]
  | .syn_unacked_no_text => [.state, .sendUna, .sendIss, .sendBuffer]
  | .syn_unacked_fin_sent => [.state, .sendUna, .sendIss, .sendFin]
  | .early_fin_below_edge => [.state, .recvFin, .recvEdge, .recvColdFin]
  | .syn_unacked_syn_acks => [.state, .agreed, .sendUna, .sendIss]
  | .syn_ack_ts_stamps => [.state, .agreed]
  | .syn_sent_edge => [.state, .recvNext, .recvEdge]
  | .syn_ack_ts_offer => [.state, .agreed, .sendUna, .sendIss]
  | .unacked_rx_le => [.state, .recvNext, .recvEdge]
  | .syn_ack_peer_sync => [.state, .sendUna, .sendIss, .recvNext]
  | .ecn_setup_syn_ack => [.state, .agreed, .sendUna, .sendIss]
  | .urgent_sync => [.state, .sendColdUrgent, .sendIss]
  | .alive_sync =>
    [.state, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom, .sendWindow, .probeAnswered]
  | .ack_allowance_sync =>
    [.state, .recvUnack, .ackOwed, .recvBuffer, .recvEdge, .recvNext, .agreed]
  | .ack_owed_read => [.state, .ackOwed]
  | .ack_timer_unacked => [.state, .timersAck, .recvUnack]
  | .syn_probe_unanswered => [.state, .sendUna, .sendIss, .probeAnswered]
  | .tw_una_max => [.state, .sendUna, .sendMax, .keepAliveOwed]
  | .tw_retransmit_clear => [.state, .timersRetransmit]
  | .settings_reads => [.settingsRead]
  | .retrans_sync =>
    [.state, .sendUna, .sendMax, .retransState, .idle, .outstandingSince, .sendWindow]
  | .probe_at_sync => [.state, .sendUna, .sendMax, .probeAt]
  | .rto_sync => [.state, .rtt]
  | .retrans_timer_ge_lastSend => [.state, .timersRetransmit, .sendUna, .sendMax]
  | .last_send_rto => [.state]
  | .karn_sync => [.state, .karn, .sendUna, .sendMax, .agreed]
  | .sent_before | .written_eq => [.state, .sendUna, .sendIss, .sendBuffer, .sendMax]
  | .send_buf_bytes => [.state, .sendFin, .sendUna, .sendIss, .sendBuffer]
  | .recv_buf_bytes => [.state, .recvBuffer, .recvNext, .recvFin, .recvIrs, .recvColdUrgent]
  | .recv_early_bytes => [.state, .recvEarly, .recvBuffer, .recvNext, .recvIrs]
  | .early_above_next => [.state, .recvEarly, .recvNext]
  | .kept_fin_backed => [.state, .recvEarly, .recvNext, .recvFin, .recvEdge, .recvColdFin]
  | .early_last_newest => [.state, .recvNext, .recvEarly, .recvColdLast]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- Keeping the CUBIC row fields preserves the epoch bound against the same log. -/
theorem cubicSync_of_same {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (state : HasFourTuple row'.state = HasFourTuple row.state)
    (timeWait : (row'.state = .TimeWait) = (row.state = .TimeWait))
    (cubic : row'.cc.cubic = row.cc.cubic)
    (algorithm : row'.settings.algorithm = row.settings.algorithm)
    (congestion : row'.congestion = row.congestion)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (sync : rowCubicSync row inc) : rowCubicSync row' inc := by
  simpa only [rowCubicSync, ne_eq, state, timeWait, cubic, algorithm, congestion, iss, una] using sync

private theorem tsSync_row_frame {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree (Fld.rowReads .ts_sync) row row')
    (h : Fld.holds lwB lwE l nm row inc .ts_sync) :
    Fld.holds lwB lwE l nm row' inc .ts_sync := by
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

private theorem ecnSync_row_frame {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree (Fld.rowReads .ecn_sync) row row')
    (h : Fld.holds lwB lwE l nm row inc .ecn_sync) :
    Fld.holds lwB lwE l nm row' inc .ecn_sync := by
  have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide)
  have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide)
  have emax : row'.send.max = row.send.max := hs .sendMax (by decide)
  have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
    TcpLayerTier1.eceDataEnd_congr efin emax
  simp only [RowAgree, Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Part.Same, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true] at hs
  simpa only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs] using h

private theorem ackAllowance_row_frame {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree (Fld.rowReads .ack_allowance_sync) row row')
    (h : Fld.holds lwB lwE l nm row inc .ack_allowance_sync) :
    Fld.holds lwB lwE l nm row' inc .ack_allowance_sync := by
  have e1 : row'.state = row.state := hs .state (by decide)
  have e2 : row'.recv.unacknowledged = row.recv.unacknowledged := hs .recvUnack (by decide)
  have e3 : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
  have e4 : row'.recv_buffer = row.recv_buffer := hs .recvBuffer (by decide)
  have e5 : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide)
  have e6 : row'.recv.next = row.recv.next := hs .recvNext (by decide)
  have e7 : row'.agreed = row.agreed := hs .agreed (by decide)
  dsimp only [Fld.holds, OfferOpens] at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e7]
  exact h

private theorem ackOwedRead_row_frame {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree (Fld.rowReads .ack_owed_read) row row')
    (h : Fld.holds lwB lwE l nm row inc .ack_owed_read) :
    Fld.holds lwB lwE l nm row' inc .ack_owed_read := by
  have e1 : row'.state = row.state := hs .state (by decide)
  have e2 : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
  dsimp only [Fld.holds] at h ⊢
  rw [e1, e2]
  exact h

/-- The fields `Fld.row_frame` proves case by case; the rest go through their statement. -/
def Fld.rowFrameExplicit : Fld → Bool
  | .snd_sync | .unsent_syn_no_syns | .repair_sack_sync | .sent_le_now | .syn_ack_ts_offer
  | .unacked_rx_le | .ts_sync | .ecn_sync | .probe_at_sync | .cubic_sync
  | .ack_allowance_sync | .ack_owed_read | .owed_sync | .early_last_newest => true
  | _ => false

private theorem Fld.row_frame_generic (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hx : f.rowFrameExplicit = false)
    (hs : RowAgree f.rowReads row row') (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l nm row' inc := by
  cases f <;> try exact absurd hx (by decide)
  all_goals
    first
    | exact h
    | simp only [RowAgree, Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, Part.Same, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true] at hs
      simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
        rowRepairHistory, keptPeerFin, hs, textStart, rowPhase, OfferOpens] using h

/-- A field holds for `row'` against the same log when it holds for `row` and
`row'` keeps every part the field reads. -/
theorem Fld.row_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree f.rowReads row row') (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l nm row' inc := by
  cases hx : f.rowFrameExplicit
  · exact Fld.row_frame_generic f hx hs h
  cases f
  case snd_sync =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have e3 : row'.send.max = row.send.max := hs .sendMax (by decide)
    have e4 : row'.send.una = row.send.una := hs .sendUna (by decide)
    have e5 : row'.send.max_window = row.send.max_window := hs .sendMaxWindow (by decide)
    have e6 : row'.send.wl1 = row.send.wl1 ∧ row'.send.wl2 = row.send.wl2 := hs .sendWl (by decide)
    have e7 : row'.send.window = row.send.window := hs .sendWindow (by decide)
    have e8 : row'.recv.irs = row.recv.irs := hs .recvIrs (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [e1, e2, e3, e4, e5, e6.1, e6.2, e7, e8]
    exact h
  case owed_sync =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
    have e3 : row'.recv.next = row.recv.next := hs .recvNext (by decide)
    have e4 : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide)
    have e5 : row'.send.next = row.send.next := hs .sendNext (by decide)
    have e6 : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have e7 : row'.send.una = row.send.una := hs .sendUna (by decide)
    have e8 : row'.send.max = row.send.max := hs .sendMax (by decide)
    have e9 : row'.incarnation.resend = row.incarnation.resend := hs .resend (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    exact h
  case unsent_syn_no_syns =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have e3 : row'.send.max = row.send.max := hs .sendMax (by decide)
    have e5 : row'.send.max_window = row.send.max_window := hs .sendMaxWindow (by decide)
    have e6 : row'.send.wl1 = row.send.wl1 ∧ row'.send.wl2 = row.send.wl2 := hs .sendWl (by decide)
    have e8 : row'.recv.irs = row.recv.irs := hs .recvIrs (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [e1, e2, e3, e5, e6.1, e6.2, e8]
    exact h
  case repair_sack_sync =>
    have state : row'.state = row.state := hs .state (by decide)
    have agreed : row'.agreed = row.agreed := hs .agreed (by decide)
    have repair : row'.congestion.repair = row.congestion.repair := hs .repair (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [state, agreed, repair]
    exact h
  case sent_le_now =>
    have enow : row.now.val ≤ row'.now.val := hs .now (by decide)
    dsimp only [Fld.holds] at h ⊢
    intro t ht
    show bytesSent inc.proto t = bytesSent inc.proto row'.now.val
    rw [h t (le_trans enow ht), h _ enow]
  case syn_ack_ts_offer =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.agreed = row.agreed := hs .agreed (by decide)
    have e3 : row'.send.una = row.send.una := hs .sendUna (by decide)
    have e4 : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [e1, e2, e3, e4]
    exact h
  case unacked_rx_le =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.recv.next = row.recv.next := hs .recvNext (by decide)
    have e3 : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [e1, e2, e3]
    exact h
  case ts_sync => exact tsSync_row_frame hs h
  case early_last_newest =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.recv.next = row.recv.next := hs .recvNext (by decide)
    have e3 : row'.early = row.early := hs .recvEarly (by decide)
    have e4 : row'.recv_cold.early_last = row.recv_cold.early_last := hs .recvColdLast (by decide)
    dsimp only [Fld.holds, EarlyLastNewest] at h ⊢
    rw [e1, e2, e3, e4]
    exact h
  case ack_allowance_sync => exact ackAllowance_row_frame hs h
  case ack_owed_read => exact ackOwedRead_row_frame hs h
  case ecn_sync => exact ecnSync_row_frame hs h
  case probe_at_sync =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.send.una = row.send.una := hs .sendUna (by decide)
    have e3 : row'.send.max = row.send.max := hs .sendMax (by decide)
    have e4 : row'.retrans.probe_at = row.retrans.probe_at := hs .probeAt (by decide)
    dsimp only [Fld.holds, ProbeAtSync] at h ⊢
    rw [e1, e2, e3, e4]
    exact h
  case cubic_sync =>
    have kept : row'.state = row.state ∧ row'.cc.cubic = row.cc.cubic ∧
        row'.settings.algorithm = row.settings.algorithm ∧ row'.congestion = row.congestion ∧
        row'.send.iss = row.send.iss ∧ row'.send.una = row.send.una := by
      simpa only [RowAgree, Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, Part.Same] using hs
    obtain ⟨state, cubic, algorithm, congestion, iss, una⟩ := kept
    exact cubicSync_of_same (congrArg HasFourTuple state)
      (congrArg (fun s => s = .TimeWait) state) cubic algorithm congestion iss una h
  all_goals exact absurd hx (by decide)

/-- A row that keeps every part read by `RowMatchesInc` matches the same log. -/
theorem rowMatchesInc_row_frame {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : ∀ f : Fld, RowAgree f.rowReads row row') (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm row' inc :=
  rowMatchesInc_ofFields fun f => f.row_frame (hs f) (rowMatchesInc_field h f)

end

end TcpLayerTopFrame


/-! ## What each field of `RowMatchesInc` reads of the logs

A step appends events `sfx` to the own events of a record's last log `inc`
(`Inc.appendOwn`) and events to the call log (`l` to `l'`). The fields of
`RowMatchesInc` read the logs only through a few observers. `Obs` groups
them; `Obs.Kept o nm l inc l' sfx` says the step keeps group `o`. A step
that also swaps the Agreed goes to a log `inc'` of its own;
`Obs.KeptTo o nm l inc l' inc'` says it keeps group `o`, each observer read
under `inc'`'s Agreed after the step and `inc`'s before:

* `names`: every record name stays named; `awaits`: record `nm`'s awaited
  bound is unchanged.
* `live`: the log stays live (not ended, not awaiting the RST close, no
  pending abort, no ABORT call, the connection live).
* `owed`, `obl`: the owed replies are unchanged; no pending endpoint
  obligation stays so.
* `bytesSent`, `phase`, `calls` (the user-call observers: LISTEN state,
  CLOSE, the per-connection settings), `syns` (the SYN observers and
  ESTABLISHED), `stateFlags` (TIME-WAIT, CLOSING, LAST-ACK, our FIN acked),
  `snd` (send state, our FIN, the octets sent, the octets acknowledged),
  `streams` (the send and receive streams, urgent end), `rcv` (receive
  state and the octets received), `rxProc` (processed arrivals),
  `alive` (keep-alive), `rto` (RTO and last send), `ackAllowance`: the
  observers are unchanged.
* `sentAcks`, `stall`: kept with the condition each field uses (the
  receive state's RCV.NXT; an outstanding position); `ts`: the timestamp
  state stays present and keeps TS.Recent, Last.ACK.sent, its record time and
  its validity (a sent segment moves only its last-segment time).
* `pfx`: the endpoint log only grows at its end.
* `pathRoom`, `listenLog`, `listenCarried`: the path MTU floor and the
  LISTEN log facts are kept.
* `settingsRead`: the future Timestamps offer and the challenge ACK limit
  and interval are unchanged.
* `congF`, `ecnF`, `karnF`: the congestion, ECN and Karn fields, whose
  statements quantify over log indices, are kept for every row.

Each group's `Kept` composes (`Obs.Kept.trans`), so the events of a step can
be taken one at a time. `Fld.logReads f`: the groups field `f` reads.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The log `inc` with `sfx` appended to its own events. -/
def Inc.appendOwn (inc : Inc Msg) (sfx : List (Ev Msg)) : Inc Msg :=
  { inc with own := inc.own ++ sfx }

@[simp] theorem appendOwn_agreed (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).agreed = inc.agreed := rfl

@[simp] theorem appendOwn_start (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).start = inc.start := rfl

@[simp] theorem appendOwn_pair (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).pair = inc.pair := rfl

@[simp] theorem appendOwn_carried (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).carried = inc.carried := rfl

theorem appendOwn_log (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).log = inc.log ++ sfx := by
  show inc.carried ++ (inc.own ++ sfx) = (inc.carried ++ inc.own) ++ sfx
  rw [List.append_assoc]

theorem appendOwn_entries (inc : Inc Msg) (sfx : List (Ev Msg)) :
    entries (Inc.appendOwn inc sfx).log = entries inc.log ++ entries sfx := by
  rw [appendOwn_log, TcpLayerTopDataRfc.entries_append]

theorem appendOwn_proto (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).proto = inc.proto ++ proj (entries sfx) := by
  show proj (entries (Inc.appendOwn inc sfx).log) = proj (entries inc.log) ++ proj (entries sfx)
  rw [appendOwn_entries, TcpLayerTopDataRfc.proj_append]

theorem appendOwn_nil (inc : Inc Msg) : Inc.appendOwn inc [] = inc := by
  cases inc; simp [Inc.appendOwn]

theorem appendOwn_appendOwn (inc : Inc Msg) (s1 s2 : List (Ev Msg)) :
    Inc.appendOwn (Inc.appendOwn inc s1) s2 = Inc.appendOwn inc (s1 ++ s2) := by
  simp [Inc.appendOwn, List.append_assoc]

/-- The receive-window facts `rcv_sync` states of the ACKs sent, against
RCV.NXT `n` and the right edge `e`. -/
def SentAcksOk (a : Agreed) (p : List Event) (n e : Nat) : Prop :=
  (∀ w ∈ sentAcks a p, ∀ y,
    le32 (UInt32.ofNat n) y = true →
    inRange32 w.1 w.2 y = true →
    inRange32 (UInt32.ofNat n) (e - n) y = true) ∧
  (∀ sa ∈ TcpProtoSpec.sentAcks a p, ∀ w,
    TcpProtoSpec.remainingWindow (UInt32.ofNat n) sa = some w →
    w.1 = UInt32.ofNat n ∧ w.2 ≤ e - n)

/-- The LISTEN facts `listen_sync` states of the logs, for the bound `b` and
the local port `port`. -/
def ListenLog (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg)
    (b : Option AddressesRoutes.Address) (port : UInt16) : Prop :=
  listens inc.log = true ∧
  listening (entries inc.log) = true ∧
  inc.proto = [] ∧
  awaitsAt nm (toHostLog l) = some ⟨b, port, none⟩ ∧
  (∀ e ∈ entries inc.log,
    match e with
    | .user _ (.openPassive la) => la = b
    | .user _ .status => True
    | .user _ (.receive []) => True
    | .user _ c => c.isSetting = true
    | .refused _ (.openActive ..) _ => False
    | .refused _ _ _ => True
    | _ => False) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

/-- A group of log observers read by fields of `RowMatchesInc`. -/
inductive Obs where
  | names | awaits | live | owed | obl | bytesSent | phase | calls | syns | stateFlags
  | snd | streams | rcv | sentAcks | ts | rxProc | alive | rto | stall | pfx
  | congF | cubicCa | ecnF | karnF | pathRoom | ackAllowance | listenLog | listenCarried | settingsRead
  | closures
  | ackSince
  | probeLatch
  | newest
  deriving DecidableEq, Repr

/-- Field `f` holds after the step for every row it holds for before. -/
def FieldKept (f : Fld) (nm : Nat) (l l' : List (CallsEv Msg)) (inc inc' : Inc Msg) : Prop :=
  ∀ (Bf Rn : Type) (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn),
    f.holds lwB lwE l nm row inc → f.holds lwB lwE l' nm row inc'

/-- The step from `l` and `inc` to `l'` and `inc'` keeps group `o` (by cases), with `a'`
the new log's Agreed and `r'` whether it is reopened (`Obs.Kept`, `Obs.KeptTo`). -/
def keptOf (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (a' : Agreed) (r' : Bool) (inc' : Inc Msg) : Obs → Prop
  | .names => ∀ n, n ∈ names (toHostLog l) → n ∈ names (toHostLog l')
  | .awaits => awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l)
  | .live =>
    (ended inc.proto = false → ended inc'.proto = false) ∧
    (awaitingRstClose inc.proto = false → awaitingRstClose inc'.proto = false) ∧
    (pendingAbort inc.agreed inc.proto = false → pendingAbort a' inc'.proto = false) ∧
    ((entries inc.log).any TcpProtoSpec.Entry.abortCall = false → (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false) ∧
    (connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true →
      connectionLive a' (entries inc'.log) r' = true)
  | .owed => owedReplies a' inc'.proto = owedReplies inc.agreed inc.proto
  | .obl =>
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened →
      NoPendingEndpointObligations tcpEndpointConfig a' (entries inc'.log) r'
  | .bytesSent => ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t
  | .phase => phase a' inc'.proto = phase inc.agreed inc.proto
  | .calls =>
    listening (entries inc'.log) = listening (entries inc.log) ∧
    listens inc'.log = listens inc.log ∧
    (entries inc'.log).any TcpProtoSpec.Entry.closeCall = (entries inc.log).any TcpProtoSpec.Entry.closeCall ∧
    nagleOn tcpEndpointConfig (entries inc'.log) = nagleOn tcpEndpointConfig (entries inc.log) ∧
    cubicOn (entries inc'.log) = cubicOn (entries inc.log) ∧
    r2Now tcpEndpointConfig (entries inc'.log) = r2Now tcpEndpointConfig (entries inc.log) ∧
    userTimeoutNow (entries inc'.log) = userTimeoutNow (entries inc.log) ∧
    keepAliveNow tcpEndpointConfig (entries inc'.log) = keepAliveNow tcpEndpointConfig (entries inc.log) ∧
    reportsOn tcpEndpointConfig (entries inc'.log) = reportsOn tcpEndpointConfig (entries inc.log) ∧
    diffservNow tcpEndpointConfig (entries inc'.log) = diffservNow tcpEndpointConfig (entries inc.log) ∧
    ttlNow tcpEndpointConfig (entries inc'.log) = ttlNow tcpEndpointConfig (entries inc.log) ∧
    openedPassively (entries inc'.log) = openedPassively (entries inc.log)
  | .syns =>
    ourSyns inc'.proto = ourSyns inc.proto ∧
    peerSyns inc'.proto = peerSyns inc.proto ∧
    peerSyn inc'.proto = peerSyn inc.proto ∧
    passiveOpen inc'.proto = passiveOpen inc.proto ∧
    crossingSyns inc'.proto = crossingSyns inc.proto ∧
    crossingOptionsSettled inc'.proto = crossingOptionsSettled inc.proto ∧
    established a' inc'.proto = established inc.agreed inc.proto
  | .stateFlags =>
    timeWait a' inc'.proto = timeWait inc.agreed inc.proto ∧
    closing a' inc'.proto = closing inc.agreed inc.proto ∧
    lastAck a' inc'.proto = lastAck inc.agreed inc.proto ∧
    ourFinAcked a' inc'.proto = ourFinAcked inc.agreed inc.proto
  | .snd =>
    sndState a' inc'.proto = sndState inc.agreed inc.proto ∧
    ourFinSeq inc'.proto = ourFinSeq inc.proto ∧
    (∀ y, sentBefore a' inc'.proto y = sentBefore inc.agreed inc.proto y) ∧
    ackedStreamOffset a' inc'.proto = ackedStreamOffset inc.agreed inc.proto
  | .streams =>
    sendStream (entries inc'.log) = sendStream (entries inc.log) ∧
    written (entries inc'.log) = written (entries inc.log) ∧
    sentNew a' (entries inc'.log) = sentNew inc.agreed (entries inc.log) ∧
    receivedStream (entries inc'.log) = receivedStream (entries inc.log) ∧
    urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log)
  | .rcv =>
    receiveState a' inc'.proto = receiveState inc.agreed inc.proto ∧
    peerFinSeq a' inc'.proto = peerFinSeq inc.agreed inc.proto ∧
    rcvUpOffset a' inc'.proto = rcvUpOffset inc.agreed inc.proto ∧
    rcvdData a' inc'.proto = rcvdData inc.agreed inc.proto ∧
    peerOctets a' inc'.proto = peerOctets inc.agreed inc.proto ∧
    acceptedBytes a' inc'.proto = acceptedBytes inc.agreed inc.proto ∧
    recvOctets a' inc'.proto = recvOctets inc.agreed inc.proto
  | .sentAcks =>
    receiveState a' inc'.proto = receiveState inc.agreed inc.proto ∧
    ∀ n e, (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ rs.next = UInt32.ofNat n) →
      SentAcksOk inc.agreed inc.proto n e → SentAcksOk a' inc'.proto n e
  | .ts =>
    ((tsState inc.agreed inc.proto).isSome = true →
      (tsState a' inc'.proto).isSome = true) ∧
    ∀ tc', tsState a' inc'.proto = some tc' →
      ∃ tc, tsState inc.agreed inc.proto = some tc ∧ tc'.st.tsRecent = tc.st.tsRecent ∧
        tc'.st.lastAckSent = tc.st.lastAckSent ∧ tc'.lastRecordMs = tc.lastRecordMs ∧
        tc'.st.tsRecentValid = tc.st.tsRecentValid
  | .rxProc =>
    (rxs inc'.proto).filter (fun r => r.d.action == .process) =
      (rxs inc.proto).filter (fun r => r.d.action == .process) ∧
    (rxs inc'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      (rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)
  | .alive =>
    keepAlivesUnanswered a' inc'.proto = keepAlivesUnanswered inc.agreed inc.proto ∧
    lastKeepAliveTime a' inc'.proto = lastKeepAliveTime inc.agreed inc.proto ∧
    probesAnswered a' inc'.proto = probesAnswered inc.agreed inc.proto
  | .rto =>
    rtoAfter tcpEndpointConfig.rto a' (entries inc'.log) = rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
    ∀ y, lastSend tcpEndpointConfig.rto a' (entries inc'.log) y = lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y
  | .stall =>
    sndState a' (proj (entries inc'.log)) = sndState inc.agreed (proj (entries inc.log)) ∧
    ∀ y, outstanding (sndState inc.agreed (proj (entries inc.log))) y = true →
      stalledSince a' (entries inc'.log) y = stalledSince inc.agreed (entries inc.log) y ∧
      rtoProbeSince a' (entries inc'.log) y = rtoProbeSince inc.agreed (entries inc.log) y ∧
      ∀ k, sameR1Stall inc.agreed (entries inc.log) y k (entries inc.log).length → sameR1Stall a' (entries inc'.log) y k (entries inc'.log).length
  | .pfx => ∃ s, (entries inc'.log) = (entries inc.log) ++ s
  | .congF => FieldKept .cong_sync nm l l' inc inc'
  | .cubicCa =>
    (cubicCaBounds inc.agreed (entries inc.log)).2 ≤ (cubicCaBounds a' (entries inc'.log)).2
  | .ecnF => FieldKept .ecn_sync nm l l' inc inc'
  | .closures => StreamClosed (network inc.pair) inc.agreed (entries inc.log) →
    StreamClosed (network inc'.pair) a' (entries inc'.log)
  | .probeLatch => probeLatched inc.agreed inc.proto = true → probeLatched a' inc'.proto = true
  | .newest => ∀ y, newestOctet a' inc'.proto y = true → newestOctet inc.agreed inc.proto y = true
  | .karnF => FieldKept .karn_sync nm l l' inc inc'
  | .pathRoom =>
    (∀ e ∈ inc.proto, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n) →
    (∀ e ∈ inc'.proto, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
  | .ackAllowance => ackAllowance a' inc'.proto = ackAllowance inc.agreed inc.proto
  | .ackSince => ReadSinceAck (entries inc.log) → ReadSinceAck (entries inc'.log)
  | .listenLog => ∀ b port, ListenLog l nm inc b port → ListenLog l' nm inc' b port
  | .listenCarried => listenCarried a' inc'.log = listenCarried inc.agreed inc.log
  | .settingsRead =>
    tsOfferSetting a' (entries inc'.log) r' =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    challengeLimitNow tcpEndpointConfig (entries inc'.log) =
      challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    challengeIntervalNow tcpEndpointConfig (entries inc'.log) =
      challengeIntervalNow tcpEndpointConfig (entries inc.log)

/-- The step from `l` and `inc` to `l'` and `inc.appendOwn sfx` keeps group `o`. -/
def Obs.Kept (o : Obs) (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (sfx : List (Ev Msg)) : Prop :=
  keptOf nm l inc l' inc.agreed inc.start.isReopened (Inc.appendOwn inc sfx) o

/-- The step from `l` and `inc` to `l'` and any log `inc'` keeps group `o`, read under
`inc'`'s own Agreed: a step that swaps the Agreed (a SYN-SENT SYN,ACK) keeps the
groups whose observers agree under the old and the new one. -/
def Obs.KeptTo (o : Obs) (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (inc' : Inc Msg) : Prop :=
  keptOf nm l inc l' inc'.agreed inc'.start.isReopened inc' o

/-- The groups of log observers field `f` reads. -/
def Fld.logReads : Fld → List Obs
  | .in_names => [.names]
  | .not_ended | .not_awaiting_rst | .not_pending_abort | .no_abort_call => [.live]
  | .no_owed_rst | .owed_sync => [.owed]
  | .no_pending_obl => [.obl]
  | .stream_closed => [.closures]
  | .sent_le_now => [.bytesSent]
  | .pair_eq | .syn_recv_reopened | .syn_recv_not_resumed | .fin_in_closing | .receive_mss_ok
  | .repair_sack_sync
  | .syn_unacked_no_text | .syn_unacked_fin_sent | .early_fin_below_edge | .syn_sent_edge | .early_above_next | .kept_fin_backed | .ack_timer_unacked | .syn_probe_unanswered
  | .tw_una_max | .tw_retransmit_clear => []
  | .settings_reads => [.settingsRead]
  | .phase_eq => [.phase]
  | .listening_eq | .fin_called_iff | .settings_sync => [.calls]
  | .listen_sync => [.listenLog]
  | .syn_sent_syns | .syn_recv_passive | .agreed_scaling_sync | .agreed_sack_sync
  | .unsent_syn_no_syns
  | .agreed_sync | .our_syns_ws | .syn_ack_peer_sync | .ecn_setup_syn_ack
  | .crossing_offers | .syn_recv_crossing_offer | .syn_unacked_syn_acks | .syn_ack_ts_stamps
  | .syn_ack_ts_offer => [.syns]
  | .syn_recv_listen_carried => [.listenCarried, .awaits]
  | .live_sync => [.live, .calls]
  | .state_sync => [.stateFlags]
  | .fin_sent_iff | .sent_before => [.snd]
  | .snd_sync => [.snd, .syns]
  | .rcv_sync => [.rcv, .sentAcks]
  | .rx_ack_window_sync | .unacked_rx_le => [.rxProc]
  | .rx_urgent_sync | .recv_buf_bytes | .rx_urgent_floor => [.rcv, .streams]
  | .ts_sync => [.ts, .bytesSent]
  | .cong_sync => [.congF]
  | .cubic_sync => [.syns, .cubicCa]
  | .ecn_sync => [.ecnF]
  | .path_room => [.pathRoom]
  | .urgent_sync => [.streams, .snd]
  | .alive_sync => [.alive, .rxProc]
  | .ack_allowance_sync => [.ackAllowance, .owed]
  | .ack_owed_read => [.ackAllowance, .owed, .ackSince]
  | .retrans_sync => [.stall, .pfx, .calls]
  | .probe_at_sync => [.probeLatch]
  | .rto_sync | .retrans_timer_ge_lastSend => [.rto]
  | .last_send_rto => [.rto, .syns, .snd]
  | .karn_sync => [.karnF]
  | .written_eq | .send_buf_bytes => [.streams]
  | .recv_early_bytes => [.rcv]
  | .early_last_newest => [.newest]


/-- One entry, no processed acknowledgment, that keeps the sender's oldest outstanding octet,
the deferred origin and the stall clock of an outstanding oldest octet, keeps a running R1
stall: a physical one by `flight`, a held first segment's by its origin and clock. -/
theorem sameR1Stall_snoc_of_stall {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {y : UInt32} {k : Nat}
    (flight : sameStall a tr y k tr.length → sameStall a (tr ++ [e]) y k (tr ++ [e]).length)
    (norx : ∀ r m, e = .received r m → ¬ (r.seg.header.flags.ack = true ∧ r.d.action = .process))
    (eo : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr))
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (stalled : earliestOutstanding a (proj tr) = some y →
      stalledSince a (tr ++ [e]) y = stalledSince a tr y)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length := by
  rcases h with st | ⟨hkj, ⟨o, ho, hseq, act⟩, win⟩
  · exact Or.inl (flight st)
  · have pos0 : earliestRtoPosition a tr = some y := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).1
      rwa [List.take_length] at this
    have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    have pos1 : earliestRtoPosition a (tr ++ [e]) = some y := by
      unfold earliestRtoPosition at pos0 ⊢
      rw [eo, origin]; exact pos0
    have clock1 : ordinaryRtoStallSince a (tr ++ [e]) y = some o.time := by
      unfold ordinaryRtoStallSince at clock ⊢
      rw [origin]
      cases hd : (deferredRtoOrigin a tr).filter (fun o => o.seq == y) with
      | some d => rw [hd] at clock; exact clock
      | none =>
        rw [hd] at clock
        simp only [Option.map_none, Option.none_or] at clock ⊢
        have eoy : earliestOutstanding a (proj tr) = some y := by
          unfold earliestRtoPosition at pos0
          cases he : earliestOutstanding a (proj tr) with
          | some v => rw [he] at pos0; exact pos0
          | none =>
            rw [he] at pos0
            simp only [Option.none_or, Option.map_eq_some_iff] at pos0
            obtain ⟨o', ho', hs⟩ := pos0
            rw [ho'] at hd
            simp [Option.filter, hs] at hd
        rw [stalled eoy]; exact clock
    have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · rw [List.take_of_length_le (by omega)]
        exact ⟨pos1, clock1⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · have hl : l = tr.length := by omega
        subst hl
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        have he : e = .received r m := by simpa using hget
        exact fun hack hproc => (norx r m he ⟨hack, hproc⟩).elim


/-- A received segment that is not processed and keeps the sender's state keeps the deferred
origin. -/
theorem deferredRtoOrigin_snoc_rx_np (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hne : x.d.action ≠ .process)
    (hsnd : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  have eo : earliestOutstanding a (proj (tr ++ [.received x m])) =
      earliestOutstanding a (proj tr) := by
    unfold earliestOutstanding; rw [hsnd]
  have hb : (x.d.action == .process) = false := beq_false_of_ne hne
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [eo, hb, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]


/-- A sent segment keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_sent' (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A user call keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_user' (a : Agreed) (tr : List (Entry Msg)) (t : Nat) (c : UserCall) :
    deferredRtoOrigin a (tr ++ [.user t c]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]


/-- A SEND or RECEIVE call, or its refusal, keeps a running R1 stall. -/
theorem sameR1Stall_snoc_dataUser {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {y : UInt32} {k : Nat} (he : TcpLayerTopDataRfc.IsDataUserEntry e)
    (flight : sameStall a tr y k tr.length → sameStall a (tr ++ [e]) y k (tr ++ [e]).length)
    (stalled : earliestOutstanding a (proj tr) = some y →
      stalledSince a (tr ++ [e]) y = stalledSince a tr y)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact sameR1Stall_snoc_of_stall flight (fun _ _ e => nomatch e)
      (by
        unfold earliestOutstanding proj
        rw [List.filterMap_append, show List.filterMap Entry.event? [_] = ([] : List Event) from rfl,
          List.append_nil])
      (by
        unfold deferredRtoOrigin
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      stalled h

/-- An ICMP entry keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_icmp' (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (err : IcmpError Msg) :
    deferredRtoOrigin a (tr ++ [.icmp t err]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

end TcpLayerTopFrame
