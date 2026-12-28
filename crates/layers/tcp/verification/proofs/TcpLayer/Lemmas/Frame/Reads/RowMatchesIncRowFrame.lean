import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- `row'` keeps part `p` of `row`. -/
def Part.Same {Bf Rn : Type} : Part → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .state, r, r' => r'.state = r.state
  | .orphaned, r, r' => r'.orphaned = r.orphaned
  | .ended, r, r' => r'.incarnation.ended = r.incarnation.ended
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
    r'.ecn.reduced_until = r.ecn.reduced_until ∧ r'.ecn.timer_hold = r.ecn.timer_hold ∧
    r'.ecn.hold_end = r.ecn.hold_end
  | .sendIss, r, r' => r'.send.iss = r.send.iss
  | .sendUna, r, r' => r'.send.una = r.send.una
  | .sendNext, r, r' => r'.send.next = r.send.next
  | .sendMax, r, r' => r'.send.max = r.send.max
  | .sendWindow, r, r' => r'.send.window = r.send.window
  | .sendTaken, r, r' => r'.send.taken = r.send.taken
  | .sendEdge, r, r' => r'.send.edge = r.send.edge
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
  | .retrySince, r, r' => r'.retrans.retry_since = r.retrans.retry_since
  | .rtt, r, r' => r'.rtt = r.rtt
  | .karn, r, r' => r'.karn = r.karn
  | .settingsRead, r, r' =>
    r'.settings.offer_timestamps = r.settings.offer_timestamps ∧
    r'.settings.challenge_limit = r.settings.challenge_limit ∧
    r'.settings.challenge_interval_ms = r.settings.challenge_interval_ms ∧
    r'.settings.fin_timeout_ms = r.settings.fin_timeout_ms
  | .crossing, r, r' => r'.send_cold.crossing = r.send_cold.crossing
  | .probes, r, r' =>
    probeFields r' = probeFields r ∧ (r'.retrans.r1_advised = true → r.retrans.r1_advised = true)
  | .resend, r, r' => r'.incarnation.resend = r.incarnation.resend
  | .recvColdLast, r, r' => r'.recv_cold.early_last = r.recv_cold.early_last
  | .recvColdInvalidAck, r, r' => r'.incarnation.recv_cold.invalid_ack_at = r.incarnation.recv_cold.invalid_ack_at
  | .listenerPort, r, r' => r'.listener_port = r.listener_port

theorem Part.prevLossEnd {B E : Type} {row next : conn.Conn B E}
    (same : Part.sendColdLoss.Same row next) :
    next.send_cold.prev_loss_end = row.send_cold.prev_loss_end := by
  obtain ⟨_, _, _, _, _, _, kept⟩ := same
  exact kept

theorem Part.settingsRead_of_eq {B E : Type} {row next : conn.Conn B E}
    (same : next.settings = row.settings) : Part.settingsRead.Same row next := by
  simp [Part.Same, same]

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
    | exact ⟨h2.1.trans h1.1, fun advised => h1.2 (h2.2 advised)⟩
    | simp only [h2, h1, and_self]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

private theorem tsSync_row_frame {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree (Fld.rowReads .ts_sync) row row')
    (h : Fld.holds deviceMtu lwB lwE l nm row inc .ts_sync) :
    Fld.holds deviceMtu lwB lwE l nm row' inc .ts_sync := by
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
    (h : Fld.holds deviceMtu lwB lwE l nm row inc .ecn_sync) :
    Fld.holds deviceMtu lwB lwE l nm row' inc .ecn_sync := by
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
    (h : Fld.holds deviceMtu lwB lwE l nm row inc .ack_allowance_sync) :
    Fld.holds deviceMtu lwB lwE l nm row' inc .ack_allowance_sync := by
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
    (h : Fld.holds deviceMtu lwB lwE l nm row inc .ack_owed_read) :
    Fld.holds deviceMtu lwB lwE l nm row' inc .ack_owed_read := by
  have e1 : row'.state = row.state := hs .state (by decide)
  have e2 : row'.ack_owed = row.ack_owed := hs .ackOwed (by decide)
  dsimp only [Fld.holds] at h ⊢
  rw [e1, e2]
  exact h

private theorem Fld.row_frame_generic (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hx : f.rowFrameExplicit = false)
    (hs : RowAgree f.rowReads row row') (h : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l nm row' inc := by
  cases f <;> try exact absurd hx (by decide)
  all_goals
    first
    | exact h
    | simp only [RowAgree, Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, Part.Same, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true] at hs
      simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
        rowRepairHistory, keptPeerFin, hs, textStart, rowPhase, OfferOpens] using h

theorem kaOwedRxsDue_of_row_frame {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {row next : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : Fld.ka_owed_rxs_due.holds deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple next.state → HasFourTuple row.state)
    (parts : ∀ p ∈ Fld.ka_owed_rxs_due.rowReads, p ≠ .state → p.Same row next) :
    Fld.ka_owed_rxs_due.holds deviceMtu lwB lwE l nm next inc := by
  have owed : next.keep_alive_owed = row.keep_alive_owed := parts .keepAliveOwed (by decide) (by decide)
  have maxEq : next.send.max = row.send.max := parts .sendMax (by decide) (by decide)
  have una : next.send.una = row.send.una := parts .sendUna (by decide) (by decide)
  have probes : next.probes_unanswered = row.probes_unanswered := parts .probesUnanswered (by decide) (by decide)
  have interval : next.keep_alive_ms = row.keep_alive_ms := parts .keepAliveMs (by decide) (by decide)
  dsimp only [Fld.holds] at old ⊢
  rw [owed, maxEq, una, probes, interval]
  intro live owes flight unanswered rx member
  exact (old (four live) owes flight unanswered rx member).trans (parts .now (by decide) (by decide))

theorem orphanRelease_of_row_frame {B E : Type}
    {row next : conn.Conn B E} {tr : List (Entry Msg)}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait → row.send.fin ≠ .None →
      row.orphaned = true → OrphanReleaseRecorded row tr)
    (four : HasFourTuple next.state → HasFourTuple row.state)
    (waiting : row.state = .TimeWait → next.state = .TimeWait)
    (parts : ∀ p ∈ Fld.orphan_release.rowReads, p ≠ .state → p.Same row next) :
    HasFourTuple next.state → next.state ≠ .TimeWait → next.send.fin ≠ .None →
      next.orphaned = true → OrphanReleaseRecorded next tr := by
  have fin : next.send.fin = row.send.fin := parts .sendFin (by decide) (by decide)
  have owner : next.orphaned = row.orphaned := parts .orphaned (by decide) (by decide)
  have settings : Part.settingsRead.Same row next := parts .settingsRead (by decide) (by decide)
  intro live notTw hasFin released
  simpa only [List.append_nil] using
    (old (four live) (fun h => notTw (waiting h)) (fin ▸ hasFin) (owner ▸ released)).append
      (es := []) settings.2.2.2

/-- A field holds for `row'` against the same log when it holds for `row` and
`row'` keeps every part the field reads. -/
theorem Fld.row_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : RowAgree f.rowReads row row') (h : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l nm row' inc := by
  cases hx : f.rowFrameExplicit
  · exact Fld.row_frame_generic f hx hs h
  cases f
  case orphan_release =>
    have state : row'.state = row.state := hs .state (by decide)
    exact orphanRelease_of_row_frame h (by rw [state]; exact id) (by rw [state]; exact id) (fun p used _ => hs p used)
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
  case edge_sync =>
    have e1 : row'.state = row.state := hs .state (by decide)
    have e2 : row'.send.iss = row.send.iss := hs .sendIss (by decide)
    have e4 : row'.send.una = row.send.una := hs .sendUna (by decide)
    have e5 : row'.send.wl2 = row.send.wl2 :=
      (hs .sendWl (by decide) : row'.send.wl1 = row.send.wl1 ∧ row'.send.wl2 = row.send.wl2).2
    have e6 : row'.send.window = row.send.window := hs .sendWindow (by decide)
    have e7 : row'.send.taken = row.send.taken := hs .sendTaken (by decide)
    have e8 : row'.send.edge = row.send.edge := hs .sendEdge (by decide)
    dsimp only [Fld.holds] at h ⊢
    rw [e1, e2, e4, e5, e6, e7, e8]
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
  case ka_owed_rxs_due =>
    exact kaOwedRxsDue_of_row_frame h (fun live => (hs .state (by decide)) ▸ live)
      (fun part read _ => hs part read)
  case ack_allowance_sync => exact ackAllowance_row_frame hs h
  case ack_owed_read => exact ackOwedRead_row_frame hs h
  case ecn_sync => exact ecnSync_row_frame hs h
  case window_probe_sync =>
    have state : row'.state = row.state := hs .state (by decide)
    exact WindowProbeSync.row_frame h (fun four up => ⟨state ▸ four, state ▸ up⟩) (hs .probes (by decide)).1
      (TcpEffect.probing_congr (hs .sendWindow (by decide)) (hs .sendMax (by decide)) (hs .sendUna (by decide))
        (hs .sendIss (by decide)) (hs .sendNext (by decide)) (hs .sendFin (by decide)) (hs .sendBuffer (by decide)))
      (hs .probes (by decide)).2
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
    (hs : ∀ f : Fld, RowAgree f.rowReads row row') (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l nm row' inc :=
  rowMatchesInc_ofFields fun f => f.row_frame (hs f) (rowMatchesInc_field h f)

end
end TcpLayerTopFrame
