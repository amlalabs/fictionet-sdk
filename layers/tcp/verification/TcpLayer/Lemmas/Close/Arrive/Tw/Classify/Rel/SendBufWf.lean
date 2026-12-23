import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

/-! # TcpLayerTopCloseArriveTwClassify: the stay and reset post-state structures and the branch environment -/

/-! ## Section 2: Unified Stay / Reset post-state structures & branch classification -/

/-- The challenge-ACK record after a `TIME-WAIT` arrival that stays: the row's, or the
native `owe_challenge_ack` write (`owe_challenge_ack_window_spec`) on a row with the row's
challenge record and settings at the arrival clock, whose admitted challenge ACK the receive
records (RFC 5961 section 7). -/
def TwChallengeWrite (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (x : Rx) : Prop :=
  c'.challenge = row.challenge ∨
  ∃ c0 : conn.Conn Bf Rn, c0.challenge = row.challenge ∧ c0.settings = row.settings ∧
    c0.now = now1 ∧
    c'.challenge.window_ms = TcpLayerTopCloseArriveSyncSpec.challengeWindowStart c0 ∧
    c'.challenge.count.val = TcpLayerTopCloseArriveSyncSpec.challengeWindowUsed c0 +
      (if TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c0 = true then 1 else 0) ∧
    (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c0 = true →
      ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        challengeAnswered (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto x = true)

/-- Unified post-state summary for all non-reset `TIME-WAIT` arrivals
(`x.d.action ∈ { .dropSilent, .replyAck, .process }`). -/
structure TwStayRel (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (now1 : U64)
    (inc : Inc Msg) (x : Rx) : Prop where
  state : c'.state = conn.State.TimeWait
  now : c'.now = now1
  generation : c'.generation = row.generation
  bound : c'.bound = row.bound
  ends : c'.ends = row.ends
  reports : c'.reports = row.reports
  reset : c'.reset = conn.Reset.None
  agreed : c'.agreed = row.agreed
  recv : c'.recv = row.recv
  recv_buffer : c'.recv_buffer = row.recv_buffer
  early : c'.early = row.early
  settings : c'.settings = row.settings
  last_ack_sent : c'.last_ack_sent = row.last_ack_sent
  send_iss : c'.send.iss = row.send.iss
  send_una : c'.send.una = row.send.una
  send_next : c'.send.next = row.send.next
  send_max : c'.send.max = row.send.max
  send_fin : c'.send.fin = row.send.fin
  send_buf : c'.send_buffer = row.send_buffer
  send_wl1 : c'.send.wl1 = row.send.wl1
  send_wl2 : c'.send.wl2 = row.send.wl2
  send_window : c'.send.window = row.send.window
  send_max_window_eq : c'.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd
  send_max_window_le : c'.send.max_window.val ≤ 1073725440
  sacked : c'.sacked = row.sacked
  nagle : c'.nagle = row.nagle
  cc : c'.cc = row.cc
  retrans : c'.retrans = row.retrans
  user_timeout_ms : c'.user_timeout_ms = row.user_timeout_ms
  keep_alive_ms : c'.keep_alive_ms = row.keep_alive_ms
  tos : c'.tos = row.tos
  hop_limit : c'.hop_limit = row.hop_limit
  opened : c'.opened = row.opened
  idle : c'.idle = row.idle
  ack_delay_ms : c'.ack_delay_ms = row.ack_delay_ms
  challenge_le : c'.challenge.count.val ≤ c'.settings.challenge_limit.val
  rtt : c'.rtt = row.rtt
  rtt_config : c'.rtt_config = row.rtt_config
  congestion : c'.congestion = row.congestion
  karn : c'.karn = row.karn
  send_cold : c'.send_cold = row.send_cold
  tx_base_sum : c'.tx_base_sum = row.tx_base_sum
  tx_max_len : c'.tx_max_len = row.tx_max_len
  reopen_from_tw : c'.reopen.from_tw = row.reopen.from_tw
  recv_cold_urg : c'.recv_cold.urgent_signaled = row.recv_cold.urgent_signaled
  recv_cold_cons : c'.recv_cold.consumed = row.recv_cold.consumed
  ecn_red : c'.ecn.reduced_until = row.ecn.reduced_until
  ecn_cwr : c'.ecn.cwr_owed = row.ecn.cwr_owed
  ecn_ece_imp : row.agreed.ecn = conn.Ecn.On → 
    eceOn (inc.proto ++ [.received x]) = true → c'.ecn.ece_owed = true
  ts_sync' : c'.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
      tc.st.tsRecent = UInt32.ofNat c'.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat c'.last_ack_sent.val ∧
      tc.lastRecordMs = c'.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c'.now.val - c'.recv_cold.ts_recent_at.val)
  cold_def_eq : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_lim_eq : (c'.cold_mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val)
  cold_sound : ColdMaskSound c'
  owes_mono : row.owes = true → c'.owes = true
  owed_ready : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c'
  ack_owed_mono : row.ack_owed = true → c'.ack_owed = true
  retx_eq_or_far : c'.timers.retransmit = row.timers.retransmit ∨ c'.timers.retransmit = seq.FAR
  ack_eq_or_owed : c'.timers.ack = row.timers.ack ∨
    (c'.timers.ack = seq.FAR ∧ c'.ack_owed = true ∧ c'.owes = true)
  persist_eq_or_far : c'.timers.persist = row.timers.persist ∨ c'.timers.persist = seq.FAR
  tw_exact :
    c'.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
    c'.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val)
  idle_far : c'.timers.idle = seq.FAR ∧ c'.keep_alive_at = seq.FAR ∧
    c'.user_timeout_at = seq.FAR ∧
    (c'.keep_alive_owed = conn.KeepAlive.No ∨ c'.keep_alive_owed = row.keep_alive_owed)
  wake_eq : c'.timers.wake.val =
    min c'.timers.retransmit.val (min c'.timers.ack.val
      (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val)))
  times_le : c'.keep_alive_from.val ≤ now1.val ∧
    c'.outstanding_since.val ≤ now1.val ∧
    c'.last_heard.val ≤ now1.val
  /-- The zero-window probe answer is not written. -/
  probe_answered : c'.probe_answered = row.probe_answered
  /-- The last ACK window: a processed segment (with ACK, the only processed arrival in
  TIME-WAIT) records its window (`accept_ack`); any other arrival leaves it. -/
  rx_ack : (x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
      c'.has_rx_ack_window = true ∧ UInt16.ofNat c'.last_rx_ack_window.val = x.seg.header.window) ∨
    (x.d.action ≠ .process ∧ c'.has_rx_ack_window = row.has_rx_ack_window ∧
      c'.last_rx_ack_window = row.last_rx_ack_window)
  /-- `heard`: a processed segment on a row whose idle state is On clears the probes and
  the owed keep-alive and is heard now; otherwise the keep-alive fields are the row's. -/
  alive : (x.d.action = .process ∧ row.idle = conn.Idle.On ∧ c'.probes_unanswered = 0#u8 ∧
      c'.last_heard = now1 ∧ c'.keep_alive_from = now1 ∧ c'.keep_alive_owed = conn.KeepAlive.No) ∨
    ((x.d.action = .process → row.idle = conn.Idle.Off) ∧
      c'.probes_unanswered = row.probes_unanswered ∧ c'.last_heard = row.last_heard ∧
      c'.keep_alive_from = row.keep_alive_from ∧ c'.keep_alive_owed = row.keep_alive_owed)
  /-- Every `.replyAck` arrival leaves an ACK owed on the row. -/
  ack_owed_reply : x.d.action = .replyAck → c'.ack_owed = true
  /-- A processed segment outside the window (the zero-window allowance), with length or
  without, leaves an ACK owed unless its reply is withheld (RFC 9293 section 3.10.7.4). -/
  ack_owed_outside : x.d.action = .process → x.d.verdict = .outsideWindow →
    x.replyWithheld = false → c'.ack_owed = true
  /-- A withheld reply raises no ACK: one owed was owed before, or its timer ran. -/
  ack_owed_withheld : x.replyWithheld = true → c'.ack_owed = true →
    row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  /-- ECN-Echo after the arrival: set by an honored CE mark; cleared by a processed CWR on an
  ECN row; otherwise the row's (a CE mark the receiver does not accept sets nothing,
  RFC 3168 section 6.1.3). -/
  ecn_ece : (x.d.ceHonored = true ∧ c'.ecn.ece_owed = true) ∨
    (x.d.ceHonored = false ∧ x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧
      row.agreed.ecn = conn.Ecn.On ∧ c'.ecn.ece_owed = false) ∨
    (x.d.ceHonored = false ∧
      ¬ (x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
      c'.ecn.ece_owed = row.ecn.ece_owed)
  /-- A CE mark is honored only on a row that agreed ECN (the native CE write is gated on
  `agreed.ecn = On`). -/
  ce_on : x.d.ceHonored = true → row.agreed.ecn = conn.Ecn.On
  /-- No arrival sends, so the last send time is the row's (`output.rs` `sent` writes it). -/
  last_send : c'.incarnation.last_send = row.incarnation.last_send
  isn : c'.incarnation.isn = row.incarnation.isn
  /-- No TIME-WAIT arrival writes the pending resend. -/
  resend : c'.incarnation.resend = row.incarnation.resend
  /-- The challenge-ACK record (`TwChallengeWrite`). -/
  challenge_write : TwChallengeWrite deviceMtu row c' now1 inc x
  next_rtt_config : c'.next_rtt_config = row.next_rtt_config
  orphaned : c'.orphaned = row.orphaned
  ended : c'.incarnation.ended = row.incarnation.ended
  listener_port : c'.listener_port = row.listener_port := by first | rfl | assumption
  /-- The shared invalid/challenge ACK pacing timestamp stays synchronized with the log. -/
  invalid_ack_sync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
    | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
    | some t => c'.incarnation.recv_cold.invalid_ack_at.val = t
  /-- The flight table is kept. -/
  flight : c'.flight = row.flight

namespace TwStayRel

variable {Bf Rn : Type} {row c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg} {x : Rx}

theorem send_buf_len (h : TwStayRel deviceMtu row c' now1 inc x) : c'.send_buffer.len = row.send_buffer.len := by
  rw [h.send_buf]

theorem send_buf_storage (h : TwStayRel deviceMtu row c' now1 inc x) :
    c'.send_buffer.storage = row.send_buffer.storage := by
  rw [h.send_buf]

theorem send_buf_byte {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel deviceMtu row c' now1 inc x) (k : Nat) :
    ringByteAt lw c'.send_buffer k = ringByteAt lw row.send_buffer k := by
  rw [h.send_buf]

theorem send_buf_wf {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel deviceMtu row c' now1 inc x)
    (wf : RingWf lw row.send_buffer) : RingWf lw c'.send_buffer := by
  rw [h.send_buf]; exact wf

theorem recv_buf_len (h : TwStayRel deviceMtu row c' now1 inc x) : c'.recv_buffer.len = row.recv_buffer.len := by
  rw [h.recv_buffer]

theorem recv_buf_storage (h : TwStayRel deviceMtu row c' now1 inc x) :
    c'.recv_buffer.storage = row.recv_buffer.storage := by
  rw [h.recv_buffer]

end TwStayRel

/-- Unified post-state summary for exact-seq `<RST>` in `TIME-WAIT`
(`x.d.action = .reset`). -/
structure TwResetRel {Bf Rn : Type} (row c' : conn.Conn Bf Rn) (now1 : U64) : Prop where
  state : c'.state = conn.State.Closed
  now : c'.now = now1
  generation : c'.generation = row.generation
  owes : c'.owes = false
  reset : c'.reset = conn.Reset.None
  timers : c'.timers = conn.Timers.NONE
  cold_def0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold_sound : ColdMaskSound c'
  send_buf : c'.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize }
  /-- The octets received in order stay for the program to read. -/
  recv_buf : c'.recv_buffer = row.recv_buffer
  /-- The peer's FIN, the release, and the end the reset is. -/
  recv_fin : c'.incarnation.recv.fin = row.incarnation.recv.fin
  orphaned : c'.orphaned = row.orphaned
  ended : c'.incarnation.ended = some (TcpLayerReset.endReason row)
  recv_early : c'.early = { row.early with len := 0#usize, dropped := 0#u64 }
  sacked : c'.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 }
  recv_next : c'.recv.next = row.recv.next
  recv_edge : c'.recv.edge = row.recv.edge
  /-- The reset forgets our FIN and keeps ISS (`close_row`). -/
  send_fin : c'.send.fin = conn.Fin.None
  send_iss : c'.send.iss = row.send.iss
  send_max : c'.send.max = row.send.max
  send_cold : c'.send_cold = row.send_cold
  ack_delay_ms : c'.ack_delay_ms = row.ack_delay_ms
  challenge : c'.challenge = row.challenge
  settings : c'.settings = row.settings
  keep_alive_ms : c'.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : c'.user_timeout_ms = row.user_timeout_ms
  idle : c'.idle = row.idle
  keep_alive_at : c'.keep_alive_at = seq.FAR
  user_timeout_at : c'.user_timeout_at = seq.FAR
  keep_alive_owed : c'.keep_alive_owed = conn.KeepAlive.No
  reopen_tw_far : c'.incarnation.tw_at_far = false
  rtt_config : c'.rtt_config = row.rtt_config
  reports : c'.reports = { row.reports with close := conn.CloseReport.Aborted, pending := true }
  retrans : c'.retrans = { row.retrans with first_handoff := .None }
  next_rtt_config : c'.next_rtt_config = row.next_rtt_config
  /-- The reset clears the flight table (`close_row`). -/
  flight_cleared : ∃ stored : fictionet_layer_tcp.flight.Flight Rn,
    c'.flight = TcpEffect.flightCleared stored

/-- `TwStayRel` before the honored-CE case (identical to `TwStayRel` except `ecn_ece_imp`
is weakened to `x.d.ceHonored = false → ...`, completed by `TwStayPre.to_rel`). -/
structure TwStayPre (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (row c2 : conn.Conn Bf Rn) (now1 : U64)
    (inc : Inc Msg) (x : Rx) : Prop where
  state : c2.state = conn.State.TimeWait
  now : c2.now = now1
  generation : c2.generation = row.generation
  bound : c2.bound = row.bound
  ends : c2.ends = row.ends
  reports : c2.reports = row.reports
  reset : c2.reset = conn.Reset.None
  agreed : c2.agreed = row.agreed
  recv : c2.recv = row.recv
  recv_buffer : c2.recv_buffer = row.recv_buffer
  early : c2.early = row.early
  settings : c2.settings = row.settings
  last_ack_sent : c2.last_ack_sent = row.last_ack_sent
  send_iss : c2.send.iss = row.send.iss
  send_una : c2.send.una = row.send.una
  send_next : c2.send.next = row.send.next
  send_max : c2.send.max = row.send.max
  send_fin : c2.send.fin = row.send.fin
  send_buf : c2.send_buffer = row.send_buffer
  send_wl1 : c2.send.wl1 = row.send.wl1
  send_wl2 : c2.send.wl2 = row.send.wl2
  send_window : c2.send.window = row.send.window
  send_max_window_eq : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd
  send_max_window_le : c2.send.max_window.val ≤ 1073725440
  sacked : c2.sacked = row.sacked
  nagle : c2.nagle = row.nagle
  cc : c2.cc = row.cc
  retrans : c2.retrans = row.retrans
  user_timeout_ms : c2.user_timeout_ms = row.user_timeout_ms
  keep_alive_ms : c2.keep_alive_ms = row.keep_alive_ms
  tos : c2.tos = row.tos
  hop_limit : c2.hop_limit = row.hop_limit
  opened : c2.opened = row.opened
  idle : c2.idle = row.idle
  ack_delay_ms : c2.ack_delay_ms = row.ack_delay_ms
  challenge_le : c2.challenge.count.val ≤ c2.settings.challenge_limit.val
  rtt : c2.rtt = row.rtt
  rtt_config : c2.rtt_config = row.rtt_config
  congestion : c2.congestion = row.congestion
  karn : c2.karn = row.karn
  send_cold : c2.send_cold = row.send_cold
  tx_base_sum : c2.tx_base_sum = row.tx_base_sum
  tx_max_len : c2.tx_max_len = row.tx_max_len
  reopen_from_tw : c2.reopen.from_tw = row.reopen.from_tw
  recv_cold_urg : c2.recv_cold.urgent_signaled = row.recv_cold.urgent_signaled
  recv_cold_cons : c2.recv_cold.consumed = row.recv_cold.consumed
  ecn_red : c2.ecn.reduced_until = row.ecn.reduced_until
  ecn_cwr : c2.ecn.cwr_owed = row.ecn.cwr_owed
  ecn_ece_non_ce : x.d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
    eceOn (inc.proto ++ [.received x]) = true → c2.ecn.ece_owed = true
  ts_sync' : c2.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
      tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
      tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val)
  cold_def_eq : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_lim_eq : (c2.cold_mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val)
  cold_sound : ColdMaskSound c2
  owes_mono : row.owes = true → c2.owes = true
  owed_ready : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c2
  ack_owed_mono : row.ack_owed = true → c2.ack_owed = true
  retx_eq_or_far : c2.timers.retransmit = row.timers.retransmit ∨ c2.timers.retransmit = seq.FAR
  ack_eq_or_owed : c2.timers.ack = row.timers.ack ∨
    (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true)
  persist_eq_or_far : c2.timers.persist = row.timers.persist ∨ c2.timers.persist = seq.FAR
  tw_exact :
    c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
    c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val)
  idle_far : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧
    c2.user_timeout_at = seq.FAR ∧
    (c2.keep_alive_owed = conn.KeepAlive.No ∨ c2.keep_alive_owed = row.keep_alive_owed)
  wake_eq : c2.timers.wake.val =
    min c2.timers.retransmit.val (min c2.timers.ack.val
      (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val)))
  times_le : c2.keep_alive_from.val ≤ now1.val ∧
    c2.outstanding_since.val ≤ now1.val ∧
    c2.last_heard.val ≤ now1.val
  /-- The zero-window probe answer is not written. -/
  probe_answered : c2.probe_answered = row.probe_answered
  /-- The last ACK window: a processed segment (with ACK, the only processed arrival in
  TIME-WAIT) records its window (`accept_ack`); any other arrival leaves it. -/
  rx_ack : (x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
      c2.has_rx_ack_window = true ∧ UInt16.ofNat c2.last_rx_ack_window.val = x.seg.header.window) ∨
    (x.d.action ≠ .process ∧ c2.has_rx_ack_window = row.has_rx_ack_window ∧
      c2.last_rx_ack_window = row.last_rx_ack_window)
  /-- `heard`: a processed segment on a row whose idle state is On clears the probes and
  the owed keep-alive and is heard now; otherwise the keep-alive fields are the row's. -/
  alive : (x.d.action = .process ∧ row.idle = conn.Idle.On ∧ c2.probes_unanswered = 0#u8 ∧
      c2.last_heard = now1 ∧ c2.keep_alive_from = now1 ∧ c2.keep_alive_owed = conn.KeepAlive.No) ∨
    ((x.d.action = .process → row.idle = conn.Idle.Off) ∧
      c2.probes_unanswered = row.probes_unanswered ∧ c2.last_heard = row.last_heard ∧
      c2.keep_alive_from = row.keep_alive_from ∧ c2.keep_alive_owed = row.keep_alive_owed)
  /-- Every `.replyAck` arrival leaves an ACK owed on the row. -/
  ack_owed_reply : x.d.action = .replyAck → c2.ack_owed = true
  /-- A processed segment outside the window (the zero-window allowance), with length or
  without, leaves an ACK owed unless its reply is withheld (RFC 9293 section 3.10.7.4). -/
  ack_owed_outside : x.d.action = .process → x.d.verdict = .outsideWindow →
    x.replyWithheld = false → c2.ack_owed = true
  /-- A withheld reply raises no ACK: one owed was owed before, or its timer ran. -/
  ack_owed_withheld : x.replyWithheld = true → c2.ack_owed = true →
    row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  /-- ECN-Echo after the arrival: set by an honored CE mark; cleared by a processed CWR on an
  ECN row; otherwise the row's (a CE mark the receiver does not accept sets nothing,
  RFC 3168 section 6.1.3). -/
  ecn_ece : (x.d.ceHonored = true ∧ c2.ecn.ece_owed = true) ∨
    (x.d.ceHonored = false ∧ x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧
      row.agreed.ecn = conn.Ecn.On ∧ c2.ecn.ece_owed = false) ∨
    (x.d.ceHonored = false ∧
      ¬ (x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
      c2.ecn.ece_owed = row.ecn.ece_owed)
  last_send : c2.incarnation.last_send = row.incarnation.last_send
  isn : c2.incarnation.isn = row.incarnation.isn
  resend : c2.incarnation.resend = row.incarnation.resend
  challenge_write : TwChallengeWrite deviceMtu row c2 now1 inc x
  next_rtt_config : c2.next_rtt_config = row.next_rtt_config
  orphaned : c2.orphaned = row.orphaned
  ended : c2.incarnation.ended = row.incarnation.ended
  listener_port : c2.listener_port = row.listener_port := by
    first | rfl | assumption
  invalid_ack_sync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
    | none => c2.incarnation.recv_cold.invalid_ack_at = seq.FAR
    | some t => c2.incarnation.recv_cold.invalid_ack_at.val = t
  /-- The flight table is kept. -/
  flight : c2.flight = row.flight

/-- Shared invariant fields between two `TimeWait` `Conn` states across any non-reset
branch of `arrive_open_general` (everything except `owes`, `ack_owed`, `changed`,
`has_rx_ack_window`, `last_rx_ack_window`, `send.max_window`, `challenge`,
`ts_recent`, `recv_cold.ts_recent_at`, `ecn.ece_owed`, `timers`, `reopen.tw_at_far`,
`keep_alive_at`, `user_timeout_at`). -/
structure TwCoreEq {Bf Rn : Type} (c1 c2 : conn.Conn Bf Rn) : Prop where
  cold_mask : c2.cold_mask = c1.cold_mask
  state : c2.state = c1.state
  now : c2.now = c1.now
  generation : c2.generation = c1.generation
  bound : c2.bound = c1.bound
  ends : c2.ends = c1.ends
  reports : c2.reports = c1.reports
  reset : c2.reset = c1.reset
  agreed : c2.agreed = c1.agreed
  recv : c2.recv = c1.recv
  last_ack_sent : c2.last_ack_sent = c1.last_ack_sent
  send_iss : c2.send.iss = c1.send.iss
  send_una : c2.send.una = c1.send.una
  send_next : c2.send.next = c1.send.next
  send_max : c2.send.max = c1.send.max
  send_fin : c2.send.fin = c1.send.fin
  send_buf : c2.send_buffer = c1.send_buffer
  send_wl1 : c2.send.wl1 = c1.send.wl1
  send_wl2 : c2.send.wl2 = c1.send.wl2
  send_window : c2.send.window = c1.send.window
  sacked : c2.sacked = c1.sacked
  nagle : c2.nagle = c1.nagle
  cc : c2.cc = c1.cc
  retrans : c2.retrans = c1.retrans
  user_timeout_ms : c2.user_timeout_ms = c1.user_timeout_ms
  keep_alive_ms : c2.keep_alive_ms = c1.keep_alive_ms
  tos : c2.tos = c1.tos
  hop_limit : c2.hop_limit = c1.hop_limit
  opened : c2.opened = c1.opened
  idle : c2.idle = c1.idle
  ack_delay_ms : c2.ack_delay_ms = c1.ack_delay_ms
  rtt : c2.rtt = c1.rtt
  rtt_config : c2.rtt_config = c1.rtt_config
  congestion : c2.congestion = c1.congestion
  karn : c2.karn = c1.karn
  send_cold : c2.send_cold = c1.send_cold
  tx_base_sum : c2.tx_base_sum = c1.tx_base_sum
  tx_max_len : c2.tx_max_len = c1.tx_max_len
  reopen_from_tw : c2.reopen.from_tw = c1.reopen.from_tw
  recv_cold_urg : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled
  recv_cold_cons : c2.recv_cold.consumed = c1.recv_cold.consumed
  ecn_en : c2.ecn.enabled = c1.ecn.enabled
  ecn_red : c2.ecn.reduced_until = c1.ecn.reduced_until
  ecn_cwr : c2.ecn.cwr_owed = c1.ecn.cwr_owed
  ecn_th : c2.ecn.timer_hold = c1.ecn.timer_hold
  keep_alive_owed : c2.keep_alive_owed = c1.keep_alive_owed
  probes_unanswered : c2.probes_unanswered = c1.probes_unanswered
  keep_alive_from : c2.keep_alive_from = c1.keep_alive_from
  outstanding_since : c2.outstanding_since = c1.outstanding_since
  last_heard : c2.last_heard = c1.last_heard
  probe_answered : c2.probe_answered = c1.probe_answered
  has_rx_ack_window : c2.has_rx_ack_window = c1.has_rx_ack_window
  last_rx_ack_window : c2.last_rx_ack_window = c1.last_rx_ack_window
  settings : c2.settings = c1.settings
  recv_buffer : c2.recv_buffer = c1.recv_buffer
  early : c2.early = c1.early
  last_send : c2.incarnation.last_send = c1.incarnation.last_send
  isn : c2.incarnation.isn = c1.incarnation.isn
  resend : c2.incarnation.resend = c1.incarnation.resend
  next_rtt_config : c2.next_rtt_config = c1.next_rtt_config
  orphaned : c2.orphaned = c1.orphaned
  ended : c2.incarnation.ended = c1.incarnation.ended
  listener_port : c2.listener_port = c1.listener_port := by
    first | rfl | assumption
  /-- The flight table is kept. -/
  flight : c2.flight = c1.flight

theorem TwCoreEq.refl {Bf Rn : Type} (c : conn.Conn Bf Rn) : TwCoreEq c c := by
  constructor <;> rfl

/-- `TwCoreEq` without the fields `heard` and the CE step write (`cold_mask`,
`keep_alive_owed`, `probes_unanswered`, `keep_alive_from`, `last_heard`): what the ACK `Go`
path of `arrive_open_general_with` keeps. -/
structure TwCoreW {Bf Rn : Type} (c1 c2 : conn.Conn Bf Rn) : Prop where
  state : c2.state = c1.state
  now : c2.now = c1.now
  generation : c2.generation = c1.generation
  bound : c2.bound = c1.bound
  ends : c2.ends = c1.ends
  reports : c2.reports = c1.reports
  reset : c2.reset = c1.reset
  agreed : c2.agreed = c1.agreed
  recv : c2.recv = c1.recv
  last_ack_sent : c2.last_ack_sent = c1.last_ack_sent
  send_iss : c2.send.iss = c1.send.iss
  send_una : c2.send.una = c1.send.una
  send_next : c2.send.next = c1.send.next
  send_max : c2.send.max = c1.send.max
  send_fin : c2.send.fin = c1.send.fin
  send_buf : c2.send_buffer = c1.send_buffer
  send_wl1 : c2.send.wl1 = c1.send.wl1
  send_wl2 : c2.send.wl2 = c1.send.wl2
  send_window : c2.send.window = c1.send.window
  sacked : c2.sacked = c1.sacked
  nagle : c2.nagle = c1.nagle
  cc : c2.cc = c1.cc
  retrans : c2.retrans = c1.retrans
  user_timeout_ms : c2.user_timeout_ms = c1.user_timeout_ms
  keep_alive_ms : c2.keep_alive_ms = c1.keep_alive_ms
  tos : c2.tos = c1.tos
  hop_limit : c2.hop_limit = c1.hop_limit
  opened : c2.opened = c1.opened
  idle : c2.idle = c1.idle
  ack_delay_ms : c2.ack_delay_ms = c1.ack_delay_ms
  rtt : c2.rtt = c1.rtt
  rtt_config : c2.rtt_config = c1.rtt_config
  congestion : c2.congestion = c1.congestion
  karn : c2.karn = c1.karn
  send_cold : c2.send_cold = c1.send_cold
  tx_base_sum : c2.tx_base_sum = c1.tx_base_sum
  tx_max_len : c2.tx_max_len = c1.tx_max_len
  reopen_from_tw : c2.reopen.from_tw = c1.reopen.from_tw
  recv_cold_urg : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled
  recv_cold_cons : c2.recv_cold.consumed = c1.recv_cold.consumed
  ecn_en : c2.ecn.enabled = c1.ecn.enabled
  ecn_red : c2.ecn.reduced_until = c1.ecn.reduced_until
  ecn_cwr : c2.ecn.cwr_owed = c1.ecn.cwr_owed
  ecn_th : c2.ecn.timer_hold = c1.ecn.timer_hold
  outstanding_since : c2.outstanding_since = c1.outstanding_since
  probe_answered : c2.probe_answered = c1.probe_answered
  settings : c2.settings = c1.settings
  recv_buffer : c2.recv_buffer = c1.recv_buffer
  early : c2.early = c1.early
  last_send : c2.incarnation.last_send = c1.incarnation.last_send
  isn : c2.incarnation.isn = c1.incarnation.isn
  resend : c2.incarnation.resend = c1.incarnation.resend
  next_rtt_config : c2.next_rtt_config = c1.next_rtt_config
  orphaned : c2.orphaned = c1.orphaned
  ended : c2.incarnation.ended = c1.incarnation.ended
  listener_port : c2.listener_port = c1.listener_port := by
    first | rfl | assumption
  /-- The flight table is kept. -/
  flight : c2.flight = c1.flight

theorem TwCoreEq.toW {Bf Rn : Type} {c1 c2 : conn.Conn Bf Rn}
    (h : TwCoreEq c1 c2) : TwCoreW c1 c2 :=
  ⟨h.state, h.now, h.generation, h.bound, h.ends, h.reports, h.reset, h.agreed, h.recv, h.last_ack_sent, h.send_iss, h.send_una, h.send_next, h.send_max, h.send_fin, h.send_buf, h.send_wl1, h.send_wl2, h.send_window, h.sacked, h.nagle, h.cc, h.retrans, h.user_timeout_ms, h.keep_alive_ms, h.tos, h.hop_limit, h.opened, h.idle, h.ack_delay_ms, h.rtt, h.rtt_config, h.congestion, h.karn, h.send_cold, h.tx_base_sum, h.tx_max_len, h.reopen_from_tw, h.recv_cold_urg, h.recv_cold_cons, h.ecn_en, h.ecn_red, h.ecn_cwr, h.ecn_th, h.outstanding_since, h.probe_answered, h.settings, h.recv_buffer, h.early, h.last_send, h.isn, h.resend, h.next_rtt_config, h.orphaned, h.ended, h.listener_port, h.flight⟩

theorem TwCoreW.trans {Bf Rn : Type} {c1 c2 c3 : conn.Conn Bf Rn}
    (h1 : TwCoreW c1 c2) (h2 : TwCoreW c2 c3) : TwCoreW c1 c3 :=
  ⟨h2.state.trans h1.state, h2.now.trans h1.now, h2.generation.trans h1.generation, h2.bound.trans h1.bound, h2.ends.trans h1.ends, h2.reports.trans h1.reports, h2.reset.trans h1.reset, h2.agreed.trans h1.agreed, h2.recv.trans h1.recv, h2.last_ack_sent.trans h1.last_ack_sent, h2.send_iss.trans h1.send_iss, h2.send_una.trans h1.send_una, h2.send_next.trans h1.send_next, h2.send_max.trans h1.send_max, h2.send_fin.trans h1.send_fin, h2.send_buf.trans h1.send_buf, h2.send_wl1.trans h1.send_wl1, h2.send_wl2.trans h1.send_wl2, h2.send_window.trans h1.send_window, h2.sacked.trans h1.sacked, h2.nagle.trans h1.nagle, h2.cc.trans h1.cc, h2.retrans.trans h1.retrans, h2.user_timeout_ms.trans h1.user_timeout_ms, h2.keep_alive_ms.trans h1.keep_alive_ms, h2.tos.trans h1.tos, h2.hop_limit.trans h1.hop_limit, h2.opened.trans h1.opened, h2.idle.trans h1.idle, h2.ack_delay_ms.trans h1.ack_delay_ms, h2.rtt.trans h1.rtt, h2.rtt_config.trans h1.rtt_config, h2.congestion.trans h1.congestion, h2.karn.trans h1.karn, h2.send_cold.trans h1.send_cold, h2.tx_base_sum.trans h1.tx_base_sum, h2.tx_max_len.trans h1.tx_max_len, h2.reopen_from_tw.trans h1.reopen_from_tw, h2.recv_cold_urg.trans h1.recv_cold_urg, h2.recv_cold_cons.trans h1.recv_cold_cons, h2.ecn_en.trans h1.ecn_en, h2.ecn_red.trans h1.ecn_red, h2.ecn_cwr.trans h1.ecn_cwr, h2.ecn_th.trans h1.ecn_th, h2.outstanding_since.trans h1.outstanding_since, h2.probe_answered.trans h1.probe_answered, h2.settings.trans h1.settings,
   h2.recv_buffer.trans h1.recv_buffer, h2.early.trans h1.early, h2.last_send.trans h1.last_send, h2.isn.trans h1.isn,
   h2.resend.trans h1.resend, h2.next_rtt_config.trans h1.next_rtt_config,
   h2.orphaned.trans h1.orphaned, h2.ended.trans h1.ended, h2.listener_port.trans h1.listener_port, h2.flight.trans h1.flight⟩

theorem coldMaskSound_of_coreW {Bf Rn : Type} {c1 c2 : conn.Conn Bf Rn}
    (hs : ColdMaskSound c1) (h : TwCoreW c1 c2) (hcm : c2.cold_mask = c1.cold_mask)
    (hec : c2.ecn.ece_owed = true → c1.ecn.ece_owed = true) : ColdMaskSound c2 :=
  coldMaskSound_of_fields_eq hs hcm h.tos h.hop_limit h.ecn_en (congrArg conn.Agreed.ecn h.agreed)
    (fun x => by rw [h.ecn_th] at x; exact x) hec h.ecn_cwr
    (congrArg conn.SendCold.urgent_active h.send_cold) (congrArg assemble.Runs.len h.early)
    (congrArg conn.Settings.algorithm h.settings) (congrArg assemble.Runs.len h.sacked) h.reopen_from_tw
    (congrArg (fun r => r.r1_advised) h.retrans) h.recv_cold_urg
    (congrArg conn.Agreed.stamps h.agreed) (congrArg conn.SendCold.prev_loss_end h.send_cold)
    (congrArg (fun g => g.recovery) h.congestion) h.state h.send_window
    (congrArg conn.SendCold.sack_dups h.send_cold)

theorem TwCoreEq.with_owes {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (ow : Bool) : TwCoreEq c1 { u with owes := ow } :=
  { h with  }

theorem TwCoreEq.with_owes_ack {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (ow ao : Bool) : TwCoreEq c1 { u with owes := ow, incarnation.ack_owed := ao } :=
  { h with  }

theorem TwCoreEq.with_challenge {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (ao : Bool) (ch : conn.ChallengeLimit) (invAt : U64) :
    TwCoreEq c1 { u with incarnation := { u.incarnation with
      ack_owed := ao, challenge := ch,
      recv_cold := { u.incarnation.recv_cold with invalid_ack_at := invAt } } } :=
  { h with }

theorem TwCoreEq.with_invalid_ack_at {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (invAt : U64) :
    TwCoreEq c1 { u with incarnation.recv_cold.invalid_ack_at := invAt } :=
  { h with }

theorem TwCoreEq.with_tw_again {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (hst : u.state = conn.State.TimeWait) (tm : conn.Timers) (twf : Bool) :
    TwCoreEq c1 { u with
      incarnation.state := conn.State.TimeWait, changed := true, incarnation.timers := tm,
      incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
      incarnation.tw_at_far := twf } :=
  { h with state := hst.symm.trans h.state }

theorem TwCoreEq.with_tw_fin {Bf Rn : Type} {c1 u : conn.Conn Bf Rn}
    (h : TwCoreEq c1 u) (hst : u.state = conn.State.TimeWait) (tm : conn.Timers) (twf : Bool) :
    TwCoreEq c1 { u with
      incarnation.state := conn.State.TimeWait, changed := true, incarnation.ack_owed := true,
      incarnation.timers := tm, incarnation.keep_alive_at := seq.FAR,
      incarnation.user_timeout_at := seq.FAR, incarnation.tw_at_far := twf } :=
  { h with state := hst.symm.trans h.state }

def twRcvNxt {Bf Rn : Type} (row : conn.Conn Bf Rn) : UInt32 :=
  UInt32.ofNat row.recv.next.val

def twRcvWnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  row.recv.edge.val - row.recv.next.val

def twInWin {Bf Rn : Type} (row : conn.Conn Bf Rn) (segSpec : TcpProtoSpec.Segment) : Bool :=
  acceptableWith true true (twRcvNxt row) (twRcvWnd row) segSpec

def twTsVal (inc : Inc Msg) (segSpec : TcpProtoSpec.Segment) : Option UInt32 :=
  if tsOkNow inc.agreed inc.proto then (segSpec.tsValues.map (·.1)).head? else none

def twRstEcho (segSpec : TcpProtoSpec.Segment) : Option UInt32 :=
  if segSpec.header.flags.rst then (segSpec.tsValues.map (·.2)).head? else none

def twInv {Bf Rn : Type} (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment) (now1 : U64) : Bool :=
  match row.agreed.stamps, seg.stamps with
  | .On, some _ => !segSpec.header.flags.rst && decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
  | _, _ => false

/-- The CE mark is honored exactly when `arrive_open_general_with` sets `ece_owed` on an
accepted, processed segment: CE on an ECN row, no RST, acceptable, action `.process`. -/
def twCeHon {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (segSpec : TcpProtoSpec.Segment)
    (act : RxAction) : Bool :=
  dgCeBit dg && !segSpec.header.flags.rst && (match row.agreed.ecn with | .On => true | .Off => false) &&
    (act == .process) && twInWin row segSpec

def twPawsBool {Bf Rn : Type} (c1 : conn.Conn Bf Rn) (seg : arrive.Seg) : Bool :=
  if ((seg.flags &&& arrive.RST) != 0#u8) then false
  else match c1.agreed.stamps, seg.stamps with
    | .On, some (v, _) =>
      lt32 (UInt32.ofNat v.val) (UInt32.ofNat c1.ts_recent.val) &&
      decide (c1.now.val - c1.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs)
    | _, _ => false

/-- The verdict `rxEffect` gives: PAWS, then the window test. -/
def twVerdW {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment) : PawsVerdict :=
  if twPawsBool c1 seg then .rejectSendAck else if twInWin row segSpec then .accept else .outsideWindow

def twVerd {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment) : PawsVerdict :=
  twVerdW row c1 seg segSpec

def twChallengeSuppressed {Bf Rn : Type} (row c1 : conn.Conn Bf Rn)
    (seg : arrive.Seg) (segment : TcpProtoSpec.Segment) (action : RxAction) : Bool :=
  (action == .dropSilent) && !TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c1 &&
    (if segment.header.flags.rst then
      segment.header.seq != twRcvNxt row &&
        decide (rstInCurrentWindow 0 (twRcvWnd row)
          ((segment.header.seq - twRcvNxt row).toNat : Int))
    else segment.header.flags.syn && !twPawsBool c1 seg)

/-- The pacing withholds the reply to a processed segment without text and FIN outside the
window (`LocalConfig.invalidAckPaceMs`). -/
def twReplyPaced {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (seg : arrive.Seg)
    (segment : TcpProtoSpec.Segment) (action : RxAction) : Bool :=
  (action == .process && twVerd row c1 seg segment == .outsideWindow && segment.data.isEmpty &&
    !segment.header.flags.fin) && TcpEffect.invalidAckWithinPace c1

/-- The Timestamps offer an arrival on a TIME-WAIT row is recorded with. A bare
initial <SYN> without RST that is silently dropped reads `offers`, the offer the
host read for the new incarnation (the listener on the port, or the row's own when
there is none); every other arrival reads the row's own setting. -/
def twOffer {Bf Rn : Type} (row : conn.Conn Bf Rn) (segSpec : TcpProtoSpec.Segment)
    (offers : Bool) (act : RxAction) : Bool :=
  if segSpec.isInitialSyn && !segSpec.header.flags.rst && decide (act = .dropSilent) then offers
  else row.settings.offer_timestamps

def twMkRx {Bf Rn : Type} (row c1 : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) (rs : ReceiveState) (offers : Bool)
    (act : RxAction) : Rx :=
  { t := now1.val, bytes := tcpOcts bytes.val,
    arrival := dgArrival dg net segSpec,
    d := { rcvNxt := twRcvNxt row, rcvWnd := twRcvWnd row, inWindow := twInWin row segSpec,
           tsVal := twTsVal inc segSpec, invalidate := twInv row seg segSpec now1,
           rstEcho := twRstEcho segSpec, verdict := twVerd row c1 seg segSpec, action := act,
           queued := rs.queued, rttSampleTicks := none, ceHonored := twCeHon row dg segSpec act,
           timestampOffer := twOffer row segSpec offers act,
           throttled := twChallengeSuppressed row c1 seg segSpec act ||
             twReplyPaced row c1 seg segSpec act } }

theorem twMkRx_policy_read {Bf Rn : Type} (row c1 : conn.Conn Bf Rn)
    (now : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (spec : TcpProtoSpec.Segment) (recv : ReceiveState) (offers : Bool)
    (action : RxAction) :
    let x := twMkRx row c1 now inc dg net bytes seg spec recv offers action
    x.d.timestampOffer = twOffer row spec offers x.d.action ∧ x.d.hostThrottled = false ∧
      (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c1 = false) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [twMkRx, twChallengeSuppressed, twReplyPaced, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true']
  rintro (selected | paced)
  · exact selected.1.2
  · unfold TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable
    rw [paced.2]
    rfl

/-- The record of a processed arrival withheld its reply exactly when the pacing did. -/
theorem twMkRx_replyWithheld {Bf Rn : Type} (row c1 : conn.Conn Bf Rn)
    (now : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (spec : TcpProtoSpec.Segment) (recv : ReceiveState) (offers : Bool) :
    (twMkRx row c1 now inc dg net bytes seg spec recv offers .process).replyWithheld =
      twReplyPaced row c1 seg spec .process := by
  show (_ && (twChallengeSuppressed row c1 seg spec .process ||
    twReplyPaced row c1 seg spec .process)) = _
  have quiet : twChallengeSuppressed row c1 seg spec .process = false := rfl
  rw [quiet, Bool.false_or]
  show ((RxAction.process == .process && twVerd row c1 seg spec == .outsideWindow &&
    spec.data.isEmpty && !spec.header.flags.fin) && twReplyPaced row c1 seg spec .process) = _
  unfold twReplyPaced
  rw [← Bool.and_assoc, Bool.and_self]

/-- Only a processed arrival withholds a reply of this kind. -/
theorem process_of_replyWithheld {x : Rx} (withheld : x.replyWithheld = true) :
    x.d.action = .process := by
  unfold Rx.replyWithheld zeroWindowEmptyAck at withheld
  simp only [Bool.and_eq_true, beq_iff_eq] at withheld
  exact withheld.1.1.1.1

/-- What `note_timestamp` leaves on the row `cX` it runs on (after `arrive_ack_with` and
`heard` on the ACK `Go` path): every field but the timestamp pair is unchanged, and the
timestamp pair is the RFC's after the processed arrival. -/
structure TwTsSummary {Bf Rn : Type} (row c1 cX cTs : conn.Conn Bf Rn) (now1 : U64)
    (inc : Inc Msg) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) (rs : ReceiveState) (offers : Bool) : Prop where
  core : TwCoreEq cX cTs
  mw : cTs.send.max_window = cX.send.max_window
  ch : cTs.challenge = cX.challenge
  ece : cTs.ecn.ece_owed = cX.ecn.ece_owed
  ow : cTs.owes = cX.owes
  ao : cTs.ack_owed = cX.ack_owed
  tim : cTs.timers = cX.timers
  twf : cTs.incarnation.tw_at_far = cX.incarnation.tw_at_far
  kaa : cTs.keep_alive_at = cX.keep_alive_at
  uta : cTs.user_timeout_at = cX.user_timeout_at
  ts : cTs.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .process)]) = some tc →
      tc.st.tsRecent = UInt32.ofNat cTs.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat cTs.last_ack_sent.val ∧
      tc.lastRecordMs = cTs.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < cTs.now.val - cTs.recv_cold.ts_recent_at.val)

end TcpLayerTopCloseArriveTwClassify
