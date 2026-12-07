import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! # TcpLayerTopTimersBurstSent: the tuple step of sent: its timer facts and the sender cursor through it -/

abbrev SentTup (B E : Type) : Type :=
    conn.State × Bool × conn.Idle × conn.Resend × conn.KeepAlive × U32 ×
    U8 × Bool × U16 × U64 × U64 × conn.Ends × U64 × Usize × conn.Agreed ×
    U64 × U64 × U64 × U64 × U64 × U64 × conn.Sending ×
    conn.Receiving × congestion.Congestion × fictionet_core.rtt.Tcp × Option U64 × fictionet_core.rtt.TcpConfig ×
    conn.Opened × conn.Isn × U8 × conn.Answered × Bool ×
    U64 × U64 × U64 × U64 × U64 × U64 × Option fictionet_interface_datagrams.IcmpMessage ×
    conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState ×
    conn.SendCold × conn.RecvCold × conn.Cc × U64 × Option conn.RecoveryExit × conn.Settings ×
    fictionet_core.rtt.TcpConfig ×
    Bool × Bool × Bool × U64 × conn.Bound × conn.Reset × U64 × conn.Reports × conn.ReopenState ×
    assemble.Runs E × ring.Ring B × ring.Ring B × assemble.Runs E × Bool

def tupToConn {B E : Type} : SentTup B E → conn.Conn B E
  | (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, rtt, minRtt, rttConfig, opened, isn, probesUnanswered, probeAnswered, twAtFar,
    lastHeard, keepAliveFrom, lastKeepAlive, outstandingSince, keepAliveAt, userTimeoutAt, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, isnChosenAt, recoveryExit, settings,
    nextRttConfig, orphaned, owes, changed, now, bound, reset, generation, reports, reopen, sacked, sendBuffer,
    recvBuffer, early, _) =>
    { incarnation := {
        state, ack_owed := ackOwed, idle, resend, keep_alive_owed := keepAliveOwed,
        ts_recent := tsRecent, cold_mask := coldMask, has_rx_ack_window := hasRxAckWindow,
        last_rx_ack_window := lastRxAckWindow, last_ack_sent := lastAckSent, last_send := lastSend,
        ends, tx_base_sum := txBaseSum, tx_max_len := txMaxLen, agreed,
        timers := { retransmit, persist, time_wait := timeWait, ack, idle := idleTimer, wake },
        send, recv, congestion, rtt, min_rtt_sample := minRtt, rtt_config := rttConfig, opened, isn,
        probes_unanswered := probesUnanswered, probe_answered := probeAnswered,
        last_heard := lastHeard, keep_alive_from := keepAliveFrom, last_keep_alive := lastKeepAlive,
        outstanding_since := outstandingSince,
        keep_alive_at := keepAliveAt, user_timeout_at := userTimeoutAt, soft_error := softError,
        retrans, karn, challenge, ecn, send_cold := sendCold, recv_cold := recvCold, cc, tw_at_far := twAtFar,
        isn_chosen_at := isnChosenAt },
      recovery_exit := recoveryExit, settings, next_rtt_config := nextRttConfig, orphaned, owes, changed, now, bound, reset, generation, reports, reopen, sacked,
      send_buffer := sendBuffer, recv_buffer := recvBuffer, early }

/-- The retry-timer block of `output.Conn.sent` returns the send state it was given (both
arms end in `ok (_, s5, _, _, _)`): from its result equation `h`, the returned send equals
the given one. -/
macro "tup_send_eq" h:ident : tactic => `(tactic| (
  split at $h:ident
  · obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    obtain ⟨_, _, $h:ident⟩ := bind_ok_inv $h:ident
    obtain ⟨⟨_, _, _, _, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    exact (Prod.mk.inj (Prod.mk.inj (ok_inj $h:ident)).2).1.symm
  · obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    exact (Prod.mk.inj (Prod.mk.inj (ok_inj $h:ident)).2).1.symm))

structure SentTupleKept {B E : Type} (self5 c2 : conn.Conn B E)
    (plan : output.Plan) (prev_max end1 : U64) : Prop where
  state : c2.incarnation.state = self5.incarnation.state
  ack_owed : c2.incarnation.ack_owed = self5.incarnation.ack_owed
  resend : c2.incarnation.resend = self5.incarnation.resend
  keep_alive_owed : c2.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed
  send : c2.incarnation.send = self5.incarnation.send
  rtt : c2.incarnation.rtt = self5.incarnation.rtt
  isn : c2.incarnation.isn = self5.incarnation.isn
  probes_unanswered : c2.incarnation.probes_unanswered = self5.incarnation.probes_unanswered
  probe_answered : (c2.incarnation.probe_answered = self5.incarnation.probe_answered ∨
    (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c2.incarnation.probe_answered = conn.Answered.No))
  reset : c2.reset = self5.reset
  keep_alive_ms : c2.settings.keep_alive_ms = self5.settings.keep_alive_ms
  user_timeout_ms : c2.settings.user_timeout_ms = self5.settings.user_timeout_ms
  last_heard : c2.incarnation.last_heard = self5.incarnation.last_heard
  keep_alive_from : c2.incarnation.keep_alive_from = self5.incarnation.keep_alive_from
  outstanding_since : c2.incarnation.outstanding_since = self5.incarnation.outstanding_since
  reopen : c2.reopen = self5.reopen
  rxt : c2.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt
  retransmit : c2.incarnation.timers.retransmit = self5.incarnation.timers.retransmit
  time_wait : (c2.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
    c2.incarnation.tw_at_far = self5.incarnation.tw_at_far)
  ack : c2.incarnation.timers.ack = self5.incarnation.timers.ack
  idle : c2.incarnation.timers.idle = self5.incarnation.timers.idle
  deferred_bit : (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  initial_window_count : c2.incarnation.send_cold.iw_sent =
    if plan.text > 0#u64 then
      if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
        if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
        then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
        else self5.incarnation.send_cold.iw_sent
      else self5.incarnation.send_cold.iw_sent
    else self5.incarnation.send_cold.iw_sent
  first_handoff : c2.retrans.first_handoff = self5.retrans.first_handoff
  ecn_timer_hold : c2.ecn.timer_hold = self5.ecn.timer_hold
  last_keep_alive : c2.incarnation.last_keep_alive = self5.incarnation.last_keep_alive

end TcpLayerTopTimersBurstSent
