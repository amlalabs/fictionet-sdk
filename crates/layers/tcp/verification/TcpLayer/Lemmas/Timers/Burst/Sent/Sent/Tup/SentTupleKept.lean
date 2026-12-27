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
    conn.Receiving × congestion.Congestion × U128 × fictionet_core.rtt.Tcp × Option U64 × fictionet_core.rtt.TcpConfig ×
    conn.Opened × conn.Isn × U8 × conn.Answered × Bool ×
    U64 × U64 × U64 × U64 × U64 × U64 × Option user.CallError × Option fictionet_interface_datagrams.IcmpMessage ×
    conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState ×
    conn.SendCold × conn.RecvCold × conn.Cc × U64 × Option conn.RecoveryExit × conn.Settings ×
    fictionet_core.rtt.TcpConfig ×
    Bool × Bool × Bool × U64 × conn.Bound × Option U16 × conn.Reset × U64 × conn.Reports × conn.ReopenState ×
    assemble.Runs E × flight.Flight E × ring.Ring B × ring.Ring B × assemble.Runs E × Bool

abbrev sentTupOfConn {B E : Type} (c : conn.Conn B E) (tc : Bool) : SentTup B E :=
  (c.incarnation.state, c.incarnation.ack_owed, c.incarnation.idle, c.incarnation.resend,
   c.incarnation.keep_alive_owed, c.incarnation.ts_recent, c.incarnation.cold_mask,
   c.incarnation.has_rx_ack_window, c.incarnation.last_rx_ack_window, c.incarnation.last_ack_sent,
   c.incarnation.last_send, c.incarnation.ends, c.incarnation.tx_base_sum, c.incarnation.tx_max_len,
   c.incarnation.agreed, c.incarnation.timers.retransmit, c.incarnation.timers.persist,
   c.incarnation.timers.time_wait, c.incarnation.timers.ack, c.incarnation.timers.idle,
   c.incarnation.timers.wake, c.incarnation.send, c.incarnation.recv, c.incarnation.congestion, c.incarnation.wait_v6,
   c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.rtt_config, c.incarnation.opened,
   c.incarnation.isn, c.incarnation.probes_unanswered, c.incarnation.probe_answered,
   c.incarnation.tw_at_far, c.incarnation.last_heard, c.incarnation.idle_timeout_from,
   c.incarnation.keep_alive_from,
   c.incarnation.last_keep_alive, c.incarnation.keep_alive_at,
   c.incarnation.user_timeout_at, c.incarnation.ended, c.incarnation.soft_error, c.incarnation.retrans,
   c.incarnation.karn, c.incarnation.challenge, c.incarnation.ecn, c.incarnation.send_cold,
   c.incarnation.recv_cold, c.incarnation.cc, c.incarnation.isn_chosen_at, c.recovery_exit,
   c.settings, c.next_rtt_config, c.orphaned, c.owes, c.changed, c.now, c.bound, c.listener_port, c.reset, c.generation, c.reports, c.reopen,
   c.sacked, c.flight, c.send_buffer, c.recv_buffer, c.early, tc)

private abbrev sentRowAndTimer {B E : Type} : SentTup B E → conn.Conn B E × Bool
  | (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, waitV6, rtt, minRtt, rttConfig, opened, isn, probesUnanswered, probeAnswered, twAtFar,
    lastHeard, idleTimeoutFrom, keepAliveFrom, lastKeepAlive, keepAliveAt, userTimeoutAt, ended, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, isnChosenAt, recoveryExit, settings,
    nextRttConfig, orphaned, owes, changed, now, bound, listenerPort, reset, generation, reports, reopen, sacked, flight, sendBuffer,
    recvBuffer, early, timerChanged) =>
    let row : conn.Conn B E :=
        { incarnation := {
            state, ack_owed := ackOwed, idle, resend, keep_alive_owed := keepAliveOwed,
            ts_recent := tsRecent, cold_mask := coldMask, has_rx_ack_window := hasRxAckWindow,
            last_rx_ack_window := lastRxAckWindow, last_ack_sent := lastAckSent, last_send := lastSend,
            ends, tx_base_sum := txBaseSum, tx_max_len := txMaxLen, agreed,
            timers := { retransmit, persist, time_wait := timeWait, ack, idle := idleTimer, wake },
            send, recv, congestion, wait_v6 := waitV6, rtt, min_rtt_sample := minRtt, rtt_config := rttConfig, opened, isn,
            probes_unanswered := probesUnanswered, probe_answered := probeAnswered,
            last_heard := lastHeard, idle_timeout_from := idleTimeoutFrom,
            keep_alive_from := keepAliveFrom, last_keep_alive := lastKeepAlive,
            keep_alive_at := keepAliveAt, user_timeout_at := userTimeoutAt, ended, soft_error := softError,
            retrans, karn, challenge, ecn, send_cold := sendCold, recv_cold := recvCold, cc, tw_at_far := twAtFar,
            isn_chosen_at := isnChosenAt },
          recovery_exit := recoveryExit, settings, next_rtt_config := nextRttConfig, orphaned, owes, changed, now, bound, listener_port := listenerPort, reset, generation, reports, reopen, sacked,
          flight, send_buffer := sendBuffer, recv_buffer := recvBuffer, early }
    (row, timerChanged)

def tupToConn {B E : Type} (tuple : SentTup B E) : conn.Conn B E :=
  (sentRowAndTimer tuple).1

def sentTupChanged {B E : Type} (tuple : SentTup B E) : Bool :=
  (sentRowAndTimer tuple).2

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
  idle_clocks : (c2.incarnation.last_heard, c2.incarnation.idle_timeout_from) =
    (self5.incarnation.last_heard, self5.incarnation.idle_timeout_from)
  keep_alive_from : c2.incarnation.keep_alive_from = self5.incarnation.keep_alive_from
  retry_since : c2.incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since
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
