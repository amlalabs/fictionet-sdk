import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.BackoffWaitingFirst
import Library
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutOk
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Output.Probing
import TcpLayer.Lemmas.Data.Tick.ProbeTimeoutSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTick

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv)

/-- What a retransmission timeout leaves of a row out of SYN-RECEIVED: a closed row, or the row with its connection. -/
abbrev TimeoutLeaves {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) : Prop :=
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (c.incarnation.send.max ≠ c.incarnation.send.una → c'.sacked.len = 0#usize) ∧
      (c'.sacked.len = 0#usize ∨ c'.sacked = c.sacked) ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now = c.now ∧
      ((c'.incarnation.state = .Closed ∧ c'.reports.pending = true ∧ c'.sacked.len = 0#usize) ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.incarnation.send.max_window = c.incarnation.send.max_window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.owes = c.owes ∧
         TcpEffect.DelayedAck c c' ∧
         c'.reset = c.reset ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           (c'.incarnation.resend = .No ∨
           (c'.incarnation.resend = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
             c.incarnation.send.window = 0#u64))) ∧
         c'.incarnation.idle = c.incarnation.idle ∧
         (c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
           c.incarnation.send.max = c.incarnation.send.una) ∧
         (c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.keep_alive_at.val = keepAliveDeadline c')) ∧
         (c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             ((c.incarnation.probe_answered = .Yes →
                c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
               c'.incarnation.user_timeout_at.val = userTimeoutDeadline c'))) ∧
         c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
         c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
         c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         ((c'.incarnation.congestion.recover = c.incarnation.congestion.recover ∨
           (c.incarnation.send.max ≠ c.incarnation.send.una ∧
             c'.incarnation.congestion.recover.val = c.incarnation.send.max.val - 1)) ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧
             c'.incarnation.congestion.recover = c.incarnation.send.una)) ∧
         (c'.incarnation.congestion.cwnd = c.incarnation.congestion.mss ∨
           c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd) ∧
         (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
           0 < c.incarnation.congestion.ssthresh.val →
           0 < c'.incarnation.congestion.cwnd.val ∧ 0 < c'.incarnation.congestion.ssthresh.val) ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           c'.incarnation.timers.ack = c.incarnation.timers.ack) ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
         (c'.incarnation.timers.idle = c.incarnation.timers.idle ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.timers.idle.val =
               min c'.incarnation.keep_alive_at.val c'.incarnation.user_timeout_at.val)) ∧
         (c.incarnation.send.max ≠ c.incarnation.send.una →
           c'.incarnation.send.next = c.incarnation.send.una) ∧
         (c.incarnation.send.max = c.incarnation.send.una →
           c'.incarnation.send.next = c.incarnation.send.next) ∧
         c'.flight = TcpEffect.flightCancelled c.flight))

/-- With nothing outstanding the timeout backs off the RTO and rearms the idle deadlines that are on. -/
private theorem waiting_first_leaves {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E} {now : U64}
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer) (hwf_rx : RingWf lwB c.recv_buffer)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hmu : c.incarnation.send.max = c.incarnation.send.una)
    (hdef_i : ((TcpLayerRetransmitTimeout.advised
      (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).incarnation.cold_mask.val &&&
        conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hr1_pend : c.reports.pending = true →
      (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).reports.pending = true)
    (backoff : output.Conn.backoff_waiting_first bR bM eR eM
      (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) now
      (TcpLayerRetransmitTimeout.synUnacked (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) = ok c') :
    TimeoutLeaves lwB c c' := by
  obtain ⟨t_rtt, rto, expired, waited⟩ := TcpEffect.backoff_waiting_first_tail bR bM eR eM backoff
  have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
    obtain ⟨expected, ran, value⟩ := ok_of_spec
      (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt _ hrtt_cfg hrtt_b)
    obtain rfl := Library.ok_inj (expired.symm.trans ran)
    rw [value]
    exact RttSpec.FiniteTcp.expire_bounded
      ⟨RttProofs.config c.incarnation.rtt_config, hrtt_cfg⟩ (RttProofs.tcp c.incarnation.rtt) _ hrtt_b
  let backed : conn.Conn B E :=
    { c with
      incarnation.cold_mask := TcpEffect.backoffColdMask (TcpLayerRetransmitTimeout.advised
        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)))
      incarnation.send_cold := { (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)).incarnation.send_cold with sack_dups := 0#u8 }
      incarnation.retrans := (TcpLayerRetransmitTimeout.advised
        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).incarnation.retrans
      reports := (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).reports
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send
        (TcpLayerRetransmitTimeout.synUnacked (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)))
      incarnation.timers.retransmit := core.num.U64.saturating_add now rto
      incarnation.rtt := t_rtt
      incarnation.congestion.recover := c.incarnation.send.una
      incarnation.keep_alive_owed := conn.KeepAlive.No
      flight := TcpEffect.flightCancelled c.flight }
  have rearm : ∃ (ko : conn.KeepAlive) (ackOwed : Bool) (ackAt ka ut idle wake : U64),
      c' = { backed with
          incarnation.keep_alive_owed := ko
          incarnation.ack_owed := ackOwed
          incarnation.keep_alive_at := ka
          incarnation.user_timeout_at := ut
          incarnation.timers.ack := ackAt
          incarnation.timers.idle := idle
          incarnation.timers.wake := wake } ∧
      TcpEffect.DelayedAck c
        { backed with
          incarnation.keep_alive_owed := ko
          incarnation.ack_owed := ackOwed
          incarnation.keep_alive_at := ka
          incarnation.user_timeout_at := ut
          incarnation.timers.ack := ackAt
          incarnation.timers.idle := idle
          incarnation.timers.wake := wake } ∧
      ((ka = c.incarnation.keep_alive_at ∧ ut = c.incarnation.user_timeout_at ∧
          idle = c.incarnation.timers.idle) ∨
        (c.incarnation.idle = .On ∧
          ka.val = keepAliveDeadline { backed with incarnation.keep_alive_owed := ko } ∧
          ((c.incarnation.probe_answered = .Yes →
              c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
            ut.val = userTimeoutDeadline backed) ∧ idle.val = min ka.val ut.val)) := by
    rcases waited with ⟨_, rfl⟩ | ⟨mode, tail⟩
    · exact ⟨conn.KeepAlive.No, c.incarnation.ack_owed, c.incarnation.timers.ack,
        c.incarnation.keep_alive_at, c.incarnation.user_timeout_at,
        c.incarnation.timers.idle, c.incarnation.timers.wake, rfl, .kept rfl rfl,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨ko, ackOwed, ackAt, -, hda, arm⟩ :=
        TcpLayerTopTimersBackoffIdle.backoff_idle_tail bR bM eR eM backed c' now rfl tail
      obtain ⟨ka, ut, idle, wake, arm', deadline, _, _, keepAlive, userTimeout⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
          { backed with
            incarnation.keep_alive_owed := ko,
            incarnation.ack_owed := ackOwed,
            incarnation.timers := { backed.incarnation.timers with ack := ackAt } }
      exact ⟨ko, ackOwed, ackAt, ka, ut, idle, wake, Library.ok_inj (arm.symm.trans arm'),
        (.kept rfl rfl : TcpEffect.DelayedAck c backed).trans (hda.trans_same rfl rfl) rfl rfl,
        Or.inr ⟨mode, keepAlive, userTimeout, deadline⟩⟩
  obtain ⟨ko, ackOwed, ackAt, ka, ut, idle, wake, rfl, hda, deadlines⟩ := rearm
  let after : conn.Conn B E :=
    { backed with
      incarnation.keep_alive_owed := ko
      incarnation.ack_owed := ackOwed
      incarnation.keep_alive_at := ka
      incarnation.user_timeout_at := ut
      incarnation.timers.ack := ackAt
      incarnation.timers.idle := idle
      incarnation.timers.wake := wake }
  have kaFrame : ka = c.incarnation.keep_alive_at ∨
      (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
        ka.val = keepAliveDeadline after) := by
    rcases deadlines with ⟨keepAlive, _, _⟩ | ⟨enabled, keepAlive, _, _⟩
    · exact Or.inl keepAlive
    · exact Or.inr ⟨hmu, enabled, keepAlive⟩
  have utFrame : ut = c.incarnation.user_timeout_at ∨
      (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
        ((c.incarnation.probe_answered = .Yes →
            c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
          ut.val = userTimeoutDeadline after)) := by
    rcases deadlines with ⟨_, userTimeout, _⟩ | ⟨enabled, _, userTimeout, _⟩
    · exact Or.inl userTimeout
    · exact Or.inr ⟨hmu, enabled, userTimeout⟩
  have idleFrame : idle = c.incarnation.timers.idle ∨
      (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
        idle.val = min ka.val ut.val) := by
    rcases deadlines with ⟨_, _, old⟩ | ⟨enabled, _, _, rearmed⟩
    · exact Or.inl old
    · exact Or.inr ⟨hmu, enabled, rearmed⟩
  have hdef_b : (after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have hrearms_false : TcpEffect.rearms (TcpLayerRetransmitTimeout.advised
        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) = false := by
      have hns : TcpEffect.inSynReceived (TcpLayerRetransmitTimeout.advised
          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) = false := by
        unfold TcpEffect.inSynReceived
        change (match c.incarnation.state with | .SynReceived => true | _ => false) = false
        cases hs : c.incarnation.state <;> simp_all
      simp [TcpEffect.rearms, TcpEffect.halfOpenPassive, hns]
    change (TcpEffect.backoffColdMask _).val &&& conn.COLD_DEFERRED.val = _
    unfold TcpEffect.backoffColdMask
    rw [hrearms_false]
    exact hdef_i
  refine ⟨hwf_tx, hwf_rx, rfl, rfl, rfl, rfl, fun h => absurd hmu h,
    Or.inr rfl, hrtt_cfg, ht_rtt_b, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hda, rfl, fun h => absurd hmu h, rfl, Or.inr hmu,
    kaFrame, utFrame, rfl, rfl, rfl, hdef_b, hr1_pend, rfl, Or.inr ⟨hmu, rfl⟩,
    Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩, fun h => absurd hmu h, rfl, idleFrame,
    fun h => absurd hmu h, fun _ => rfl, rfl⟩⟩

/-- Every branch of `retransmit_timeout` apart from SYN-RECEIVED. When nothing
is outstanding (`send.max = send.una`) the timer only backs off: the send
cursor, the resend mark and the SACK table stay as they were. Otherwise the
SACK table is emptied. -/
theorem output_retransmit_timeout_guarded_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧ TimeoutLeaves lwB c c' := by
  obtain ⟨c', hrun⟩ :=
    TcpLayerRetransmitTimeoutOk.retransmit_timeout_ok bR bM eR eM c now hrtt_cfg hrtt_b hmss
  refine ⟨c', hrun, ?_⟩
  have cleared := conn.Conn.clear_limited_transmit_eq bR bM eR eM (TcpLayerRetransmitTimeout.retransmitCancelled c)
  -- The R1 marks keep `COLD_DEFERRED` and a pending report.
  have hdef_i : ((TcpLayerRetransmitTimeout.advised
      (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).incarnation.cold_mask.val &&&
        conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    show ((TcpLayerRetransmitTimeout.coldMask (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).val &&&
      conn.COLD_DEFERRED.val) = _
    unfold TcpLayerRetransmitTimeout.coldMask
    split
    · exact (or_cold_rx_deferred _).trans (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred (TcpLayerRetransmitTimeout.retransmitCancelled c))
    · exact TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred (TcpLayerRetransmitTimeout.retransmitCancelled c)
  have hr1_pend : c.reports.pending = true →
      (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).reports.pending =
        true := by
    intro pending
    show (TcpLayerRetransmitTimeout.r1Reports (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))).pending = true
    unfold TcpLayerRetransmitTimeout.r1Reports
    split
    · rfl
    · exact pending
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM c now c').mp hrun with
  | listen clear _ _ synRcvd _ _ =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    exact absurd synRcvd hne_synr
  | @close _ _ _ _ sb ea sa clear _ _ _ _ sendClear earlyClear sackedClear closeRow =>
    -- The second retry limit: the connection closes.
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨_, row', -, run, shape, -⟩ := TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM
      (TcpLayerRetransmitTimeout.aborted
        (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) sb ea sa)
    obtain rfl := Library.ok_inj (closeRow.symm.trans run)
    subst shape
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c.send_buffer hwf_tx
    obtain rfl := Library.ok_inj (sendClear.symm.trans hrtx)
    rw [TcpEffect.runs_clear_eq] at earlyClear sackedClear
    obtain rfl := Library.ok_inj earlyClear
    obtain rfl := Library.ok_inj sackedClear
    exact ⟨hrtx_wf, hwf_rx, hrtx_st, rfl, rfl, rfl, fun _ => rfl, Or.inl rfl, hrtt_cfg, hrtt_b,
      rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | waitingFirst clear _ _ hmu backoff =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    exact waiting_first_leaves lwB hne_synr hwf_tx hwf_rx hrtt_cfg hrtt_b hmu hdef_i hr1_pend backoff
  | @retransmit _ _ _ _ st en red un _ sa cwr cg cc t clear _ _ hmu sackedClear _ cut refresh expire _ _ rearm =>
    -- Data outstanding: back off congestion, rewind the send cursor, rearm.
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨hcg_mss, hcg_rec, hcg_cw, hcg_pos⟩ :
        cg.mss = c.incarnation.congestion.mss ∧
        (cg.recover = c.incarnation.congestion.recover ∨
          (c.incarnation.send.max ≠ c.incarnation.send.una ∧
            cg.recover.val = c.incarnation.send.max.val - 1)) ∧
        (cg.cwnd = c.incarnation.congestion.mss ∨ cg.cwnd = c.incarnation.congestion.cwnd) ∧
        (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
          0 < c.incarnation.congestion.ssthresh.val → 0 < cg.cwnd.val ∧ 0 < cg.ssthresh.val) := by
      have hclosed : ∀ g, (TcpLayerRetransmitTimeout.closedCut (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) g).mss = g.mss ∧
          (TcpLayerRetransmitTimeout.closedCut (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) g).recover = g.recover ∧
          (TcpLayerRetransmitTimeout.closedCut (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) g).cwnd = g.cwnd ∧
          (TcpLayerRetransmitTimeout.closedCut (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) g).ssthresh =
            g.ssthresh := fun g => by
        unfold TcpLayerRetransmitTimeout.closedCut
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      cases cut with
      | @reno fl cg0 _ _ timeout =>
        obtain ⟨cg1, hcg1, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
          congestion_timeout_spec c.incarnation.congestion fl c.incarnation.send.max
            (TcpLayerRetransmitTimeout.unaResent (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) hmss
        obtain rfl := Library.ok_inj (timeout.symm.trans hcg1)
        obtain ⟨cm, cr, ccw, css⟩ := hclosed cg0
        exact ⟨cm.trans hm, Or.inr ⟨hmu, by rw [cr]; exact hrec⟩, Or.inl (ccw.trans hcw),
          fun hm_pos _ hss => ⟨by rw [ccw, hcw]; exact hm_pos, by rw [css]; exact hss_pos hm_pos hss⟩⟩
      | @cubic fl cg0 cb _ _ timeout =>
        obtain ⟨cg1, cb1, hcg1, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
          congestion_cubic_timeout_spec c.incarnation.congestion c.incarnation.cc.cubic fl
            c.incarnation.send.max
            (TcpLayerRetransmitTimeout.unaResent (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) hmss
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (timeout.symm.trans hcg1))
        obtain ⟨cm, cr, ccw, css⟩ := hclosed cg0
        exact ⟨cm.trans hm, Or.inr ⟨hmu, by rw [cr]; exact hrec⟩, Or.inl (ccw.trans hcw),
          fun hm_pos _ hss => ⟨by rw [ccw, hcw]; exact hm_pos, by rw [css]; exact hss_pos hm_pos hss⟩⟩
    have hresend : c.incarnation.send.max ≠ c.incarnation.send.una →
        (TcpLayerRetransmitTimeout.resendOf (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) un = .No ∨
          (TcpLayerRetransmitTimeout.resendOf (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c)) un = .First ∧
            c.incarnation.send.una ≠ c.incarnation.send.iss ∧ c.incarnation.send.window = 0#u64)) := by
      intro _
      unfold TcpLayerRetransmitTimeout.resendOf TcpLayerRetransmitTimeout.zeroWindow
      split
      · rename_i zero
        simp only [Bool.and_eq_true, decide_eq_true_eq] at zero
        exact Or.inr ⟨rfl, zero.1.1, zero.1.2⟩
      · exact Or.inl rfl
    rw [TcpEffect.runs_clear_eq] at sackedClear
    obtain rfl := Library.ok_inj sackedClear
    obtain ⟨mask, hmask, hdef2⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
      (TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
        { c.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr red cc)
    obtain rfl := Library.ok_inj (refresh.symm.trans hmask)
    cases rearm with
    | arm resumes _ =>
      exfalso
      simp only [Bool.and_eq_true] at resumes
      exact hne_synr ((TcpEffect.halfOpenPassive_iff _).mp resumes.1).1
    | keep _ =>
    obtain ⟨t', ht', ht'_eq⟩ := ok_of_spec
      (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt
        (TcpLayerRetransmitTimeout.synUnacked (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))) hrtt_cfg hrtt_b)
    obtain rfl := Library.ok_inj (expire.symm.trans ht')
    have ht_rtt_b : (RttProofs.tcp t).Bounded := by
      rw [ht'_eq]
      exact RttSpec.FiniteTcp.expire_bounded
        ⟨RttProofs.config c.incarnation.rtt_config, hrtt_cfg⟩ (RttProofs.tcp c.incarnation.rtt) _ hrtt_b
    have hnext : c.incarnation.send.max ≠ c.incarnation.send.una →
        TcpLayerRetransmitTimeout.nextFrom (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
          { TcpLayerRetransmitTimeout.cutRow (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled c))
              { c.sacked with len := 0#usize, dropped := 0#u64 } st en cg cwr red cc with
            incarnation.cold_mask := mask } = c.incarnation.send.una := by
      intro _
      unfold TcpLayerRetransmitTimeout.nextFrom
      split
      · rename_i same
        exact same.symm
      · rfl
    exact ⟨hwf_tx, hwf_rx, rfl, rfl, rfl, rfl, fun _ => rfl, Or.inl rfl, hrtt_cfg, ht_rtt_b, rfl, rfl, rfl,
      Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .kept rfl rfl, rfl, hresend, rfl,
        Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, hdef2.trans hdef_i, hr1_pend, hcg_mss,
        Or.inl hcg_rec, hcg_cw, hcg_pos, fun _ => rfl, rfl, Or.inl rfl, hnext, fun h => absurd h hmu, rfl⟩⟩

theorem output_tick_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.tick bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now.val = max now.val c.now.val ∧
      (c'.incarnation.state = .Closed ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.incarnation.send.max_window = c.incarnation.send.max_window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧
         (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
  have hnow'v : (TcpEffect.tickClock c now).val = max now.val c.now.val := by
    unfold TcpEffect.tickClock
    by_cases h : now > c.now
    · have : c.now.val < now.val := h
      simp only [h, ↓reduceIte]; omega
    · have : ¬ c.now.val < now.val := h
      simp only [h, ↓reduceIte]; omega
  obtain ⟨tw_due, htw_due⟩ := conn_time_wait_due_ok bR bM eR eM (TcpEffect.tickClocked c now) now
  cases tw_due with
  | true =>
    obtain ⟨wake, hwake⟩ := TcpLayerTier1.reached_ok c.incarnation.timers.wake now
    obtain ⟨c', hc', hc'eq, -⟩ := arrive_close_row_spec bR bM eR eM (TcpEffect.tickTwCloseRow c now)
    have hrun : output.Conn.tick bR bM eR eM c now = ok c' :=
      TcpEffect.tick_of_run bR bM eR eM (.time_wait_close htw_due hwake hc')
    exact ⟨c', hrun, by rw [hc'eq]; exact hwf_tx, by rw [hc'eq]; exact hwf_rx,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]; exact hnow'v, Or.inl (by rw [hc'eq])⟩
  | false =>
    cases hwake : TcpEffect.tickWakeDue c now with
    | false =>
      have hrun : output.Conn.tick bR bM eR eM c now = ok (TcpEffect.tickClocked c now) :=
        TcpEffect.tick_of_run bR bM eR eM (.quiet htw_due hwake)
      exact ⟨TcpEffect.tickClocked c now, hrun, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl,
        hrtt_cfg, hrtt_b, rfl, rfl, hnow'v,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => h,
          rfl, fun h => h, rfl, rfl⟩⟩
    | true =>
      cases hfw2 : TcpEffect.isFinWait2Due c now with
      | true =>
        obtain ⟨c', discard, frame, _⟩ := flush_and_close_spec (eR := eR) (eM := eM)
          lwB (TcpEffect.tickOwedRow c now) hwf_tx hwf_rx
        exact ⟨c', TcpEffect.tick_of_run bR bM eR eM (.fin_wait_2_deleted htw_due hwake hfw2 discard),
          frame.send_wf, frame.recv_wf, frame.send_storage, congrArg ring.Ring.storage frame.recv_kept, frame.early_rows,
          frame.sacked_rows, by rw [frame.rtt_config]; exact hrtt_cfg,
          by rw [frame.rtt]; exact hrtt_b, frame.generation, frame.ends,
          (congrArg UScalar.val frame.now).trans hnow'v, Or.inl frame.state_closed⟩
      | false =>
        obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
          alive_idle_due_spec lwB lwE (TcpEffect.tickOwedRow c now) now hwf_tx hwf_rx
        cases closed with
        | true =>
          have hrun : output.Conn.tick bR bM eR eM c now = ok c1 :=
            TcpEffect.tick_of_run bR bM eR eM (.idle_closed htw_due hwake hfw2 hidle)
          have hst1 := (hcl_t rfl).state_closed
          have htx1 := (hcl_t rfl).send_wf
          have hrx1 := (hcl_t rfl).recv_wf
          have htxst1 := (hcl_t rfl).send_storage
          have hrxst1 := congrArg ring.Ring.storage (hcl_t rfl).recv_kept
          have he1 := (hcl_t rfl).early_rows
          have hs1 := (hcl_t rfl).sacked_rows
          have hrtt_c1 := (hcl_t rfl).rtt_config
          have hrtt_b1 := (hcl_t rfl).rtt
          have hgen1 := (hcl_t rfl).generation
          have hends1 := (hcl_t rfl).ends
          have hnow1 := (hcl_t rfl).now
          exact ⟨c1, hrun, htx1, hrx1, htxst1, hrxst1, he1, hs1,
            by rw [hrtt_c1]; exact hrtt_cfg, by rw [hrtt_b1]; exact hrtt_b,
            hgen1, hends1, by rw [hnow1]; exact hnow'v, Or.inl hst1⟩
        | false =>
          have hc1eq := (hcl_f rfl).row_eq
          have hc1_da := (hcl_f rfl).delayed_ack
          have hc1_tw := (hcl_f rfl).time_wait
          have retrans_step : ∃ c2, TcpEffect.TickRetransRun bR bM eR eM c1 now c2 ∧
              RingWf lwB c2.send_buffer ∧ RingWf lwB c2.recv_buffer ∧
              c2.send_buffer.storage = c.send_buffer.storage ∧
              c2.recv_buffer.storage = c.recv_buffer.storage ∧
              c2.early.rows = c.early.rows ∧
              c2.sacked.rows = c.sacked.rows ∧
              (RttProofs.config c2.incarnation.rtt_config).Valid ∧
              (RttProofs.tcp c2.incarnation.rtt).Bounded ∧
              c2.generation = c.generation ∧ c2.incarnation.ends = c.incarnation.ends ∧
              c2.now.val = max now.val c.now.val ∧
              (c2.incarnation.state = .Closed ∨
                (c2.incarnation.state = c.incarnation.state ∧
                 c2.incarnation.send.iss = c.incarnation.send.iss ∧
                 c2.incarnation.send.una = c.incarnation.send.una ∧
                 c2.incarnation.send.max = c.incarnation.send.max ∧
                 c2.incarnation.send.window = c.incarnation.send.window ∧
                 c2.incarnation.send.max_window = c.incarnation.send.max_window ∧
                 c2.send_buffer = c.send_buffer ∧ c2.incarnation.send.fin = c.incarnation.send.fin ∧
                 c2.incarnation.recv = c.incarnation.recv ∧
                 c2.recv_buffer = c.recv_buffer ∧ c2.early = c.early ∧
                 c2.incarnation.agreed = c.incarnation.agreed ∧ c2.reset = c.reset ∧
                 c2.owes = true ∧
                 (c.incarnation.ack_owed = true → c2.incarnation.ack_owed = true) ∧
                 (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
                   (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                 (c.reports.pending = true → c2.reports.pending = true) ∧
                 c2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
                 c2.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
            obtain ⟨b2, hb2⟩ := TcpLayerTier1.reached_ok c1.incarnation.timers.retransmit now
            cases b2 with
            | false =>
              exact ⟨c1, .not_due hb2, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq]; exact hrtt_cfg, by rw [hc1eq]; exact hrtt_b,
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]; exact hnow'v,
                Or.inr ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                  by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                  by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], fun h => hc1_da.owed_mono h,
                  by rw [hc1eq], fun h => by rw [hc1eq]; exact h, by rw [hc1eq], hc1_tw⟩⟩
            | true =>
              by_cases hecn :
                  ((c1.incarnation.send.max = c1.incarnation.send.una) &&
                    c1.incarnation.ecn.timer_hold) = true
              · cases hfh : c1.incarnation.retrans.first_handoff with
                | None =>
                  have hde := TcpLayerTier1.eceDataEnd_read c1.incarnation.send
                  obtain ⟨c2, hrefresh, hc2eq, hdef2⟩ := refresh_cold_mask_spec bR bM eR eM
                    (TcpEffect.tickEcnReleased c1 seq.FAR (TcpLayerTier1.eceDataEnd c1.incarnation.send))
                  exact ⟨c2, .ecn_hold_none hb2 hecn hfh hde hrefresh,
                    by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hrtt_cfg,
                    by rw [hc2eq, hc1eq]; exact hrtt_b, by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                    Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], fun h => by rw [hc2eq]; exact hc1_da.owed_mono h,
                      hdef2.trans (by rw [hc1eq]),
                      fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                      by rw [hc2eq]; exact hc1_tw⟩⟩
                | Deferred =>
                  obtain ⟨rto, hrto⟩ : ∃ rto,
                      conn.Conn.rto_ms bR bM eR eM (TcpEffect.tickEcnUnhold c1) = ok rto :=
                    ⟨_, TcpEffect.rto_ms_eq bR bM eR eM _⟩
                  obtain ⟨retryDue, hretry⟩ := TcpLayerTier1.reached_ok
                    (core.num.U64.saturating_add c1.incarnation.retrans.retry_since rto) now
                  cases retryDue with
                  | false =>
                    obtain ⟨c2, hrefresh, hc2eq, hdef2⟩ := refresh_cold_mask_spec bR bM eR eM
                      (TcpEffect.tickEcnReleased c1
                        (core.num.U64.saturating_add c1.incarnation.retrans.retry_since rto)
                        c1.incarnation.ecn.reduced_until)
                    exact ⟨c2, .ecn_hold_deferred_wait hb2 hecn hfh hrto hretry hrefresh,
                      by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hrtt_cfg,
                      by rw [hc2eq, hc1eq]; exact hrtt_b, by rw [hc2eq, hc1eq],
                      by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                      Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                        by rw [hc2eq, hc1eq],
                        by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                        by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                        by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                        by rw [hc2eq, hc1eq], fun h => by rw [hc2eq]; exact hc1_da.owed_mono h,
                        hdef2.trans (by rw [hc1eq]),
                        fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                        by rw [hc2eq]; exact hc1_tw⟩⟩
                  | true =>
                    have hde := TcpLayerTier1.eceDataEnd_read c1.incarnation.send
                    obtain ⟨self3, hrefresh, hs3eq, hdef3⟩ := refresh_cold_mask_spec bR bM eR eM
                      (TcpEffect.tickEcnReleased c1
                        (core.num.U64.saturating_add c1.incarnation.retrans.retry_since rto)
                        (TcpLayerTier1.eceDataEnd c1.incarnation.send))
                    obtain ⟨c2, hto, htx2, hrx2, htxst, hrxst, hest, hsst, -, -, hrtt_c2, hrtt_b2,
                      hgen2, hends2, hnow2, hdisj⟩ := output_retransmit_timeout_guarded_spec lwB lwE self3 now
                        (by rw [hs3eq, hc1eq]; exact hne_synr)
                        (by rw [hs3eq, hc1eq]; exact hwf_tx) (by rw [hs3eq, hc1eq]; exact hwf_rx)
                        (by rw [hs3eq, hc1eq]; exact hmss) (by rw [hs3eq, hc1eq]; exact hrtt_cfg)
                        (by rw [hs3eq, hc1eq]; exact hrtt_b)
                    refine ⟨c2, .ecn_hold_deferred_due hb2 hecn hfh hrto hretry hde hrefresh hto,
                      htx2, hrx2, by rw [htxst, hs3eq, hc1eq], by rw [hrxst, hs3eq, hc1eq],
                      by rw [hest, hs3eq, hc1eq], by rw [hsst, hs3eq, hc1eq], hrtt_c2, hrtt_b2,
                      by rw [hgen2, hs3eq, hc1eq], by rw [hends2, hs3eq, hc1eq],
                      by rw [hnow2, hs3eq, hc1eq]; exact hnow'v, ?_⟩
                    rcases hdisj with ⟨hcl2, -, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2,
                      hrecv2, hrb2, hear2, hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2,
                      hm2, -, -, -, -, htw2, -, -⟩
                    · exact Or.inl hcl2
                    · exact Or.inr ⟨by rw [hst2, hs3eq, hc1eq], by rw [hiss2, hs3eq, hc1eq],
                        by rw [huna2, hs3eq, hc1eq], by rw [hmax2, hs3eq, hc1eq],
                        by rw [hwin2, hs3eq, hc1eq], by rw [hmw2, hs3eq, hc1eq], by rw [hbuf2, hs3eq, hc1eq],
                        by rw [hfin2, hs3eq, hc1eq], by rw [hrecv2, hs3eq, hc1eq],
                        by rw [hrb2, hs3eq, hc1eq], by rw [hear2, hs3eq, hc1eq],
                        by rw [hag2, hs3eq, hc1eq], by rw [hrst2, hs3eq, hc1eq],
                        by rw [howes2, hs3eq, hc1eq],
                        fun h => hack2.owed_mono (by rw [hs3eq]; exact hc1_da.owed_mono h),
                        by rw [hdef2]; exact hdef3.trans (by rw [hc1eq]),
                        fun h => hrep2 (by rw [hs3eq, hc1eq]; exact h), by rw [hm2, hs3eq, hc1eq],
                        by rw [htw2, hs3eq]; exact hc1_tw⟩
              · have hecn_f := Bool.eq_false_iff.mpr hecn
                obtain ⟨c2, hto, htx2, hrx2, htxst, hrxst, hest, hsst, -, -, hrtt_c2, hrtt_b2,
                  hgen2, hends2, hnow2, hdisj⟩ := output_retransmit_timeout_guarded_spec lwB lwE c1 now
                    (by rw [hc1eq]; exact hne_synr)
                    (by rw [hc1eq]; exact hwf_tx) (by rw [hc1eq]; exact hwf_rx)
                    (by rw [hc1eq]; exact hmss) (by rw [hc1eq]; exact hrtt_cfg)
                    (by rw [hc1eq]; exact hrtt_b)
                refine ⟨c2, .timeout hb2 hecn_f hto,
                  htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                  by rw [hest, hc1eq], by rw [hsst, hc1eq], hrtt_c2, hrtt_b2,
                  by rw [hgen2, hc1eq], by rw [hends2, hc1eq], by rw [hnow2, hc1eq]; exact hnow'v, ?_⟩
                rcases hdisj with ⟨hcl2, -, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2,
                  hrecv2, hrb2, hear2, hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2,
                  hm2, -, -, -, -, htw2, -, -⟩
                · exact Or.inl hcl2
                · exact Or.inr ⟨by rw [hst2, hc1eq], by rw [hiss2, hc1eq], by rw [huna2, hc1eq],
                    by rw [hmax2, hc1eq], by rw [hwin2, hc1eq], by rw [hmw2, hc1eq], by rw [hbuf2, hc1eq], by rw [hfin2, hc1eq],
                    by rw [hrecv2, hc1eq], by rw [hrb2, hc1eq], by rw [hear2, hc1eq],
                    by rw [hag2, hc1eq], by rw [hrst2, hc1eq], by rw [howes2, hc1eq],
                    fun h => hack2.owed_mono (hc1_da.owed_mono h), by rw [hdef2, hc1eq],
                    fun h => hrep2 (by rw [hc1eq]; exact h), by rw [hm2, hc1eq], by rw [htw2, hc1_tw]⟩
          obtain ⟨c2, hretrans, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2,
            hgen2, hends2, hnow2, hdisj⟩ := retrans_step
          obtain ⟨ackDue, hack⟩ := TcpLayerTier1.reached_ok c2.incarnation.timers.ack now
          obtain ⟨persistDue, hpersist⟩ := TcpLayerTier1.reached_ok c2.incarnation.timers.persist now
          have hack_owed : c2.incarnation.ack_owed = true →
              TcpEffect.tickAckOwed c2 ackDue = true := by
            unfold TcpEffect.tickAckOwed
            cases ackDue <;> simp
          have plain : (persistDue = true → TcpEffect.probing (TcpEffect.tickAcked c2 ackDue) = false) →
              ∃ t' : conn.Timers, t'.time_wait = c2.incarnation.timers.time_wait ∧
                output.Conn.tick bR bM eR eM c now = ok (TcpEffect.tickTailRow c2 ackDue t') := fun quiet => by
            cases persistDue with
            | false =>
              refine ⟨_, ?_, TcpEffect.tick_of_run bR bM eR eM
                (.timers htw_due hwake hfw2 hidle hretrans (.not_due hack hpersist (TcpEffect.settle_eq _)))⟩
              rfl
            | true =>
              obtain ⟨_, unsent⟩ := conn_unsent_ok bR bM eR eM (TcpEffect.tickAcked c2 ackDue)
              refine ⟨_, ?_, TcpEffect.tick_of_run bR bM eR eM (.timers htw_due hwake hfw2 hidle hretrans
                (.persist_due hack hpersist (quiet rfl) unsent (TcpEffect.settle_eq _)))⟩
              rfl
          by_cases quiet : persistDue = true → TcpEffect.probing (TcpEffect.tickAcked c2 ackDue) = false
          · obtain ⟨t', htw', hrun⟩ := plain quiet
            refine ⟨TcpEffect.tickTailRow c2 ackDue t', hrun, htx2, hrx2, htxst, hrxst, hest, hsst,
              hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
            rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2, hrecv2, hrb2, hear2,
              hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
            · exact Or.inl hcl2
            · exact Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2, hrecv2, hrb2, hear2, hag2, hrst2,
                fun _ => howes2, fun h => hack_owed (hack2 h), hdef2, hrep2, hm2, htw'.trans htw2⟩
          obtain ⟨rfl, probes⟩ := Classical.not_imp.mp quiet
          have probes := Bool.eq_true_of_not_eq_false probes
          obtain ⟨out, tail⟩ := probing_tail_ok bR bM eR eM probes hpersist
          have run := TcpEffect.tick_of_run bR bM eR eM
            (.timers htw_due hwake hfw2 hidle hretrans (.probing hack hpersist probes tail))
          cases tail with
          | early =>
            refine ⟨_, run, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
            rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2, hrecv2, hrb2, hear2,
              hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
            · exact Or.inl hcl2
            · exact Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2, hrecv2, hrb2, hear2, hag2, hrst2,
                fun _ => howes2, fun h => hack_owed (hack2 h), hdef2, hrep2, hm2, htw2⟩
          | ended _ timeout =>
            obtain ⟨-, -, count⟩ | ⟨goesOn, -⟩ := TcpEffect.probe_timeout_cases probes timeout
            swap
            · cases goesOn
            have notReceived : c2.incarnation.state ≠ .SynReceived := by
              rcases hdisj with hcl2 | ⟨hst2, -⟩
              · rw [hcl2]; nofun
              · rw [hst2]; exact hne_synr
            obtain ⟨hcl, owx, orx, osx, orsx, oe, os, ocfg, ortt, ogen, oends, onow⟩ :=
              timeout_ended_closed (c := TcpEffect.tickAcked c2 ackDue) lwB notReceived htx2 hrx2 count
            exact ⟨out, run, owx, orx, osx.trans htxst, orsx.trans hrxst, oe.trans hest, os.trans hsst,
              by rw [ocfg]; exact hrtt_c2, by rw [ortt]; exact hrtt_b2, ogen.trans hgen2,
              oends.trans hends2, by rw [onow]; exact hnow2, Or.inl hcl⟩
          | owed _ timeout =>
            obtain ⟨ended, -⟩ | ⟨-, -, rfl⟩ := TcpEffect.probe_timeout_cases probes timeout
            · cases ended
            refine ⟨_, run, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
            rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2, hrecv2, hrb2, hear2,
              hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
            · exact Or.inl hcl2
            · refine Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hmw2, hbuf2, hfin2, hrecv2, hrb2, hear2, hag2, hrst2,
                fun _ => howes2, fun h => ?_, (TcpEffect.timedOut_bit _ _
                  (by rewrite [conn.COLD_RX_eq, conn.COLD_DEFERRED_eq]; decide)).trans hdef2, fun h => ?_, hm2, htw2⟩
              · change (_ || TcpEffect.tickAckOwed c2 ackDue) = true
                rw [hack_owed (hack2 h), Bool.or_true]
              · change (TcpEffect.timedOut (TcpEffect.tickAcked c2 ackDue)).reports.pending = true
                rcases TcpEffect.timedOut_eq (TcpEffect.tickAcked c2 ackDue) with same | same <;> rw [same]
                · exact hrep2 h
                · change (TcpLayerRetransmitTimeout.r1Reports (TcpEffect.tickAcked c2 ackDue)).pending = true
                  unfold TcpLayerRetransmitTimeout.r1Reports
                  split
                  · rfl
                  · exact hrep2 h

end TcpLayerTopDataTick
