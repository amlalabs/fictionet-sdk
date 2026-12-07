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
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.ReopenStateHasSaved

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
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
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
           c'.incarnation.send.next = c.incarnation.send.next))) := by
  unfold output.Conn.retransmit_timeout
  obtain ⟨m0, sc0, hcl, hm0⟩ := clear_limited_transmit_spec bR bM eR eM c
  rw [hcl, bind_ok]
  dsimp only
  refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
  intro since _
  obtain ⟨el, hel, -⟩ := ok_of_spec (sub0_spec now since)
  refine bind_ok_cont hel ?_
  refine bind_cont (P := fun p : conn.Settings × U64 => p.1 = c.settings)
    (by split <;> exact ⟨_, rfl, rfl⟩) ?_
  rintro ⟨s, r2⟩ hs
  dsimp only at hs
  subst hs
  refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
  intro pa _
  refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
  intro cnt _
  refine bind_cont
    (P := fun x : U8 × Bool × Bool × conn.Settings × conn.Reports =>
      (x.1.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      x.2.2.2.1 = c.settings ∧
      (c.reports.pending = true → x.2.2.2.2.pending = true)) ?_ ?_
  · split
    · split
      · simp only [bind_ok]
        refine ⟨_, rfl, ?_⟩
        exact ⟨hm0, rfl, fun h => h⟩
      · cases c.settings.reports <;>
          simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨_, rfl, ?_⟩
          exact ⟨(or_cold_rx_deferred m0).trans hm0, rfl, fun h => h⟩
        · refine ⟨_, rfl, ?_⟩
          exact ⟨(or_cold_rx_deferred m0).trans hm0, rfl, fun _ => rfl⟩
    · refine ⟨_, rfl, ?_⟩
      exact ⟨hm0, rfl, fun h => h⟩
  rintro ⟨i1, b1, b2, s1, r⟩ ⟨hdef_i, hs1, hr1_pend⟩
  dsimp only at hdef_i hs1 hr1_pend
  subst hs1
  split
  · -- The second retry limit: the connection closes.
    refine bind_cont (P := fun p : conn.State × Bool => p.1 = c.incarnation.state ∧ p.2 = false) ?_ ?_
    · cases hst : c.incarnation.state <;> first | exact absurd hst hne_synr | exact ⟨_, rfl, rfl, rfl⟩
    rintro ⟨s2, b3⟩ ⟨hs2, hb3⟩
    dsimp only at hs2 hb3
    subst hs2 hb3
    refine bind_cont (P := fun _ => True)
      (by rewrite [conn.ReopenState.has_saved_eq]; split <;> exact ⟨_, rfl, trivial⟩) ?_
    intro b4 _
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine bind_cont (P := fun b5 => b5 = false) ?_ ?_
    · cases hst : c.incarnation.state <;> first | exact absurd hst hne_synr | exact ⟨_, rfl, rfl⟩
    rintro b5 rfl
    refine bind_cont (P := fun p : conn.Opened × Bool => p.1 = c.incarnation.opened) ?_ ?_
    · cases c.incarnation.opened <;> exact ⟨_, rfl, rfl⟩
    rintro ⟨o, b6⟩ ho
    dsimp only at ho
    subst ho
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨rtx, hrtx, hrtx_st, -, -, hrtx_wf, -⟩ := ring_clear_spec lwB c.send_buffer hwf_tx
    obtain ⟨rrx, hrrx, hrrx_st, -, -, hrrx_wf, -⟩ := ring_clear_spec lwB c.recv_buffer hwf_rx
    refine bind_ok_cont hrtx ?_
    refine bind_ok_cont hrrx ?_
    refine bind_ok_cont (TcpEffect.runs_clear_eq eR eM c.early) ?_
    refine bind_ok_cont (TcpEffect.runs_clear_eq eR eM c.sacked) ?_
    refine exists_ok_of (arrive_close_row_spec bR bM eR eM _) ?_
    rintro c' ⟨hc'eq, -, -⟩
    exact ⟨by rw [hc'eq]; exact hrtx_wf, by rw [hc'eq]; exact hrrx_wf,
      by rw [hc'eq]; exact hrtx_st, by rw [hc'eq]; exact hrrx_st,
      by rw [hc'eq], by rw [hc'eq], fun _ => by rw [hc'eq], Or.inl (by rw [hc'eq]),
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      Or.inl ⟨by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]⟩⟩
  · split
    · -- Back off the RTO and rearm enabled idle deadlines.
      rename_i hmu
      unfold output.Conn.backoff_waiting_first
      refine bind_ok_cont (TcpLayerTier1.waiting_first_ecn_read _ _) ?_
      obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
        (RttProofs.tcp_expire_spec c.incarnation.rtt_config c.incarnation.rtt
          (decide (c.incarnation.send.una = c.incarnation.send.iss)) hrtt_cfg hrtt_b)
      have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
        rw [ht_rtt_eq]
        exact RttSpec.FiniteTcp.expire_bounded
          ⟨RttProofs.config c.incarnation.rtt_config, hrtt_cfg⟩ (RttProofs.tcp c.incarnation.rtt) _ hrtt_b
      refine bind_ok_cont ht_rtt ?_
      refine bind_exists_cont ⟨_, TcpEffect.rto_ms_eq bR bM eR eM _⟩ ?_
      intro rto
      refine bind_ok_cont rfl ?_
      let backed : conn.Conn B E :=
        { c with
          incarnation.cold_mask := i1
          incarnation.send_cold := sc0
          incarnation.retrans := { c.incarnation.retrans with
            retransmissions := cnt, r1_advised := b1, negative_advice_owed := b2 }
          reports := r
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil c.send (decide (c.send.una = c.send.iss))
          incarnation.timers.retransmit := core.num.U64.saturating_add now rto
          incarnation.rtt := t_rtt
          incarnation.congestion.recover := c.incarnation.send.una
          incarnation.keep_alive_owed := conn.KeepAlive.No }
      have rearm : ∃ (ko : conn.KeepAlive) (ackOwed : Bool) (ackAt ka ut idle wake : U64),
          (do
            let active ← alive.Conn.idle_on bR bM eR eM backed
            if active then do
              let s1 ← alive.Conn.arm_idle bR bM eR eM backed
              let b1 ← seq.reached s1.incarnation.keep_alive_at now
              if b1 then do
                let s2 ← alive.Conn.keep_alive_due bR bM eR eM s1 now
                alive.Conn.arm_idle bR bM eR eM s2
              else ok s1
            else ok backed) =
            ok { backed with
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
        rw [alive_idle_on_spec, bind_ok]
        cases mode : c.incarnation.idle with
        | Off =>
          refine ⟨conn.KeepAlive.No, c.incarnation.ack_owed, c.incarnation.timers.ack,
            c.incarnation.keep_alive_at, c.incarnation.user_timeout_at,
            c.incarnation.timers.idle, c.incarnation.timers.wake, ?_, .kept rfl rfl,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
          rfl
        | On =>
          obtain ⟨after, tail⟩ :=
            TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok bR bM eR eM backed now
          obtain ⟨ko, ackOwed, ackAt, -, hda, arm⟩ :=
            TcpLayerTopTimersBackoffIdle.backoff_idle_tail bR bM eR eM backed after now rfl tail
          obtain ⟨ka, ut, idle, wake, arm', deadline, _, _, keepAlive, userTimeout⟩ :=
            TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
              { backed with
                incarnation.keep_alive_owed := ko,
                incarnation.ack_owed := ackOwed,
                incarnation.timers := { backed.incarnation.timers with ack := ackAt } }
          refine ⟨ko, ackOwed, ackAt, ka, ut, idle, wake, ?_,
            (.kept rfl rfl : TcpEffect.DelayedAck c backed).trans (hda.trans_same rfl rfl) rfl rfl,
            Or.inr ⟨rfl, keepAlive, userTimeout, deadline⟩⟩
          exact (ite_eq_left rfl).trans (tail.trans (arm.symm.trans arm'))
      obtain ⟨ko, ackOwed, ackAt, ka, ut, idle, wake, arm, hda, deadlines⟩ := rearm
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
      refine ⟨after, arm, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl, fun h => absurd hmu h,
        Or.inr rfl, hrtt_cfg, ht_rtt_b, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hda, rfl, fun h => absurd hmu h, rfl, Or.inr hmu,
        kaFrame, utFrame, rfl, rfl, rfl, hdef_i, hr1_pend, rfl, Or.inr ⟨hmu, rfl⟩,
        Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩, fun h => absurd hmu h, rfl, idleFrame,
        fun h => absurd hmu h, fun _ => rfl⟩⟩
    · -- Data outstanding: back off congestion, rewind the send cursor, rearm.
      rename_i hmu
      refine bind_ok_cont (TcpEffect.runs_clear_eq eR eM c.sacked) ?_
      refine bind_cont (P := fun p : congestion.Recovery × Bool => p.1 = c.incarnation.congestion.recovery) ?_ ?_
      · cases c.incarnation.congestion.recovery <;> exact ⟨_, rfl, rfl⟩
      rintro ⟨rec, b3⟩ hrec
      dsimp only at hrec
      subst hrec
      refine bind_cont (P := fun _ => True) ?_ ?_
      · split
        · simp only [lift, bind_ok]
          exact bind_exists_cont ⟨_, TcpEffect.max64_eq _ _⟩ (fun _ => ⟨_, rfl, trivial⟩)
        · exact ⟨_, rfl, trivial⟩
      rintro ⟨pls, ple⟩ -
      refine bind_cont (P := fun _ => True) ⟨_, TcpLayerTier1.flight_beyond_probe_ok _, trivial⟩ ?_
      intro beyond _
      refine bind_cont
        (P := fun x : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings =>
          x.1 = c.incarnation.agreed ∧
          x.2.1.mss = c.incarnation.congestion.mss ∧
          (x.2.1.recover = c.incarnation.congestion.recover ∨
            (c.incarnation.send.max ≠ c.incarnation.send.una ∧
              x.2.1.recover.val = c.incarnation.send.max.val - 1)) ∧
          (x.2.1.cwnd = c.incarnation.congestion.mss ∨ x.2.1.cwnd = c.incarnation.congestion.cwnd) ∧
          (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
            0 < c.incarnation.congestion.ssthresh.val →
            0 < x.2.1.cwnd.val ∧ 0 < x.2.1.ssthresh.val) ∧
          x.2.2.2.2 = c.settings) ?_ ?_
      · split
        · obtain ⟨recover, hrecover, hrecover_val⟩ :=
            ok_of_spec (sub0_spec c.incarnation.send.max 1#u64)
          refine bind_ok_cont hrecover ?_
          exact ⟨_, rfl, rfl, rfl, Or.inr ⟨hmu, hrecover_val⟩, Or.inr rfl, fun _ hcw hss => ⟨hcw, hss⟩, rfl⟩
        · refine bind_cont (P := fun p : conn.Ecn × Bool => p.1 = c.incarnation.agreed.ecn) ?_ ?_
          · cases c.incarnation.agreed.ecn <;> exact ⟨_, rfl, rfl⟩
          rintro ⟨e, b5⟩ he
          dsimp only at he
          subst he
          refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
          intro b6 _
          obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.incarnation.send.una c.incarnation.send.max
          refine bind_ok_cont hfl ?_
          split
          · obtain ⟨cg, hcg, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
              congestion_timeout_spec
                { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                fl c.incarnation.send.max (c.incarnation.send.una < sc0.timer_resent_end) hmss
            simp only [hcg, bind_ok, uncurry_apply_pair]
            split <;> (simp only [bind_ok]; exact ⟨_, rfl, rfl, hm, Or.inr ⟨hmu, hrec⟩, Or.inl hcw,
              fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩, rfl⟩)
          · obtain ⟨cg, cb1, hcg, hm, hcw, -, -, hrec, -, hss_pos⟩ :=
              congestion_cubic_timeout_spec
                { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                c.incarnation.cc.cubic fl c.incarnation.send.max
                (c.incarnation.send.una < sc0.timer_resent_end) hmss
            simp only [hcg, bind_ok, uncurry_apply_pair]
            split <;> (simp only [bind_ok]; exact ⟨_, rfl, rfl, hm, Or.inr ⟨hmu, hrec⟩, Or.inl hcw,
              fun hm_pos _ hss => ⟨by simpa [hcw] using hm_pos, hss_pos hm_pos hss⟩, rfl⟩)
      rintro ⟨a, cg, b4, cc1, s2⟩ ⟨ha_eq, hcg_mss, hcg_rec, hcg_cw, hcg_pos, hs2⟩
      dsimp only at ha_eq hcg_mss hcg_rec hcg_cw hcg_pos hs2
      subst hs2
      refine bind_cont (refresh_cold_mask_spec bR bM eR eM _) ?_
      rintro self2 ⟨hs2eq, hdef2⟩
      obtain ⟨t_rtt, ht_rtt, ht_rtt_eq⟩ := ok_of_spec
        (RttProofs.tcp_expire_spec self2.incarnation.rtt_config self2.incarnation.rtt
          (decide (c.incarnation.send.una = c.incarnation.send.iss))
          (by rw [hs2eq]; exact hrtt_cfg) (by rw [hs2eq]; exact hrtt_b))
      have ht_rtt_b : (RttProofs.tcp t_rtt).Bounded := by
        rw [ht_rtt_eq]
        exact RttSpec.FiniteTcp.expire_bounded
          ⟨RttProofs.config self2.incarnation.rtt_config, by rw [hs2eq]; exact hrtt_cfg⟩
          (RttProofs.tcp self2.incarnation.rtt) _ (by rw [hs2eq]; exact hrtt_b)
      refine bind_ok_cont ht_rtt ?_
      refine bind_cont (P := fun n => n = c.incarnation.send.una) ?_ ?_
      · split
        · rename_i h; exact ⟨_, rfl, by rw [hs2eq]; exact h.symm⟩
        · exact ⟨_, rfl, by rw [hs2eq]⟩
      rintro nxt rfl
      refine bind_exists_cont (conn_unsent_ok bR bM eR eM _) ?_
      intro uns
      refine bind_cont (P := fun r : conn.Resend => r = .No ∨
          (r = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
            c.incarnation.send.window = 0#u64)) ?_ ?_
      · split
        · rename_i h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨_, rfl, Or.inr ⟨rfl, h.1.1, h.1.2⟩⟩
        · exact ⟨_, rfl, Or.inl rfl⟩
      rintro r4 hr4
      refine bind_exists_cont ⟨_, TcpEffect.rto_ms_eq bR bM eR eM _⟩ ?_
      intro rto
      refine bind_ok_cont rfl ?_
      refine ⟨_, rfl, by rw [hs2eq]; exact hwf_tx, by rw [hs2eq]; exact hwf_rx,
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], fun _ => by rw [hs2eq],
        Or.inl (by rw [hs2eq]), by rw [hs2eq]; exact hrtt_cfg, ht_rtt_b,
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], Or.inr ?_⟩
      exact ⟨by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], by rw [hs2eq],
        by rw [hs2eq]; exact ha_eq, by rw [hs2eq], .kept (by rw [hs2eq]) (by rw [hs2eq]), by rw [hs2eq], fun _ => hr4,
        by rw [hs2eq], Or.inl (by rw [hs2eq]), Or.inl (by rw [hs2eq]), Or.inl (by rw [hs2eq]),
        by rw [hs2eq], by rw [hs2eq], by rw [hs2eq], hdef2.trans hdef_i, fun hp => by rw [hs2eq]; exact hr1_pend hp,
        by rw [hs2eq]; exact hcg_mss, by rw [hs2eq]; exact Or.inl hcg_rec, by rw [hs2eq]; exact hcg_cw,
        fun h1 h2 h3 => by rw [hs2eq]; exact hcg_pos h1 h2 h3, fun _ => by rw [hs2eq], by rw [hs2eq],
        Or.inl (by rw [hs2eq]), fun _ => rfl,
        fun h => absurd h hmu⟩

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
  unfold output.Conn.tick
  obtain ⟨now', hnow', hnow'v⟩ : ∃ now' : U64,
      (if now > c.now then ok now else ok c.now) = ok now' ∧ now'.val = max now.val c.now.val := by
    by_cases h : now > c.now
    · have : c.now.val < now.val := h
      exact ⟨now, by simp only [h, ↓reduceIte], by omega⟩
    · have : ¬ c.now.val < now.val := h
      exact ⟨c.now, by simp only [h, ↓reduceIte], by omega⟩
  obtain ⟨tw_due, htw_due⟩ := conn_time_wait_due_ok bR bM eR eM { c with now := now' } now
  rw [hnow', bind_ok, htw_due, bind_ok, TcpLayerTier1.reached_eq_le_lt, bind_ok]
  have hclose_tw : ∃ c',
      arrive.Conn.close_row bR bM eR eM
        { c with owes := true, now := now',
                 reports := { c.reports with close := .Normal, pending := true } } = ok c' ∧
      RingWf lwB c'.send_buffer ∧ RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧ c'.sacked.rows = c.sacked.rows ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.now.val = max now.val c.now.val ∧
      (c'.incarnation.state = .Closed ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧ c'.reset = c.reset ∧
         (c.owes = true → c'.owes = true) ∧
         (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait)) := by
    obtain ⟨c', hc', hc'eq, -⟩ := arrive_close_row_spec bR bM eR eM
      { c with owes := true, now := now',
               reports := { c.reports with close := .Normal, pending := true } }
    exact ⟨c', hc', by rw [hc'eq]; exact hwf_tx, by rw [hc'eq]; exact hwf_rx,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq], by rw [hc'eq],
      by rw [hc'eq]; exact hrtt_cfg, by rw [hc'eq]; exact hrtt_b,
      by rw [hc'eq], by rw [hc'eq], by rw [hc'eq]; exact hnow'v, Or.inl (by rw [hc'eq])⟩
  split
  · cases tw_due
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
        alive_idle_due_spec lwB lwE { c with owes := true, now := now' } now hwf_tx hwf_rx
      simp only [hidle, bind_ok, uncurry_apply_pair]
      cases closed
      · simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTier1.reached_eq_le_lt, bind_ok]
        have hc1eq := (hcl_f rfl).row_eq
        have hc1_da := (hcl_f rfl).delayed_ack
        have hc1_tw := (hcl_f rfl).time_wait
        refine bind_cont (P := fun c2 : conn.Conn B E =>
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
               c2.incarnation.timers.time_wait = c.incarnation.timers.time_wait))) ?_ ?_
        · split
          · split
            · -- The hold release restores a retained deadline, then runs a due retry.
              rw [TcpLayerTier1.eceDataEnd_read]
              refine bind_cont (P := fun _ : conn.FirstHandoff × Bool => True) ?_ ?_
              · cases c1.incarnation.retrans.first_handoff <;> exact ⟨_, rfl, trivial⟩
              rintro ⟨fh, pending⟩ -
              refine bind_exists_cont ?_ ?_
              · split
                · obtain ⟨r, hr, -⟩ := TcpEffect.rto_ms_exists bR bM eR eM
                    ({ c1 with
                      incarnation.retrans.first_handoff := fh,
                      incarnation.ecn.timer_hold := false } : conn.Conn B E)
                  exact ⟨_, by rw [hr, bind_ok]⟩
                · exact ⟨_, rfl⟩
              intro deadline
              refine bind_exists_cont (by split <;> exact ⟨_, rfl⟩) ?_
              intro reduced
              refine bind_cont (refresh_cold_mask_spec bR bM eR eM _) ?_
              rintro c2 ⟨hc2eq, hdef2⟩
              split
              · refine exists_ok_of (output_retransmit_timeout_guarded_spec lwB lwE c2 now
                  (by rw [hc2eq, hc1eq]; exact hne_synr)
                  (by rw [hc2eq, hc1eq]; exact hwf_tx) (by rw [hc2eq, hc1eq]; exact hwf_rx)
                  (by rw [hc2eq, hc1eq]; exact hmss) (by rw [hc2eq, hc1eq]; exact hrtt_cfg)
                  (by rw [hc2eq, hc1eq]; exact hrtt_b)) ?_
                rintro c3 ⟨htx3, hrx3, htxst, hrxst, hest, hsst, -, -, hrtt_c3, hrtt_b3,
                  hgen3, hends3, hnow3, hdisj⟩
                refine ⟨htx3, hrx3, by rw [htxst, hc2eq, hc1eq], by rw [hrxst, hc2eq, hc1eq],
                  by rw [hest, hc2eq, hc1eq], by rw [hsst, hc2eq, hc1eq], hrtt_c3, hrtt_b3,
                  by rw [hgen3, hc2eq, hc1eq], by rw [hends3, hc2eq, hc1eq],
                  by rw [hnow3, hc2eq, hc1eq]; exact hnow'v, ?_⟩
                rcases hdisj with ⟨hcl3, -, -⟩ | ⟨hst3, hiss3, huna3, hmax3, hwin3, -, hbuf3, hfin3,
                  hrecv3, hrb3, hear3, hag3, howes3, hack3, hrst3, -, -, -, -, -, -, -, -, hdef3, hrep3,
                  hm3, -, -, -, -, htw3, -, -⟩
                · exact Or.inl hcl3
                · exact Or.inr ⟨by rw [hst3, hc2eq, hc1eq], by rw [hiss3, hc2eq, hc1eq],
                    by rw [huna3, hc2eq, hc1eq], by rw [hmax3, hc2eq, hc1eq],
                    by rw [hwin3, hc2eq, hc1eq], by rw [hbuf3, hc2eq, hc1eq],
                    by rw [hfin3, hc2eq, hc1eq], by rw [hrecv3, hc2eq, hc1eq],
                    by rw [hrb3, hc2eq, hc1eq], by rw [hear3, hc2eq, hc1eq],
                    by rw [hag3, hc2eq, hc1eq], by rw [hrst3, hc2eq, hc1eq],
                    by rw [howes3, hc2eq, hc1eq],
                    fun h => hack3.owed_mono (by rw [hc2eq]; exact hc1_da.owed_mono h),
                    by rw [hdef3]; exact hdef2.trans (by rw [hc1eq]),
                    fun h => hrep3 (by rw [hc2eq, hc1eq]; exact h), by rw [hm3, hc2eq, hc1eq],
                    by rw [htw3, hc2eq]; exact hc1_tw⟩
              · exact ⟨c2, rfl, by rw [hc2eq, hc1eq]; exact hwf_tx, by rw [hc2eq, hc1eq]; exact hwf_rx,
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq]; exact hrtt_cfg, by rw [hc2eq, hc1eq]; exact hrtt_b,
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq]; exact hnow'v,
                  Or.inr ⟨by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                    by rw [hc2eq, hc1eq], fun h => by rw [hc2eq]; exact hc1_da.owed_mono h,
                    hdef2.trans (by rw [hc1eq]),
                    fun h => by rw [hc2eq, hc1eq]; exact h, by rw [hc2eq, hc1eq],
                    by rw [hc2eq]; exact hc1_tw⟩⟩
            · refine exists_ok_of (output_retransmit_timeout_guarded_spec lwB lwE c1 now
                (by rw [hc1eq]; exact hne_synr)
                (by rw [hc1eq]; exact hwf_tx) (by rw [hc1eq]; exact hwf_rx)
                (by rw [hc1eq]; exact hmss) (by rw [hc1eq]; exact hrtt_cfg)
                (by rw [hc1eq]; exact hrtt_b)) ?_
              rintro c2 ⟨htx2, hrx2, htxst, hrxst, hest, hsst, -, -, hrtt_c2, hrtt_b2,
                hgen2, hends2, hnow2, hdisj⟩
              refine ⟨htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], hrtt_c2, hrtt_b2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], by rw [hnow2, hc1eq]; exact hnow'v, ?_⟩
              rcases hdisj with ⟨hcl2, -, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, -, hbuf2, hfin2,
                hrecv2, hrb2, hear2, hag2, howes2, hack2, hrst2, -, -, -, -, -, -, -, -, hdef2, hrep2,
                hm2, -, -, -, -, htw2, -, -⟩
              · exact Or.inl hcl2
              · exact Or.inr ⟨by rw [hst2, hc1eq], by rw [hiss2, hc1eq], by rw [huna2, hc1eq],
                  by rw [hmax2, hc1eq], by rw [hwin2, hc1eq], by rw [hbuf2, hc1eq], by rw [hfin2, hc1eq],
                  by rw [hrecv2, hc1eq], by rw [hrb2, hc1eq], by rw [hear2, hc1eq],
                  by rw [hag2, hc1eq], by rw [hrst2, hc1eq], by rw [howes2, hc1eq],
                  fun h => hack2.owed_mono (hc1_da.owed_mono h), by rw [hdef2, hc1eq],
                  fun h => hrep2 (by rw [hc1eq]; exact h), by rw [hm2, hc1eq], by rw [htw2, hc1_tw]⟩
          · exact ⟨c1, rfl, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
              by rw [hc1eq]; exact hrtt_cfg, by rw [hc1eq]; exact hrtt_b,
              by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]; exact hnow'v,
              Or.inr ⟨by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
                by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], fun h => hc1_da.owed_mono h,
                by rw [hc1eq], fun h => by rw [hc1eq]; exact h, by rw [hc1eq], hc1_tw⟩⟩
        rintro c2 ⟨htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, hdisj⟩
        refine bind_cont (P := fun p : Bool × U64 => c2.incarnation.ack_owed = true → p.1 = true) ?_ ?_
        · split
          · exact ⟨_, rfl, fun _ => rfl⟩
          · exact ⟨_, rfl, fun h => h⟩
        rintro ⟨b5, i1⟩ hb5
        dsimp only at hb5 ⊢
        refine bind_exists_cont (conn_unsent_ok bR bM eR eM _) ?_
        intro uns2
        refine bind_cont (P := fun p : conn.State × Bool => p.1 = c2.incarnation.state) ?_ ?_
        · cases c2.incarnation.state <;> exact ⟨_, rfl, rfl⟩
        rintro ⟨s, b6⟩ hs
        dsimp only at hs
        subst hs
        refine bind_cont (P := fun _ => True) (by split <;> exact ⟨_, rfl, trivial⟩) ?_
        intro i3 _
        obtain ⟨t', ht'⟩ : ∃ t', conn.Timers.settle { c2.incarnation.timers with persist := i3, ack := i1 } = ok t' :=
          ⟨_, TcpEffect.settle_eq _⟩
        obtain ⟨ht'eq, -⟩ := TcpEffect.settle_wake _ _ ht'
        refine bind_ok_cont ht' ?_
        refine ⟨_, rfl, htx2, hrx2, htxst, hrxst, hest, hsst, hrtt_c2, hrtt_b2, hgen2, hends2, hnow2, ?_⟩
        rcases hdisj with hcl2 | ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hrb2, hear2,
          hag2, hrst2, howes2, hack2, hdef2, hrep2, hm2, htw2⟩
        · exact Or.inl hcl2
        · exact Or.inr ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2, hrb2, hear2, hag2, hrst2,
            fun _ => howes2, fun h => hb5 (hack2 h), hdef2, hrep2, hm2, by rw [ht'eq]; exact htw2⟩
      · simp only [↓reduceIte]
        have hst1 := (hcl_t rfl).state_closed
        have htx1 := (hcl_t rfl).send_wf
        have hrx1 := (hcl_t rfl).recv_wf
        have htxst1 := (hcl_t rfl).send_storage
        have hrxst1 := (hcl_t rfl).recv_storage
        have he1 := (hcl_t rfl).early_rows
        have hs1 := (hcl_t rfl).sacked_rows
        have hrtt_c1 := (hcl_t rfl).rtt_config
        have hrtt_b1 := (hcl_t rfl).rtt
        have hgen1 := (hcl_t rfl).generation
        have hends1 := (hcl_t rfl).ends
        have hnow1 := (hcl_t rfl).now
        exact ⟨c1, rfl, htx1, hrx1, htxst1, hrxst1, he1, hs1,
          by rw [hrtt_c1]; exact hrtt_cfg, by rw [hrtt_b1]; exact hrtt_b,
          hgen1, hends1, by rw [hnow1]; exact hnow'v, Or.inl hst1⟩
    · simp only [↓reduceIte]; exact hclose_tw
  · cases tw_due
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ c with now := now' }, rfl, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl,
        hrtt_cfg, hrtt_b, rfl, rfl, hnow'v,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => h,
          rfl, fun h => h, rfl, rfl⟩⟩
    · simp only [↓reduceIte]; exact hclose_tw

#print axioms output_retransmit_timeout_guarded_spec
#print axioms output_tick_spec
end TcpLayerTopDataTick
