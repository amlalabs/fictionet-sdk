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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Output.BackoffWaitingFirst

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-- The Limited Transmit state reset at the start of a retransmission timeout. -/
abbrev clearLimitedTransmit {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  let limited := (row.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  { row with
    incarnation.cold_mask := if limited then row.incarnation.cold_mask &&& ~~~ conn.COLD_LIMITED else row.incarnation.cold_mask
    incarnation.send_cold := { row.send_cold with
      limited_sent := if limited then 0#u64 else row.send_cold.limited_sent
      limited_credit := if limited then 0#u8 else row.send_cold.limited_credit } }

theorem clearLimitedTransmit_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.clear_limited_transmit bR bM eR eM row = ok (clearLimitedTransmit row) := by
  rewrite [conn.Conn.clear_limited_transmit_eq]; unfold clearLimitedTransmit
  simp only [lift, bind_ok]
  split <;> rename_i h <;> simp [h]

theorem clearLimitedTransmit_deferred {B E : Type} (row : conn.Conn B E) :
    ((clearLimitedTransmit row).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rw [UScalar.val_and, Nat.and_assoc]
    congr 1
    rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
    decide
  · rfl

/-- Clearing Limited Transmit keeps the `COLD_IW` bit. -/
theorem clearLimitedTransmit_iw {B E : Type} (row : conn.Conn B E) :
    ((clearLimitedTransmit row).incarnation.cold_mask.val &&& conn.COLD_IW.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rw [UScalar.val_and, Nat.and_assoc]
    congr 1
    rewrite [conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
    decide
  · rfl

/-- A credit owed only with `COLD_LIMITED` set is cleared. -/
theorem clearLimitedTransmit_credit_zero {B E : Type} (row : conn.Conn B E)
    (h : row.send_cold.limited_credit ≠ 0#u8 → (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) :
    (clearLimitedTransmit row).send_cold.limited_credit = 0#u8 := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rfl
  · rename_i nb
    by_contra c
    apply h c
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at nb
    have := congrArg UScalar.val nb
    rw [UScalar.val_and] at this
    exact this

theorem bind_eq_of_ok {α β : Type _} {m : Result α} {f : α → Result β} {v : α}
    (hm : m = ok v) : (do let x ← m; f x) = f v := by
  rw [hm, bind_ok]

theorem bind_exists_of_ok {α β : Type _} {m : Result α} {f : α → Result β}
    {P : β → Prop} (v : α) (hm : m = ok v) (h : ∃ r, f v = ok r ∧ P r) :
    ∃ r, (do let x ← m; f x) = ok r ∧ P r := by
  rw [hm, bind_ok]; exact h

theorem bind_exists_of_ok_gen {α β : Type _} {m : Result α} {f : α → Result β}
    {P : β → Prop} (v : α) (hm : m = ok v) (h : ∀ x, x = v → ∃ r, f x = ok r ∧ P r) :
    ∃ r, (do let x ← m; f x) = ok r ∧ P r := by
  rw [hm, bind_ok]; exact h v rfl

theorem retransmit_rto_tail {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self1 : conn.Conn B E) (una iss win now : U64)
    (huna : self1.send.una = una) (hiss : self1.send.iss = iss)
    (hcfg : self1.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                                 minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config self1.rtt_config).Valid)
    (hbounded : (RttProofs.tcp self1.rtt).Bounded)
    (hrto_lo : 1000 ≤ self1.rtt.rto.val) (hrto_hi : self1.rtt.rto.val ≤ 60000) :
    let syn : Bool := decide (una = iss)
    let next' : U64 := if syn then iss else una
    let resend' : conn.Resend :=
      if (win = 0#u64) ∧ !syn ∧
         0 < self1.send_buffer.len.val - (next'.val - una.val)
      then conn.Resend.First else conn.Resend.No
    ∃ (rtt' : fictionet_core.rtt.Tcp) (retrans' : U64),
      (do
        let t ← fictionet_core.rtt.Tcp.expire self1.rtt_config self1.rtt (una = iss)
        let i4 ← if una = iss then ok self1.send.iss else ok self1.send.una
        let i5 ← conn.Conn.unsent bR bM eR eM
          { self1 with incarnation.send := { self1.send with next := i4 }, incarnation.rtt := t }
        let r4 ←
          if ((¬ (una = iss)) && (win = 0#u64)) && (i5 > 0#u64)
          then ok conn.Resend.First
          else ok conn.Resend.No
        let i6 ← conn.Conn.rto_ms bR bM eR eM
          { self1 with incarnation.resend := r4, incarnation.timers := { self1.timers with persist := seq.FAR }, incarnation.send := { self1.send with next := i4 }, incarnation.rtt := t }
        let i7 ← lift (core.num.U64.saturating_add now i6)
        ok
          { self1 with
            incarnation.resend := r4,
            incarnation.timers := { self1.timers with retransmit := i7, persist := seq.FAR },
            incarnation.send := { self1.send with next := i4 },
            incarnation.rtt := t }) =
      ok
        { self1 with
          incarnation.resend := resend',
          incarnation.timers := { self1.timers with retransmit := retrans', persist := seq.FAR },
          incarnation.send := { self1.send with next := next' },
          incarnation.rtt := rtt' } ∧
      (RttProofs.tcp rtt').Bounded ∧
      rtt'.rto.val = min 60000 (2 * self1.rtt.rto.val) ∧
      1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
      rtt'.short_syn_timeout = (self1.rtt.short_syn_timeout || syn) ∧
      retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
      (RttProofs.tcp rtt').estimate = (RttProofs.tcp self1.rtt).estimate := by
  dsimp only
  set syn : Bool := decide (una = iss)
  set next' : U64 := if syn then iss else una
  set resend' : conn.Resend :=
    if (win = 0#u64) ∧ !syn ∧
       0 < self1.send_buffer.len.val - (next'.val - una.val)
    then conn.Resend.First else conn.Resend.No
  obtain ⟨rtt', hrtt_ex, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss⟩ :=
    rtt_expire_spec self1.rtt_config self1.rtt syn hcfg hvalid hbounded hrto_lo hrto_hi
  have estimate : (RttProofs.tcp rtt').estimate = (RttProofs.tcp self1.rtt).estimate := by
    obtain ⟨actual, selected, exactState⟩ := ok_of_spec
      (RttProofs.tcp_expire_spec self1.rtt_config self1.rtt syn hvalid hbounded)
    rw [hrtt_ex] at selected
    have same := ok_inj selected
    subst actual
    rw [exactState]
    rfl
  have hi3 : (if una = iss then ok self1.send.iss else ok self1.send.una) = ok next' := by
    rw [hiss, huna]
    by_cases h1 : una = iss
    · simp only [next', syn, h1, decide_true, ↓reduceIte]
    · simp only [next', syn, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  set rowUns : conn.Conn B E :=
    { self1 with incarnation.send := { self1.send with next := next' }, incarnation.rtt := rtt' }
  obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM rowUns
  have huv' : u.val = self1.send_buffer.len.val - (next'.val - una.val) := by
    dsimp only [rowUns] at huv; rw [huna] at huv; exact huv
  have hr4 :
      (if ((decide (¬ (una = iss)) && decide (win = 0#u64)) && decide (u > 0#u64)) = true
       then ok conn.Resend.First
       else ok conn.Resend.No) = ok resend' := by
    by_cases hcond : (win = 0#u64) ∧ !syn ∧
        0 < self1.send_buffer.len.val - (next'.val - una.val)
    · have hcb : ((decide (¬ (una = iss)) && decide (win = 0#u64)) && decide (u > 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
        have hns : una ≠ iss := by
          intro h; have := hcond.2.1; simp only [syn, h, decide_true, Bool.not_true, Bool.false_eq_true] at this
        exact ⟨⟨hns, hcond.1⟩, hcond.2.2⟩
      rw [ite_eq_left hcb]; dsimp only [resend']; rw [ite_eq_left hcond]
    · have hcb : ¬ (((decide (¬ (una = iss)) && decide (win = 0#u64)) && decide (u > 0#u64)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
        rintro ⟨⟨h3, h1⟩, h2'⟩
        exact hcond ⟨h1, by simp only [syn, h3, decide_false, Bool.not_false], h2'⟩
      rw [ite_eq_right hcb]; dsimp only [resend']; rw [ite_eq_right hcond]
  set rowRto : conn.Conn B E :=
    { self1 with
      incarnation.resend := resend',
      incarnation.timers := { self1.timers with persist := seq.FAR },
      incarnation.send := { self1.send with next := next' },
      incarnation.rtt := rtt' }
  obtain ⟨rto_u64, hrto_ms, hrto_ms_v⟩ := TcpEffect.rto_ms_exists bR bM eR eM rowRto
  set retrans' := core.num.U64.saturating_add now rto_u64
  have hretrans_v : retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val := by
    have hfar : rtt'.rto.val ≤ seq.FAR.val := by rw [seq.FAR_val]; omega
    have hms_eq : rto_u64.val = rtt'.rto.val := by
      have : rowRto.incarnation.rtt = rtt' := rfl
      rw [this] at hrto_ms_v; omega
    rw [show retrans' = core.num.U64.saturating_add now rto_u64 from rfl, u64_sat_add_val, hms_eq]
  refine ⟨rtt', retrans', ?_, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, hretrans_v, estimate⟩
  rw [hrtt_ex, bind_ok, hi3, bind_ok, hu, bind_ok, hr4, bind_ok, hrto_ms, bind_ok]
  simp only [lift, bind_ok]
  rfl

/-- The deferred first segment still has no flight to rebuild after its RTO. -/
def WaitingBackoff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (marked after : conn.Conn B E) (now : U64) : Prop :=
  ∃ (rtt : fictionet_core.rtt.Tcp) (deadline : U64),
    (RttProofs.tcp rtt).Bounded ∧
    rtt.rto.val = min 60000 (2 * marked.rtt.rto.val) ∧
    1000 ≤ rtt.rto.val ∧ rtt.rto.val ≤ 60000 ∧
    rtt.short_syn_timeout =
      (marked.rtt.short_syn_timeout || decide (marked.send.una = marked.send.iss)) ∧
    deadline.val = min (now.val + rtt.rto.val) seq.FAR.val ∧
    let backed := { marked with
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
      incarnation.timers.retransmit := deadline, incarnation.rtt := rtt,
      incarnation.congestion.recover := marked.incarnation.send.una,
      incarnation.keep_alive_owed := conn.KeepAlive.No }
    (marked.incarnation.idle = .Off ∧ after = backed) ∨
    (marked.incarnation.idle = .On ∧ ∃ (ko : conn.KeepAlive) (ackOwed : Bool)
      (ackAt ka ut idle wake : U64),
      (ko = conn.KeepAlive.Owed ↔
        (keepAliveDeadline backed ≤ now.val ∧ keepAliveDeadline backed < seq.FAR.val)) ∧
      TcpEffect.DelayedAck backed after ∧
      alive.Conn.arm_idle bR bM eR eM
        { backed with
          incarnation.keep_alive_owed := ko
          incarnation.ack_owed := ackOwed
          incarnation.timers.ack := ackAt } = ok after ∧
      after = { backed with
        incarnation.keep_alive_owed := ko
        incarnation.ack_owed := ackOwed
        incarnation.keep_alive_at := ka
        incarnation.user_timeout_at := ut
        incarnation.timers.ack := ackAt
        incarnation.timers.idle := idle
        incarnation.timers.wake := wake })

theorem retransmit_rto_waiting {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (marked : conn.Conn B E) (now : U64)
    (cfg : marked.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config marked.rtt_config).Valid)
    (bounded : (RttProofs.tcp marked.rtt).Bounded)
    (floor : 1000 ≤ marked.rtt.rto.val) (cap : marked.rtt.rto.val ≤ 60000) :
    ∃ after,
      output.Conn.backoff_waiting_first bR bM eR eM marked now
        (decide (marked.send.una = marked.send.iss)) = ok after ∧
      WaitingBackoff bR bM eR eM marked after now ∧ (RttProofs.tcp after.rtt).estimate =
        (RttProofs.tcp marked.rtt).estimate := by
  let syn : Bool := decide (marked.send.una = marked.send.iss)
  obtain ⟨rtt, expiry, rttBounded, rttValue, rttFloor, rttCap, rttShort⟩ :=
    rtt_expire_spec marked.rtt_config marked.rtt syn cfg valid bounded floor cap
  obtain ⟨rto, rtoRead, rtoValue⟩ := TcpEffect.rto_ms_exists bR bM eR eM
    { marked with
      incarnation.rtt := rtt
      incarnation.congestion.recover := marked.incarnation.send.una
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)) }
  change rto.val = min rtt.rto.val seq.FAR.val at rtoValue
  have far : 60000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
  rw [Nat.min_eq_left (le_trans rttCap far)] at rtoValue
  let deadline := core.num.U64.saturating_add now rto
  have deadlineValue : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val := by
    dsimp only [deadline]; rw [u64_sat_add_val, rtoValue]
  obtain ⟨actual, selected, exactState⟩ :=
    ok_of_spec (RttProofs.tcp_expire_spec marked.rtt_config marked.rtt syn valid bounded)
  rw [expiry] at selected
  have same := ok_inj selected
  subst actual
  let backed : conn.Conn B E :=
    { marked with
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
      incarnation.timers.retransmit := deadline, incarnation.rtt := rtt,
      incarnation.congestion.recover := marked.incarnation.send.una,
      incarnation.keep_alive_owed := conn.KeepAlive.No }
  have sameEstimate : (RttProofs.tcp rtt).estimate = (RttProofs.tcp marked.rtt).estimate := by
    rw [exactState]
    rfl
  have reducedEq : TcpEffect.backoffReducedUntil marked syn =
      TcpLayerTier1.waitingFirstReducedUntil marked.send syn := by
    cases syn <;> by_cases h : marked.send.max = marked.send.iss <;>
      simp [TcpEffect.backoffReducedUntil, TcpLayerTier1.waitingFirstReducedUntil, h]
  have preRtoEq : TcpEffect.backoffPreRto marked syn rtt =
      { marked with
        incarnation.rtt := rtt
        incarnation.congestion.recover := marked.incarnation.send.una
        incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)) } := by
    dsimp only [TcpEffect.backoffPreRto]
    rw [reducedEq]
  have armedEq : TcpEffect.backoffArmed marked now syn rtt rto = backed := by
    dsimp only [TcpEffect.backoffArmed, backed]
    rw [reducedEq]
  have rtoRead' : conn.Conn.rto_ms bR bM eR eM (TcpEffect.backoffPreRto marked syn rtt) = ok rto := by
    rw [preRtoEq]; exact rtoRead
  by_cases off : marked.incarnation.idle = .Off
  · have inactive : alive.Conn.idle_on bR bM eR eM backed = ok false := by
      exact TcpLayerIdleOn.idle_on_of_off _ _ _ _ off
    have inactive' : alive.Conn.idle_on bR bM eR eM (TcpEffect.backoffArmed marked now syn rtt rto) = ok false := by
      rw [armedEq]; exact inactive
    have hbwf : output.Conn.backoff_waiting_first bR bM eR eM marked now syn = ok backed := by
      rw [← armedEq]
      exact (TcpEffect.backoff_waiting_first_effect bR bM eR eM marked now syn _).mpr
        (.idle_off expiry rtoRead' inactive')
    refine ⟨backed, hbwf, ⟨rtt, deadline, rttBounded, rttValue, rttFloor, rttCap,
      rttShort, deadlineValue, Or.inl ⟨off, rfl⟩⟩, sameEstimate⟩
  · have enabled : marked.incarnation.idle = .On := by
      cases read : marked.incarnation.idle
      · exact (off read).elim
      · rfl
    obtain ⟨after, tail⟩ := TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok bR bM eR eM backed now
    obtain ⟨ko, ackOwed, ackAt, hko, hda, arm⟩ :=
      TcpLayerTopTimersBackoffIdle.backoff_idle_tail bR bM eR eM backed after now rfl tail
    obtain ⟨ka, ut, idle, wake, arm', _, _, _, _, _⟩ :=
      TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
        { backed with
          incarnation.keep_alive_owed := ko
          incarnation.ack_owed := ackOwed
          incarnation.timers.ack := ackAt }
    have shape := ok_inj (arm.symm.trans arm')
    have hdaAfter : TcpEffect.DelayedAck backed after :=
      hda.trans_same (by rw [shape]) (by rw [shape])
    have active : alive.Conn.idle_on bR bM eR eM backed = ok true := by
      exact TcpLayerIdleOn.idle_on_of_on _ _ _ _ enabled
    have active' : alive.Conn.idle_on bR bM eR eM (TcpEffect.backoffArmed marked now syn rtt rto) = ok true := by
      rw [armedEq]; exact active
    have hbwf : output.Conn.backoff_waiting_first bR bM eR eM marked now syn = ok after := by
      obtain ⟨s1, hs1, hrest⟩ := bind_ok_inv tail
      obtain ⟨b1, hb1, hrest⟩ := bind_ok_inv hrest
      rw [← armedEq] at hs1
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrest
        obtain rfl := ok_inj hrest
        exact (TcpEffect.backoff_waiting_first_effect bR bM eR eM marked now syn _).mpr
          (.idle_quiet expiry rtoRead' active' hs1 hb1)
      | true =>
        simp only [↓reduceIte] at hrest
        obtain ⟨s2, hs2, harm2⟩ := bind_ok_inv hrest
        exact (TcpEffect.backoff_waiting_first_effect bR bM eR eM marked now syn _).mpr
          (.idle_keep_alive expiry rtoRead' active' hs1 hb1 hs2 harm2)
    refine ⟨after, hbwf, ⟨rtt, deadline, rttBounded, rttValue, rttFloor, rttCap,
      rttShort, deadlineValue, Or.inr ⟨enabled, ko, ackOwed, ackAt, ka, ut, idle, wake,
        hko, hdaAfter, arm, shape⟩⟩,
      by rw [shape]; exact sameEstimate⟩

end TcpLayerTopTimersTickRto
