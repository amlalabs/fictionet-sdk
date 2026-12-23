import TcpLayer.Lemmas.Timers.Waits
import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Plan.StampSpent
import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Output.PersistMs
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.User.SeatIss

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitRow

/-! # Phase 4 row-level emission helpers (`TcpLayerTopTimersEmitRow`)

Exact specifications and invariant/RFC bridges for row-level transmission setup
and hold/persist management:
* `isn_hash_total`: totality of `fictionet_core.endpoints.isn_hash` (SipHash-2-4)
  for ALL IPv4 and IPv6 addresses (from `EndpointsProofs.isn_hash_total`).
* `isn_eq_tcpIsnOffset` & `ts_offset_eq_tcpTsOffset`: exact match with
  `RfcFormTcpReading.tcpIsnOffset` and `tcpTsOffset` (RFC 6528 §3 / RFC 7323 §7.1).
* `seat_syn_iss_spec`: totality, field equations, `IsnKeyedOk` match (fresh),
  and `ReopenIsnOk` match (TIME-WAIT reopen).
* `arm_persist_spec` & `hold_spec`: totality, `NotBeforeInv.persist_floor`, and
  `timers_wake_eq` preservation.
-/

export TcpLayerTopInv (FirstSynPending FreshIssSelected)

/-! ## 1. Totality of `fictionet_core.endpoints.isn_hash` and `ts_offset_hash` for all IPv4 and IPv6 addresses -/

/-- `fictionet_core.endpoints.isn_hash` (SipHash-2-4) is total for every IPv4 or IPv6
4-tuple (matching the same-version endpoints produced by `addresses_of`). -/
theorem isn_hash_total (key : Array U8 32#usize)
    (l r : fictionet_core.addresses.Address) (lp rp : U16) :
    ∃ v : U32, fictionet_core.endpoints.isn_hash key l lp r rp = ok v :=
  EndpointsProofs.isn_hash_total key l lp r rp

/-- `fictionet_core.endpoints.ts_offset_hash` (SipHash-2-4) is total for every IPv4 or IPv6
4-tuple. -/
theorem ts_offset_hash_total (key : Array U8 32#usize)
    (l r : fictionet_core.addresses.Address) (lp rp : U16) :
    ∃ v : U32, fictionet_core.endpoints.ts_offset_hash key l lp r rp = ok v :=
  EndpointsProofs.ts_offset_hash_total key l lp r rp

open Classical in
theorem syn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    user.Conn.syn_unsent bR bM eR eM row =
      ok (decide (row.incarnation.isn = conn.Isn.Due ∧
        (row.incarnation.state = conn.State.SynSent ∨ row.incarnation.state = conn.State.SynReceived) ∧
        row.incarnation.send.max = row.incarnation.send.iss)) := by
  rw [TcpEffect.syn_unsent_eq, TcpEffect.synUnsent_eq_decide]

theorem seat_iss_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (iss : U32) :
    ∃ start : U64,
      start.val = seq.CYCLE.val + iss.val ∧
      seq.CYCLE.val ≤ start.val ∧ start.val < seq.LIMIT.val - 1 ∧
      ∃ row',
        user.Conn.seat_iss bR bM eR eM row iss = ok row' ∧
        row' = { row with
          incarnation.send := { row.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
          incarnation.congestion := { row.incarnation.congestion with recover := start },
          incarnation.isn := conn.Isn.Seated,
          incarnation.send_cold :=
            if row.incarnation.send_cold.urgent_active then
              { row.incarnation.send_cold with
                urgent := core.num.U64.saturating_add
                  (core.num.U64.saturating_add start 1#u64)
                  (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                    (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
            else row.incarnation.send_cold } := by
  have hfrom : (core.convert.num.FromU64U32.from iss).val = iss.val := rfl
  have hcy_v : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim_v : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hb : iss.val < 2 ^ 32 := iss.hBounds
  have hlt : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ UScalar.max UScalarTy.U64 := by
    rw [hfrom, hcy_v]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hlt)
  have hsv : start.val = seq.CYCLE.val + iss.val := by rw [hstartv, hfrom]
  have hlim : start.val < seq.LIMIT.val - 1 := by omega
  refine ⟨start, hsv, by omega, hlim, ?_⟩
  cases hua : row.incarnation.send_cold.urgent_active with
  | true =>
    have offset : seq.sub0 row.incarnation.send_cold.urgent
        (core.num.U64.saturating_add row.incarnation.send.iss 1#u64) =
        ok (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
          (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) := by
      exact TcpEffect.sub0_eq _ _
    exact ⟨_, (TcpEffect.seat_iss_effect bR bM eR eM row iss _).mpr (.urgent hstart hua offset), by
      simp only [TcpEffect.seatedUrgent, ↓reduceIte]⟩
  | false =>
    exact ⟨_, (TcpEffect.seat_iss_effect bR bM eR eM row iss _).mpr (.quiet hstart hua), by
      simp only [TcpEffect.seated, Bool.false_eq_true, ↓reduceIte]⟩

/-! ## 3. `output.Conn.arm_persist` and `output.Conn.hold` -/

/-- A zero window waits for the RTO. A positive window also has a bounded
sender silly window avoidance override. -/
def persistDelay {B E : Type} (row : conn.Conn B E) : Nat :=
  min row.incarnation.rtt.rto.val
    (if row.incarnation.send.window = 0#u64 then seq.FAR.val else output.SWS_OVERRIDE_MS.val)

theorem persist_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ delay, output.Conn.persist_ms bR bM eR eM row = ok delay ∧ delay.val = persistDelay row := by
  obtain ⟨rto, read, value⟩ := TcpEffect.rto_ms_exists bR bM eR eM row
  have ceiling : output.SWS_OVERRIDE_MS.val ≤ seq.FAR.val := u64_val_le_far _
  refine ⟨TcpEffect.persistMsOf row rto,
    (TcpEffect.persist_ms_effect bR bM eR eM row _).mpr (.mk read), ?_⟩
  unfold TcpEffect.persistMsOf persistDelay
  by_cases zero : row.incarnation.send.window = 0#u64
  · simp [zero, value]
  · have hnz : (row.incarnation.send.window != 0#u64) = true := bne_iff_ne.mpr zero
    by_cases override : rto > output.SWS_OVERRIDE_MS
    · have higher : output.SWS_OVERRIDE_MS.val < rto.val := override
      simp [zero, hnz, override]
      omega
    · have lower : rto.val ≤ output.SWS_OVERRIDE_MS.val := Nat.le_of_not_gt override
      simp [zero, hnz, override]
      omega

#print axioms persist_ms_spec

/-- Open-window persist waits for the retransmission timer during an ECN hold. -/
def EcnHoldBlocksPersist {B E : Type} (row : conn.Conn B E) : Prop :=
  row.ecn.timer_hold = true ∧ row.send.window ≠ 0#u64

theorem arm_persist_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ p' : U64,
      output.Conn.arm_persist bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p' } } ∧
      (row.incarnation.send.max ≠ row.incarnation.send.una ∨
        ¬ TcpLayerTopTimersWaits.Waits row ∨
        EcnHoldBlocksPersist row →
        p' = seq.FAR) ∧
      (row.incarnation.send.max = row.incarnation.send.una ∧
        TcpLayerTopTimersWaits.Waits row ∧
        ¬ EcnHoldBlocksPersist row →
        (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR ∧
          row.incarnation.timers.persist.val ≤ now.val → p' = row.incarnation.timers.retransmit) ∧
        (¬ (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR) →
          row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val →
          p'.val = min (now.val + persistDelay row) seq.FAR.val) ∧
        (row.incarnation.timers.persist ≠ seq.FAR ∧ now.val < row.incarnation.timers.persist.val → p' = row.incarnation.timers.persist)) := by
  have hblocks : TcpEffect.armPersistClearGuard row = true ↔
      row.send.max ≠ row.send.una ∨ EcnHoldBlocksPersist row := by
    simp [TcpEffect.armPersistClearGuard, EcnHoldBlocksPersist]
  by_cases blocked : TcpEffect.armPersistClearGuard row = true
  · have enabled := hblocks.mp blocked
    exact ⟨seq.FAR, (TcpEffect.arm_persist_effect bR bM eR eM row now _).mpr (.cleared_guard blocked),
      fun _ => rfl, fun h => enabled.elim (fun ne => absurd h.1 ne) (fun held => absurd held h.2.2)⟩
  · have inactive : ¬(row.send.max ≠ row.send.una ∨ EcnHoldBlocksPersist row) :=
      fun h => blocked (hblocks.mpr h)
    have heq : row.send.max = row.send.una := by
      by_contra ne
      exact inactive (Or.inl ne)
    have notHeld : ¬ EcnHoldBlocksPersist row := fun held => inactive (Or.inr held)
    have hb : TcpEffect.armPersistClearGuard row = false := Bool.eq_false_iff.mpr blocked
    obtain ⟨u, hu, huv⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM row
    by_cases hu0 : ¬ TcpLayerTopTimersWaits.Waits row
    · exact ⟨seq.FAR, (TcpEffect.arm_persist_effect bR bM eR eM row now _).mpr
          (.cleared_empty hb hu ((TcpLayerTopTimersWaits.waitsWith_false_iff huv).mpr hu0)),
        fun _ => rfl, fun h => absurd h.2.1 hu0⟩
    · have hu_ne : TcpEffect.waitsWith row u = true :=
        (TcpLayerTopTimersWaits.waitsWith_iff huv).mpr (Classical.not_not.mp hu0)
      set due : Bool := decide (row.incarnation.timers.persist.val ≤ now.val ∧
        row.incarnation.timers.persist.val < seq.FAR.val)
      have hdue_ok : seq.reached row.incarnation.timers.persist now = ok due :=
        TcpLayerTier1.seq_reached_eq row.incarnation.timers.persist now
      by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR ∧
          row.incarnation.timers.persist.val ≤ now.val
      · have hlt_f : row.incarnation.timers.persist.val < seq.FAR.val := by
          have hb_far := u64_val_le_far row.incarnation.timers.persist
          have hne_v : row.incarnation.timers.persist.val ≠ seq.FAR.val :=
            fun hv => hd.2.1 (UScalar.eq_of_val_eq hv)
          omega
        have hdue_t : due = true := by simp [due, hd.2.2, hlt_f]
        have hdue_ok' : seq.reached row.incarnation.timers.persist now = ok true := hdue_t ▸ hdue_ok
        exact ⟨row.incarnation.timers.retransmit,
          (TcpEffect.arm_persist_effect bR bM eR eM row now _).mpr
            (.ecn_hold hb hu hu_ne hdue_ok' hd.1),
          fun h => by
            rcases h with h1 | h2 | h3
            · exact absurd heq h1
            · exact absurd h2 hu0
            · exact absurd h3 notHeld,
          fun _ => ⟨fun _ => rfl, fun hn => absurd ⟨hd.1, hd.2.1⟩ hn,
            fun ⟨_, hlt⟩ => absurd hd.2.2 (by omega)⟩⟩
      have hndue : (row.incarnation.ecn.timer_hold && due) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [due, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hd ⟨h.1, fun hf => by rw [hf] at h; exact Nat.lt_irrefl _ h.2.2, h.2.1⟩
      by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
      · have hcond_b : (decide (row.incarnation.timers.persist = seq.FAR) || due) = true := by
          rcases hpf with hfar | hle
          · simp [due, hfar]
          · by_cases hf : row.incarnation.timers.persist = seq.FAR
            · simp [due, hf]
            · have hlt_f : row.incarnation.timers.persist.val < seq.FAR.val := by
                have hb_far := u64_val_le_far row.incarnation.timers.persist
                have hne_v : row.incarnation.timers.persist.val ≠ seq.FAR.val :=
                  fun hv => hf (UScalar.eq_of_val_eq hv)
                omega
              simp [due, hle, hlt_f]
        obtain ⟨r, hr, hrv⟩ := persist_ms_spec bR bM eR eM row
        exact ⟨core.num.U64.saturating_add now r,
          (TcpEffect.arm_persist_effect bR bM eR eM row now _).mpr
            (.armed hb hu hu_ne hdue_ok hndue hcond_b hr),
          fun h => by
            rcases h with h1 | h2 | h3
            · exact absurd heq h1
            · exact absurd h2 hu0
            · exact absurd h3 notHeld,
          fun _ => ⟨fun hd' => absurd hd' hd, fun _ _ => by rw [u64_sat_add_val, hrv], fun ⟨hnf, hlt⟩ => by
            rcases hpf with hfar | hle
            · exact absurd hfar hnf
            · omega⟩⟩
      · push Not at hpf
        have hcond_f : (decide (row.incarnation.timers.persist = seq.FAR) || due) = false := by
          rw [Bool.eq_false_iff]
          intro h
          simp only [due, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with h1 | ⟨h2, _⟩
          · exact hpf.1 h1
          · omega
        exact ⟨row.incarnation.timers.persist,
          (TcpEffect.arm_persist_effect bR bM eR eM row now _).mpr
            (.kept hb hu hu_ne hdue_ok hndue hcond_f),
          fun h => by
            rcases h with h1 | h2 | h3
            · exact absurd heq h1
            · exact absurd h2 hu0
            · exact absurd h3 notHeld,
          fun _ => ⟨fun hd' => absurd hd' hd, fun _ h => by rcases h with h1 | h2; exact absurd h1 hpf.1; omega,
            fun _ => rfl⟩⟩

theorem hold_spec_with_timestamp_wake {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.incarnation.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.persist.val)
    (hrt_floor : row.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.retransmit.val)
    (hrto_lo : 1 ≤ row.incarnation.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p', wake := w' } } ∧
      w'.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min p'.val row.incarnation.timers.idle.val))) ∧
      (p' ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p'.val) ∧
      (row.incarnation.send.max = row.incarnation.send.una ∧
        TcpLayerTopTimersWaits.Waits row ∧
        ¬ EcnHoldBlocksPersist row →
        p' ≠ seq.FAR ∨
          (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val) ∧
      (p' ≠ seq.FAR → row.incarnation.send.max ≠ row.incarnation.send.una →
        row.incarnation.agreed.stamps = .On ∧ p' = core.num.U64.saturating_add now 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room bR bM eR eM row = ok room ∧
          (room = 0#u64 ∨ room < row.incarnation.agreed.send_mss)) ∧
      (TcpLayerTopTimersPlan.StampSpent row → p'.val ≤ now.val + 1) := by
  obtain ⟨p1, hp1, hp1_off, hp1_on⟩ := arm_persist_spec bR bM eR eM row now
  have delayPositive : 1 ≤ persistDelay row := by
    unfold persistDelay
    apply Nat.le_min.mpr
    refine ⟨hrto_lo, ?_⟩
    split
    · rw [seq.FAR_val]; decide
    · have hsws := output.SWS_OVERRIDE_MS_val; omega
  have delayBound : persistDelay row ≤ max 1000 row.incarnation.rtt.rto.val := by
    unfold persistDelay
    exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
  set row1 : conn.Conn B E := { row with incarnation.timers := { row.incarnation.timers with persist := p1 } }
  set stOn : Bool := match row.incarnation.agreed.stamps with | .On => true | .Off => false
  obtain ⟨room, hroom⟩ := TcpLayerTopTimersPlan.ts_byte_room_total bR bM eR eM row1
  set next_ms : U64 := core.num.U64.saturating_add now 1#u64
  have hnm_v : next_ms.val = min (now.val + 1) seq.FAR.val := by
    simpa [next_ms] using u64_sat_add_val now 1#u64
  have hp1_floor : p1 ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p1.val := by
    intro hne
    by_cases hcond : row.incarnation.send.max = row.incarnation.send.una ∧
        TcpLayerTopTimersWaits.Waits row ∧
        ¬ EcnHoldBlocksPersist row
    · by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
      · by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR
        · have hrt := (hp1_on hcond).1 ⟨hd.1, hd.2, hpf.resolve_left hd.2⟩
          rw [hrt] at hne ⊢; exact hrt_floor hd.1 hne
        have hv := (hp1_on hcond).2.1 hd hpf
        refine ⟨now.val, le_refl _, ?_⟩
        have hfar_pos : 1 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
        omega
      · push Not at hpf
        rw [(hp1_on hcond).2.2 ⟨hpf.1, hpf.2⟩]; exact hprev_pers hpf.1
    · have hdisj : row.incarnation.send.max ≠ row.incarnation.send.una ∨
          ¬ TcpLayerTopTimersWaits.Waits row ∨
          EcnHoldBlocksPersist row := by
        by_cases h1 : row.incarnation.send.max = row.incarnation.send.una
        · by_cases hold : EcnHoldBlocksPersist row
          · exact Or.inr (Or.inr hold)
          · exact Or.inr (Or.inl fun h2 => hcond ⟨h1, h2, hold⟩)
        · exact Or.inl h1
      exact absurd (hp1_off hdisj) hne
  set p2 : U64 := if (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    then (if next_ms < p1 then next_ms else p1) else p1
  obtain ⟨w', hw', hw'v⟩ := TcpEffect.settle_exists { row.incarnation.timers with persist := p2 }
  have htimers_eq : TcpEffect.holdTimers row1 room now = { row.incarnation.timers with persist := p2 } := by
    unfold TcpEffect.holdTimers
    dsimp only [p2, row1, stOn, next_ms]
    have hst_cases : row.incarnation.agreed.stamps = .Off ∨ row.incarnation.agreed.stamps = .On := by
      cases row.incarnation.agreed.stamps <;> simp
    rcases hst_cases with hst | hst
    · simp only [hst, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [hst, Bool.true_and]
      by_cases hc : (decide (room = 0#u64) || decide (room < row.incarnation.agreed.send_mss)) = true
      · simp only [hc, ↓reduceIte]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have hw'' : conn.Timers.settle (TcpEffect.holdTimers row1 room now) =
      ok { row.incarnation.timers with persist := p2, wake := w' } := by
    rw [htimers_eq]
    exact hw'
  have hrun_hold : TcpEffect.HoldRun bR bM eR eM row now
      { row1 with incarnation := { row1.incarnation with timers := { row.incarnation.timers with persist := p2, wake := w' } } } :=
    .mk hp1 hroom hw''
  refine ⟨p2, w', (TcpEffect.hold_effect bR bM eR eM row now _).mpr hrun_hold, hw'v, ?_, ?_, ?_, ?_⟩
  · intro hne
    by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    · by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
        rw [hp2_v]; exact ⟨now.val, le_refl _, by rw [hnm_v]⟩
      · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
        rw [hp2_v] at hne ⊢; exact hp1_floor hne
    · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
      rw [hp2_v] at hne ⊢; exact hp1_floor hne
  · intro hcond
    by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    · by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
        have hltv : next_ms.val < p1.val := by simpa [UScalar.lt_equiv] using hlt
        left; rw [hp2_v]; intro hf; rw [hf] at hltv
        have := u64_val_le_far p1; omega
      · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
        rw [hp2_v]
        by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
        · by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR
          · have hrt := (hp1_on hcond).1 ⟨hd.1, hd.2, hpf.resolve_left hd.2⟩
            by_cases rf : row.incarnation.timers.retransmit = seq.FAR
            · exact Or.inr (Or.inl ⟨hd.1, rf⟩)
            · exact Or.inl (by rw [hrt]; exact rf)
          have hv := (hp1_on hcond).2.1 hd hpf
          by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val
          · exact Or.inr (Or.inr hsat)
          · left; intro hf; rw [hf] at hv; omega
        · push Not at hpf
          left; rw [(hp1_on hcond).2.2 ⟨hpf.1, hpf.2⟩]; exact hpf.1
    · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
      rw [hp2_v]
      by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
      · by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR
        · have hrt := (hp1_on hcond).1 ⟨hd.1, hd.2, hpf.resolve_left hd.2⟩
          by_cases rf : row.incarnation.timers.retransmit = seq.FAR
          · exact Or.inr (Or.inl ⟨hd.1, rf⟩)
          · exact Or.inl (by rw [hrt]; exact rf)
        have hv := (hp1_on hcond).2.1 hd hpf
        by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val
        · exact Or.inr (Or.inr hsat)
        · left; intro hf; rw [hf] at hv; omega
      · push Not at hpf
        left; rw [(hp1_on hcond).2.2 ⟨hpf.1, hpf.2⟩]; exact hpf.1
  · intro finite ahead
    have noPersist : p1 = seq.FAR := hp1_off (Or.inl ahead)
    by_cases capped : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    · by_cases earlier : next_ms < p1
      · have retry : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_left earlier]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at capped
        have stamps : row.incarnation.agreed.stamps = .On := by
          cases h : row.incarnation.agreed.stamps <;> simp [stOn, h] at capped ⊢
        refine ⟨stamps, retry, room, ?_, capped.2⟩
        exact hroom
      · have same : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_right earlier]
        exact (finite (same.trans noPersist)).elim
    · have same : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right capped]
      exact (finite (same.trans noPersist)).elim
  · intro spent
    have stamps := spent.full.1
    have spent1 : TcpLayerTopTimersPlan.StampSpent row1 := spent.of_same rfl rfl rfl rfl
    have none_ : room = 0#u64 :=
      ok_inj (hroom.symm.trans ((TcpEffect.ts_byte_room_effect bR bM eR eM row1 _).mpr spent1))
    have capped : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true := by
      simp [stOn, stamps, none_]
    have soon : next_ms.val ≤ now.val + 1 := by rw [hnm_v]; exact Nat.min_le_left _ _
    by_cases earlier : next_ms < p1
    · have retry : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_left earlier]
      rw [retry]; exact soon
    · have same : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_right earlier]
      rw [same]; exact (Nat.le_of_not_lt earlier).trans soon

/-- Holding output retains the flight timer and the initial sequence selection. -/
theorem hold_keeps_selection {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (run : output.Conn.hold bR bM eR eM row now = ok after) :
    after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      after.incarnation.isn = row.incarnation.isn ∧
      after.incarnation.ends = row.incarnation.ends ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.state = row.incarnation.state ∧
      after.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at ∧
      after.reopen = row.reopen := by
  have go : ∀ out, TcpEffect.HoldRun bR bM eR eM row now out → out = after →
      after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
        after.incarnation.isn = row.incarnation.isn ∧
        after.incarnation.ends = row.incarnation.ends ∧
        after.incarnation.send = row.incarnation.send ∧
        after.incarnation.state = row.incarnation.state ∧
        after.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at ∧
        after.reopen = row.reopen := by
    intro out hrun heq
    subst heq
    match hrun with
    | .mk (self1 := self1) (room := room) (settled := settled) harm _ hsettle =>
      obtain ⟨persist, armed, _, _⟩ := arm_persist_spec bR bM eR eM row now
      have hself1 : self1 =
          { row with incarnation.timers := { row.incarnation.timers with persist := persist } } :=
        ok_inj (harm.symm.trans armed)
      subst hself1
      obtain ⟨wake, hsettled, _⟩ := TcpEffect.settle_exists (TcpEffect.holdTimers
        { row with incarnation.timers := { row.incarnation.timers with persist := persist } } room now)
      have hsettle_eq : settled = { TcpEffect.holdTimers
          { row with incarnation.timers := { row.incarnation.timers with persist := persist } } room now
          with wake := wake } :=
        ok_inj (hsettle.symm.trans hsettled)
      subst hsettle_eq
      have retained : (TcpEffect.holdTimers
          { row with incarnation.timers := { row.incarnation.timers with persist := persist } } room now).retransmit =
          row.incarnation.timers.retransmit := by
        unfold TcpEffect.holdTimers
        dsimp only
        split <;> (try split) <;> rfl
      exact ⟨retained, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact go after ((TcpEffect.hold_effect bR bM eR eM row now after).mp run) rfl

variable {M Bf Rn Rw Ow : Type}

/-- The native planner runs that produced a prepared row. -/
def PreparedPlanRuns (mem : memory.Memory M Bf Rn Rw Ow)
    (before after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built built' : output.Built) (clock : U64) (flags : U8) : Prop :=
  let plan := plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
  plan before key built clock = ok (flags, after, built') ∨
    ∃ middle middleBuilt,
      plan before key built clock = ok (PLAN_AGAIN, middle, middleBuilt) ∧
      plan middle key middleBuilt clock = ok (flags, after, built')

theorem PreparedPlanRuns.last_run {mem : memory.Memory M Bf Rn Rw Ow}
    {before after : conn.Conn Bf Rn} {key : Array U8 32#usize}
    {built built' : output.Built} {clock : U64} {flags : U8}
    (runs : PreparedPlanRuns mem before after key built built' clock flags) :
    ∃ finalRow finalBuilt,
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        finalRow key finalBuilt clock = ok (flags, after, built') := by
  rcases runs with single | ⟨middle, middleBuilt, _, last⟩
  · exact ⟨before, built, single⟩
  · exact ⟨middle, middleBuilt, last⟩

#print axioms hold_keeps_selection
#print axioms isn_hash_total
#print axioms syn_unsent_spec
#print axioms seat_iss_spec
#print axioms arm_persist_spec
end TcpLayerTopTimersEmitRow
