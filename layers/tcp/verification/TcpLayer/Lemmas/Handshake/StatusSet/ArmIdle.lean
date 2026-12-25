import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopHandshakeStatusSet: the exact arm_idle postcondition -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## Exact `arm_idle` postcondition (`IdleEligibleOrUserTimeoutActive` + `t_arm < idle`) -/

private theorem sat_add_val_u64 (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

theorem arm_idle_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hka_ow : c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No)
    (hiss_le : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (htimes : HasFourTuple c.state →
      c.keep_alive_from.val ≤ c.now.val ∧ c.outstanding_since.val ≤ c.now.val ∧ c.last_heard.val ≤ c.now.val)
    (hintvl_or : c.probes_unanswered = 0#u8 ∨ 1 ≤ c.settings.keep_alive_intvl_ms.val ∨
      (HasFourTuple c.state → 1 ≤ c.rtt.rto.val) := by left; rfl) :
    ∃ ka ut idle1 w : U64,
      let c' : conn.Conn B E :=
        { c with incarnation.timers := { c.timers with idle := idle1, wake := w },
                 incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut }
      alive.Conn.arm_idle bR bM eR eM c = ok c' ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.timers.retransmit.val (min c.timers.persist.val
                (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
      (c.state = .Closed ∨ c.state = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off → ka = seq.FAR ∧ ut = seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No) ∧
      ka.val = keepAliveDeadline c' ∧
      ut.val = userTimeoutDeadline c' ∧
      (ut ≠ seq.FAR →
        c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
        (c.send.una.val < c.send.max.val ∨ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val))) ∧
      (idle1 ≠ seq.FAR → IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c.now.val ∧ t_arm < idle1.val) := by
  obtain ⟨ka, ut, idle1, w, harm, hka_dl, hut_dl, hmin, hw0⟩ :=
    TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM c hiss_le
  have hw : w.val = min c.timers.retransmit.val (min c.timers.persist.val
      (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) := by
    simpa only [conn.Conn.timers, Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0
  have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hfar_num : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hcl : c.state = .Closed ∨ c.state = .Listen →
      ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR := by
    intro hst
    rcases hst with hst | hst <;>
      have hka : ka = seq.FAR := UScalar.eq_of_val_eq (by rw [hka_dl]; simp [keepAliveDeadline, hst]) <;>
      have hut : ut = seq.FAR := UScalar.eq_of_val_eq (by rw [hut_dl]; simp [userTimeoutDeadline, hst]) <;>
      exact ⟨hka, hut, UScalar.eq_of_val_eq (by rw [hmin, hka, hut, Nat.min_self])⟩
  have hoff : c.idle = conn.Idle.Off → ka = seq.FAR ∧ ut = seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No := by
    intro hoff
    obtain ⟨hka_f, hut_f⟩ := hidle_iff.mp hoff
    refine ⟨UScalar.eq_of_val_eq (by rw [hka_dl]; unfold keepAliveDeadline; simp [hka_f]),
            UScalar.eq_of_val_eq (by rw [hut_dl]; unfold userTimeoutDeadline; simp [hut_f]),
            hka_ow hka_f⟩
  have hka_post : c.idle = conn.Idle.On → ka ≠ seq.FAR →
      c.keep_alive_ms ≠ seq.FAR ∧ c.keep_alive_owed = conn.KeepAlive.No ∧
      (c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2) ∧
      c.send.max = c.send.una ∧
      c.keep_alive_from.val ≤ c.now.val ∧ c.keep_alive_from.val < ka.val := by
    intro hid hka_ne
    have hka_lt : ka.val < seq.FAR.val := by
      have hle : ka.val ≤ seq.FAR.val := by rw [hfar_val]; scalar_tac
      have hne_v : ka.val ≠ seq.FAR.val := fun hv => hka_ne (UScalar.eq_of_val_eq hv)
      omega
    have hdl := hka_dl
    unfold keepAliveDeadline at hdl
    dsimp only at hdl
    split_ifs at hdl with hnc
    · exact False.elim (by omega)
    all_goals
      push Not at hnc
      obtain ⟨hka_f, helig_ne, hmax_eq, howed_ne⟩ := hnc
      have hst_or : c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2 := by
        cases hst : c.state <;> simp [hst] at helig_ne ⊢
      have hft : HasFourTuple c.state := by rcases hst_or with h | h | h <;> simp [HasFourTuple, h]
      have howed_no : c.keep_alive_owed = conn.KeepAlive.No := by
        cases hko : c.keep_alive_owed <;> simp [hko] at howed_ne ⊢
      have hpos : 1 ≤ c.keep_alive_ms.val := by
        rcases hka_ms with h | h
        · exact False.elim (hka_f h)
        · exact h.1
      have hfar_gt0 : 0 < seq.FAR.val := by rw [hfar_num]; decide
      have hkaf_lt : c.keep_alive_from.val < ka.val := by
        rw [hdl] at hka_lt ⊢
        by_cases hp : 0 < c.probes_unanswered.val
        · have hintvl_pos : 1 ≤ c.settings.keep_alive_intvl_ms.val ∨ 1 ≤ c.rtt.rto.val := by
            rcases hintvl_or with h0 | h1 | h2
            · rw [h0] at hp; cases hp
            · exact Or.inl h1
            · exact Or.inr (h2 hft)
          have hstep_pos : 1 ≤ max c.settings.keep_alive_intvl_ms.val (min c.rtt.rto.val seq.FAR.val) := by
            rcases hintvl_pos with h1 | h2
            · exact le_trans h1 (le_max_left _ _)
            · exact le_trans (le_min h2 hfar_gt0) (le_max_right _ _)
          omega
        · omega
      exact ⟨hka_f, howed_no, hst_or, hmax_eq, (htimes hft).1, hkaf_lt⟩
  have hut_post : c.idle = conn.Idle.On → ut ≠ seq.FAR →
      c.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c.state ∧
      ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) ∧
      (c.send.una.val < c.send.max.val ∨ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val)) ∧
      ∃ t_ut, t_ut ≤ c.now.val ∧ t_ut < ut.val := by
    intro hid hut_ne
    have hut_lt : ut.val < seq.FAR.val := by
      have hle : ut.val ≤ seq.FAR.val := by rw [hfar_val]; scalar_tac
      have hne_v : ut.val ≠ seq.FAR.val := fun hv => hut_ne (UScalar.eq_of_val_eq hv)
      omega
    have hdl := hut_dl
    unfold userTimeoutDeadline at hdl
    dsimp only at hdl
    split_ifs at hdl with hnc1 hnc2 hlt_um hho hz hleft hka2
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · push Not at hnc1
      obtain ⟨hut_f, hinact_ne⟩ := hnc1
      have hft : HasFourTuple c.state := by
        cases hst : c.state <;> simp [hst, HasFourTuple] at hinact_ne ⊢
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hut_f h)
        · exact h.1
      have hnot_pa : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) := by
        rintro ⟨hw0, hpa, hne_iss⟩
        exact hnc2 ⟨hw0, by simp [hpa], by simp [hne_iss]⟩
      exact ⟨hut_f, hft, hnot_pa, Or.inl hlt_um, c.outstanding_since.val, (htimes hft).2.1, by omega⟩
    · push Not at hnc1
      obtain ⟨hut_f, hinact_ne⟩ := hnc1
      have hft : HasFourTuple c.state := by
        cases hst : c.state <;> simp [hst, HasFourTuple] at hinact_ne ⊢
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hut_f h)
        · exact h.1
      have hnot_pa : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) := by
        rintro ⟨hw0, hpa, hne_iss⟩
        exact hnc2 ⟨hw0, by simp [hpa], by simp [hne_iss]⟩
      have hle_os : min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val ≤ ut.val := by
        rw [hdl]; exact Nat.le_max_left _ _
      exact ⟨hut_f, hft, hnot_pa, Or.inl hlt_um, c.outstanding_since.val, (htimes hft).2.1, by omega⟩
    · push Not at hnc1
      obtain ⟨hut_f, hinact_ne⟩ := hnc1
      have hft : HasFourTuple c.state := by
        cases hst : c.state <;> simp [hst, HasFourTuple] at hinact_ne ⊢
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hut_f h)
        · exact h.1
      have hnot_pa : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) := by
        rintro ⟨hw0, hpa, hne_iss⟩
        exact hnc2 ⟨hw0, by simp [hpa], by simp [hne_iss]⟩
      exact ⟨hut_f, hft, hnot_pa, Or.inl hlt_um, c.outstanding_since.val, (htimes hft).2.1, by omega⟩
    · push Not at hnc1
      obtain ⟨hut_f, hinact_ne⟩ := hnc1
      have hft : HasFourTuple c.state := by
        cases hst : c.state <;> simp [hst, HasFourTuple] at hinact_ne ⊢
      have hpos : 1 ≤ c.user_timeout_ms.val := by
        rcases hut_ms with h | h
        · exact False.elim (hut_f h)
        · exact h.1
      have hnot_pa : ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧ c.send.una ≠ c.send.iss) := by
        rintro ⟨hw0, hpa, hne_iss⟩
        exact hnc2 ⟨hw0, by simp [hpa], by simp [hne_iss]⟩
      have hle_lh : min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val ≤ ut.val := by
        rw [hdl]; exact Nat.le_max_left _ _
      exact ⟨hut_f, hft, hnot_pa, Or.inr hka2, c.last_heard.val, (htimes hft).2.2, by omega⟩
    · exact False.elim (by omega)
  refine ⟨ka, ut, idle1, w, harm, hmin, hw, hcl, hka_ow, hoff, hka_dl, hut_dl,
    fun hut_ne => by
      have hidle_on : c.idle = conn.Idle.On := by
        cases hid : c.idle with
        | On => rfl
        | Off => exact False.elim (hut_ne (hoff hid).2.1)
      let ⟨h1, h2, _, h4, _⟩ := hut_post hidle_on hut_ne
      exact ⟨h1, h2, h4⟩, ?_⟩
  intro hne_idle
  have hidle_on : c.idle = conn.Idle.On := by
    cases hid : c.idle with
    | On => rfl
    | Off =>
      obtain ⟨hka_f, hut_f, -⟩ := hoff hid
      exact False.elim (hne_idle (UScalar.eq_of_val_eq (by rw [hmin, hka_f, hut_f, Nat.min_self])))
  by_cases hka_ne : ka ≠ seq.FAR
  · obtain ⟨h1, h2, h3, h4, hle_k, hlt_k⟩ := hka_post hidle_on hka_ne
    refine ⟨⟨hidle_on, Or.inl ⟨hka_ne, h1, h2, h3, h4⟩⟩, ?_⟩
    by_cases hut_ne : ut ≠ seq.FAR
    · obtain ⟨-, -, -, -, t_ut, hle_u, hlt_u⟩ := hut_post hidle_on hut_ne
      exact ⟨min c.keep_alive_from.val t_ut, Nat.le_trans (Nat.min_le_left _ _) hle_k, by rw [hmin]; omega⟩
    · push Not at hut_ne
      have hka_le : ka.val ≤ ut.val := by rw [hut_ne, hfar_val]; scalar_tac
      exact ⟨c.keep_alive_from.val, hle_k, by rw [hmin, Nat.min_eq_left hka_le]; exact hlt_k⟩
  · push Not at hka_ne
    have hut_ne : ut ≠ seq.FAR := by
      intro hut_f; apply hne_idle; apply UScalar.eq_of_val_eq; rw [hmin, hka_ne, hut_f, Nat.min_self]
    obtain ⟨h1, h2, h3, h4, t_ut, hle_u, hlt_u⟩ := hut_post hidle_on hut_ne
    have hut_le : ut.val ≤ ka.val := by rw [hka_ne, hfar_val]; scalar_tac
    exact ⟨⟨hidle_on, Or.inr ⟨hut_ne, h1, h2, h3, h4⟩⟩, t_ut, hle_u, by rw [hmin, Nat.min_eq_right hut_le]; exact hlt_u⟩

end TcpLayerTopHandshakeStatusSet
