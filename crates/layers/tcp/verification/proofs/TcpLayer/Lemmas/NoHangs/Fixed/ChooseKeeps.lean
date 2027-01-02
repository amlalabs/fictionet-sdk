import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.ColdWalk.Keeps
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # The walk through `choose_len`

`choose_len` sets the clock, clears what was put off earlier, and offers row after row. A fact `P` that holds
once the clock is set and that each offer keeps holds of the host it answers, and a choice of nothing leaves
nothing prepared (`choose_len_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {P : Tcp M Bf Rn Rw Ow → Prop}

/-- `offer` at a time from `first` to `last` keeps `P`. -/
abbrev OfferKeeps (mem : memory.Memory M Bf Rn Rw Ow) (first last : U64) (P : Tcp M Bf Rn Rw Ow → Prop) : Prop :=
  ∀ {t t' at_ now o}, first.val ≤ now.val → now.val ≤ last.val → Tcp.offer mem t at_ now = ok (o, t') → P t → P t'

/-- What TCP offers next does not matter to `P`, nor that it passes over a reply that follows another. -/
abbrev ChoiceKeeps (mem : memory.Memory M Bf Rn Rw Ow) (P : Tcp M Bf Rn Rw Ow → Prop) : Prop :=
  ∀ {t behind prepared}, TcpEffect.PassesOver mem t behind → P t → P { t with owed_behind := behind, prepared }

theorem choose_rows_cold_keeps {first last : U64} (offered : OfferKeeps mem first last P) (chosen : ChoiceKeeps mem P)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {reply : Bool} {o : Option (Usize × Usize)} (above : first.val ≤ now.val)
    (below : now.val ≤ last.val)
    (h : Tcp.choose_rows_cold mem s now reply = ok (o, s')) (hq : P s) : P s' := by
  simp only [TcpEffect.Tcp.choose_rows_cold_eq] at h
  obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨a, _, h⟩ := Library.bind_ok_inv h
  exact (TcpLayerColdWalk.keeps mem P now reply count
    (fun _ _ _ _ hq h => offered above below h hq)
    (fun _ hq => chosen (.refl _) hq) _ s s' a 0#usize o (le_refl _) hq h).1

theorem choose_len_loop0_keeps {first last : U64} (offered : OfferKeeps mem first last P) (chosen : ChoiceKeeps mem P) (now : U64)
    (above : first.val ≤ now.val) (below : now.val ≤ last.val) (count start : Usize)
    (k : Nat) (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      P s → TcpEffect.Tcp.chooseLenWalk₀ mem now s count start at' = ok (o, s') →
      P s' ∧ (o = none → s'.prepared = .Nothing) := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hstart hat] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have q1 := offered above below h1 hq
    split at h
    · obtain ⟨at1, ha1, h⟩ := Library.bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := Library.bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := TcpLayerArrive.add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact ⟨chosen (.refl _) q1, fun _ => rfl⟩
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact ⟨q1, nofun⟩

/-- **What holds once TCP's clock is set, and what was put off earlier is cleared, holds after the choice,
and a choice of nothing leaves nothing prepared.** -/
theorem choose_len_keeps {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {o : Option Usize}
    (offered : OfferKeeps mem (TcpLayerStepClock.clockAt now) (TcpLayerStepClock.effNow s now) P) (chosen : ChoiceKeeps mem P)
    (cleared : ∀ {s₁}, (if (TcpLayerStepClock.stepped s now).deferred_mask != 0#u8 then
      Tcp.maybe_clear_deferred mem (TcpLayerStepClock.stepped s now) (TcpLayerStepClock.effNow s now)
      else ok (TcpLayerStepClock.stepped s now)) = ok s₁ → P s₁)
    (quiet : s.deferred_mask = 0#u8 → P s)
    (h : Tcp.choose_len mem s now = ok (o, s')) : P s' ∧ (o = none → s'.prepared = .Nothing) := by
  have below : (TcpLayerStepClock.clockAt now).val ≤ (TcpLayerStepClock.effNow s now).val := by
    rw [TcpLayerStepClock.clockAt_val, TcpLayerStepClock.effNow_val]; exact Nat.le_max_left _ _
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
    have q1 := cleared h1
    split at h
    · have run := TcpEffect.Tcp.chooseOwing_run h
      exact ⟨run.keeps (fun _ _ _ passed kept => chosen passed kept)
        (fun _ _ _ _ kept _ _ walk => choose_rows_cold_keeps offered chosen below (Nat.le_refl _) walk kept) q1,
        run.of_none⟩
    · obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
      split at h
      · rename_i hpos
        obtain ⟨start, hstart, h⟩ := Library.bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
        exact choose_len_loop0_keeps offered chosen _ (Nat.le_refl _) below count start count.val hslt s1 start o s' hslt
          (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) q1 h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact ⟨chosen (.refl _) q1, fun _ => rfl⟩
  · next still =>
    have hq := quiet (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at still
      exact still.2)
    obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i hpos
      obtain ⟨start, hstart, h⟩ := Library.bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now count start start hslt hslt] at h
      exact choose_len_loop0_keeps offered chosen _ (Nat.le_refl _) below count start count.val hslt s start o s' hslt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hq h
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact ⟨chosen (.refl _) hq, fun _ => rfl⟩

end TcpLayerNoHangs
