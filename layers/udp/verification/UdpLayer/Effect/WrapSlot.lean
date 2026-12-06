import FictionetLayerUdp.Groups.wrap_slot
import Library

/-! # `wrap_slot`, the one place proofs read it

`wrap_slot at_ entries` wraps a ring-buffer slot index into `0 .. entries - 1`:
keeping `at_` when `at_ < entries`, subtracting `entries` once when that lands
below `entries`, and otherwise taking `at_ % entries`.

`wrap_slot_effect` states its run as `WrapSlotRun`, carrying the one step the
call takes. This is the only file that unfolds `wrap_slot`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `wrap_slot` answers and the step it takes. -/
inductive WrapSlotRun (at_ entries : Usize) : Usize → Nat → Prop
  /-- `at_` is already below `entries`. -/
  | in_range (lt : at_ < entries) : WrapSlotRun at_ entries at_ 1
  /-- Subtracting `entries` once lands below `entries`. -/
  | once {wrapped : Usize}
      (ge : ¬ at_ < entries)
      (sub : at_ - entries = ok wrapped)
      (lt : wrapped < entries) :
      WrapSlotRun at_ entries wrapped 1
  /-- Falls back to `at_ % entries`. -/
  | modulo {wrapped rem : Usize}
      (ge : ¬ at_ < entries)
      (sub : at_ - entries = ok wrapped)
      (ge_wrapped : ¬ wrapped < entries)
      (rem_eq : at_ % entries = ok rem) :
      WrapSlotRun at_ entries rem 1

/-- Every run of `wrap_slot` produces the same index and step count. -/
theorem WrapSlotRun.det {at_ entries out1 out2 : Usize} {s1 s2 : Nat}
    (r1 : WrapSlotRun at_ entries out1 s1) (r2 : WrapSlotRun at_ entries out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1 with
  | .in_range (lt := h1) =>
    match r2 with
    | .in_range .. => exact ⟨rfl, rfl⟩
    | .once (ge := h2) .. | .modulo (ge := h2) .. => exact absurd h1 h2
  | .once (ge := h1) (sub := hsub1) (lt := hlt1) =>
    match r2 with
    | .in_range (lt := h2) => exact absurd h2 h1
    | .once (sub := hsub2) .. =>
      rw [hsub1, Result.ok.injEq] at hsub2
      exact ⟨hsub2, rfl⟩
    | .modulo (sub := hsub2) (ge_wrapped := hge2) .. =>
      rw [hsub1, Result.ok.injEq] at hsub2
      subst hsub2
      exact absurd hlt1 hge2
  | .modulo (ge := h1) (sub := hsub1) (ge_wrapped := hge1) (rem_eq := hrem1) =>
    match r2 with
    | .in_range (lt := h2) => exact absurd h2 h1
    | .once (sub := hsub2) (lt := hlt2) .. =>
      rw [hsub1, Result.ok.injEq] at hsub2
      subst hsub2
      exact absurd hlt2 hge1
    | .modulo (rem_eq := hrem2) .. =>
      rw [hrem1, Result.ok.injEq] at hrem2
      exact ⟨hrem2, rfl⟩

theorem wrap_slot_to_run {at_ entries out : Usize}
    (h : wrap_slot at_ entries = ok out) :
    WrapSlotRun at_ entries out 1 := by
  unfold wrap_slot at h
  by_cases hlt : at_ < entries
  · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .in_range hlt
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨wrapped, hsub, h1⟩ := Library.bind_ok_inv h
    by_cases hw : wrapped < entries
    · simp only [hw, ↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact .once hlt hsub hw
    · simp only [hw, ↓reduceIte] at h1
      exact .modulo hlt hsub hw h1

theorem wrap_slot_of_run {at_ entries out : Usize} {steps : Nat}
    (run : WrapSlotRun at_ entries out steps) :
    wrap_slot at_ entries = ok out := by
  unfold wrap_slot
  match run with
  | .in_range (lt := hlt) =>
    simp only [hlt, ↓reduceIte]
  | .once (ge := hge) (sub := hsub) (lt := hw) =>
    simp only [hge, ↓reduceIte]
    rw [hsub, bind_ok]
    simp only [hw, ↓reduceIte]
  | .modulo (ge := hge) (sub := hsub) (ge_wrapped := hw) (rem_eq := hrem) =>
    simp only [hge, ↓reduceIte]
    rw [hsub, bind_ok]
    simp only [hw, ↓reduceIte]
    exact hrem

/-- `wrap_slot` returns `out` if and only if a `WrapSlotRun` yields `out`. -/
theorem wrap_slot_effect (at_ entries out : Usize) :
    wrap_slot at_ entries = ok out ↔ WrapSlotRun at_ entries out 1 :=
  ⟨wrap_slot_to_run, wrap_slot_of_run⟩

end UdpEffect
