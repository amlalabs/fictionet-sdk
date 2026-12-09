import FictionetLayerUdp.Groups.wrap_slot
import Library

/-! # `wrap_slot`, the one place proofs read it

`wrap_slot at_ entries` wraps a ring-buffer slot index into `0 .. entries - 1`:
keeping `at_` when `at_ < entries`, subtracting `entries` once when that lands
below `entries`, and otherwise taking `at_ % entries`.

`wrap_slot_effect` states its run as `WrapSlotRun`. This is the only file that unfolds `wrap_slot`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `wrap_slot` answers. -/
inductive WrapSlotRun (at_ entries : Usize) : Usize → Prop
  /-- `at_` is already below `entries`. -/
  | in_range (lt : at_ < entries) : WrapSlotRun at_ entries at_
  /-- Subtracting `entries` once lands below `entries`. -/
  | once {wrapped : Usize}
      (ge : ¬ at_ < entries)
      (sub : at_ - entries = ok wrapped)
      (lt : wrapped < entries) :
      WrapSlotRun at_ entries wrapped
  /-- Falls back to `at_ % entries`. -/
  | modulo {wrapped rem : Usize}
      (ge : ¬ at_ < entries)
      (sub : at_ - entries = ok wrapped)
      (ge_wrapped : ¬ wrapped < entries)
      (rem_eq : at_ % entries = ok rem) :
      WrapSlotRun at_ entries rem

theorem wrap_slot_to_run {at_ entries out : Usize}
    (h : wrap_slot at_ entries = ok out) :
    WrapSlotRun at_ entries out := by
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

theorem wrap_slot_of_run {at_ entries out : Usize}
    (run : WrapSlotRun at_ entries out) :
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
    wrap_slot at_ entries = ok out ↔ WrapSlotRun at_ entries out :=
  ⟨wrap_slot_to_run, wrap_slot_of_run⟩

end UdpEffect
