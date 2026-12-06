import FictionetLayerUdp.Groups.total
import Library

/-! # `total`, the one place proofs read it

`total capacity a b` checks that `a + b` fits within `capacity` without
overflow, returning `some (a + b)` when `a ≤ capacity` and `b ≤ capacity - a`,
and `none` otherwise.

`total_effect` states its run as `TotalRun`, carrying the one step the call
takes. This is the only file that unfolds `total`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `total` answers and the step it takes. -/
inductive TotalRun (capacity a b : Usize) : Option Usize → Nat → Prop
  /-- `a` alone exceeds `capacity`. -/
  | a_over (gt : a > capacity) : TotalRun capacity a b none 1
  /-- `a` fits, but `b` exceeds the remaining room `capacity - a`. -/
  | b_over {rem : Usize}
      (a_fits : ¬ a > capacity)
      (sub : capacity - a = ok rem)
      (gt : b > rem) :
      TotalRun capacity a b none 1
  /-- Both parts fit within `capacity`, returning their sum. -/
  | ok {rem sum : Usize}
      (a_fits : ¬ a > capacity)
      (sub : capacity - a = ok rem)
      (b_fits : ¬ b > rem)
      (add : a + b = ok sum) :
      TotalRun capacity a b (some sum) 1

/-- Every run of `total` produces the same value and step count. -/
theorem TotalRun.det {capacity a b : Usize} {out1 out2 : Option Usize} {s1 s2 : Nat}
    (r1 : TotalRun capacity a b out1 s1) (r2 : TotalRun capacity a b out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1 with
  | .a_over (gt := h1) =>
    match r2 with
    | .a_over .. => exact ⟨rfl, rfl⟩
    | .b_over (a_fits := h2) .. | .ok (a_fits := h2) .. => exact absurd h1 h2
  | .b_over (a_fits := h1) (sub := hsub1) (gt := hgt1) =>
    match r2 with
    | .a_over (gt := h2) => exact absurd h2 h1
    | .b_over .. => exact ⟨rfl, rfl⟩
    | .ok (sub := hsub2) (b_fits := hle2) .. =>
      rw [hsub1, Result.ok.injEq] at hsub2
      subst hsub2
      exact absurd hgt1 hle2
  | .ok (a_fits := h1) (sub := hsub1) (b_fits := hle1) (add := hadd1) =>
    match r2 with
    | .a_over (gt := h2) => exact absurd h2 h1
    | .b_over (sub := hsub2) (gt := hgt2) .. =>
      rw [hsub1, Result.ok.injEq] at hsub2
      subst hsub2
      exact absurd hgt2 hle1
    | .ok (add := hadd2) .. =>
      rw [hadd1, Result.ok.injEq] at hadd2
      subst hadd2
      exact ⟨rfl, rfl⟩

theorem total_to_run {capacity a b : Usize} {out : Option Usize}
    (h : fictionet_layer_udp.total capacity a b = ok out) :
    TotalRun capacity a b out 1 := by
  unfold fictionet_layer_udp.total at h
  by_cases ha : a > capacity
  · simp only [ha, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .a_over ha
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨rem, hsub, h1⟩ := Library.bind_ok_inv h
    by_cases hb : b > rem
    · simp only [hb, ↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact .b_over ha hsub hb
    · simp only [hb, ↓reduceIte] at h1
      obtain ⟨sum, hadd, hret⟩ := Library.bind_ok_inv h1
      have hout := Result.ok.injEq.mp hret
      subst hout
      exact .ok ha hsub hb hadd

theorem total_of_run {capacity a b : Usize} {out : Option Usize} {steps : Nat}
    (run : TotalRun capacity a b out steps) :
    fictionet_layer_udp.total capacity a b = ok out := by
  unfold fictionet_layer_udp.total
  match run with
  | .a_over (gt := ha) =>
    simp only [ha, ↓reduceIte]
  | .b_over (a_fits := ha) (sub := hsub) (gt := hb) =>
    simp only [ha, ↓reduceIte]
    rw [hsub, bind_ok]
    simp only [hb, ↓reduceIte]
  | .ok (a_fits := ha) (sub := hsub) (b_fits := hb) (add := hadd) =>
    simp only [ha, ↓reduceIte]
    rw [hsub, bind_ok]
    simp only [hb, ↓reduceIte]
    rw [hadd, bind_ok]

/-- `total` returns `out` if and only if a `TotalRun` yields `out`. -/
theorem total_effect (capacity a b : Usize) (out : Option Usize) :
    fictionet_layer_udp.total capacity a b = ok out ↔ TotalRun capacity a b out 1 :=
  ⟨total_to_run, total_of_run⟩

end UdpEffect
