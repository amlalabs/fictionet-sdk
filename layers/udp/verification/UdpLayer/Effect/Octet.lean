import FictionetLayerUdp.Groups.octet
import Library

/-! # `octet`, the one place proofs read it

`octet p at_` returns the byte at index `at_` of `p`, or `0` when `at_` is at
or past the end of `p`.

`octet_effect` states its run as `OctetRun`, carrying the one step the call
takes. This is the only file that unfolds `octet`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `octet` answers and the step it takes. -/
inductive OctetRun (p : Slice U8) (at_ : Usize) : U8 → Nat → Prop
  /-- `at_` is in bounds and reads byte `b`. -/
  | in_bounds {b : U8}
      (lt : at_ < Slice.len p)
      (elem : Slice.index_usize p at_ = ok b) :
      OctetRun p at_ b 1
  /-- `at_` is out of bounds and returns `0`. -/
  | out_of_bounds
      (ge : ¬ at_ < Slice.len p) :
      OctetRun p at_ 0#u8 1

/-- Every run of `octet` produces the same byte and step count. -/
theorem OctetRun.det {p : Slice U8} {at_ : Usize} {b1 b2 : U8} {s1 s2 : Nat}
    (r1 : OctetRun p at_ b1 s1) (r2 : OctetRun p at_ b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .in_bounds (lt := hlt1) (elem := he1) =>
    match r2 with
    | .in_bounds (elem := he2) .. =>
      rw [he1, Result.ok.injEq] at he2
      exact ⟨he2, rfl⟩
    | .out_of_bounds (ge := hge2) => exact absurd hlt1 hge2
  | .out_of_bounds (ge := hge1) =>
    match r2 with
    | .in_bounds (lt := hlt2) .. => exact absurd hlt2 hge1
    | .out_of_bounds .. => exact ⟨rfl, rfl⟩

theorem octet_to_run {p : Slice U8} {at_ : Usize} {out : U8}
    (h : octet p at_ = ok out) :
    OctetRun p at_ out 1 := by
  unfold octet at h
  by_cases hlt : at_ < Slice.len p
  · simp only [hlt, ↓reduceIte] at h
    exact .in_bounds hlt h
  · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .out_of_bounds hlt

theorem octet_of_run {p : Slice U8} {at_ : Usize} {out : U8} {steps : Nat}
    (run : OctetRun p at_ out steps) :
    octet p at_ = ok out := by
  unfold octet
  match run with
  | .in_bounds (lt := hlt) (elem := he) =>
    simp only [hlt, ↓reduceIte]
    exact he
  | .out_of_bounds (ge := hge) =>
    simp only [hge, ↓reduceIte]

/-- `octet` returns `out` if and only if an `OctetRun` yields `out`. -/
theorem octet_effect (p : Slice U8) (at_ : Usize) (out : U8) :
    octet p at_ = ok out ↔ OctetRun p at_ out 1 :=
  ⟨octet_to_run, octet_of_run⟩

end UdpEffect
