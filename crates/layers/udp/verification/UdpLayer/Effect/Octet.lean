import FictionetInterfaceDatagrams.Groups.octet
import Library

/-! # `octet`, the one place proofs read it

`octet p at_` returns the byte at index `at_` of `p`, or `0` when `at_` is at
or past the end of `p`.

`octet_effect` states its run as `OctetRun`. This is the only file that unfolds `octet`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `octet` answers. -/
inductive OctetRun (p : Slice U8) (at_ : Usize) : U8 → Prop
  /-- `at_` is in bounds and reads byte `b`. -/
  | in_bounds {b : U8}
      (lt : at_ < Slice.len p)
      (elem : Slice.index_usize p at_ = ok b) :
      OctetRun p at_ b
  /-- `at_` is out of bounds and returns `0`. -/
  | out_of_bounds
      (ge : ¬ at_ < Slice.len p) :
      OctetRun p at_ 0#u8

theorem octet_to_run {p : Slice U8} {at_ : Usize} {out : U8}
    (h : octet p at_ = ok out) :
    OctetRun p at_ out := by
  unfold octet at h
  by_cases hlt : at_ < Slice.len p
  · simp only [hlt, ↓reduceIte] at h
    exact .in_bounds hlt h
  · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .out_of_bounds hlt

theorem octet_of_run {p : Slice U8} {at_ : Usize} {out : U8}
    (run : OctetRun p at_ out) :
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
    octet p at_ = ok out ↔ OctetRun p at_ out :=
  ⟨octet_to_run, octet_of_run⟩

end UdpEffect
