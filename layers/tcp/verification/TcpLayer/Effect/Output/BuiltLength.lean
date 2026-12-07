import FictionetLayerTcp.Groups.output_Built_length

/-! # `Built::length`, the one place proofs read it

`Built::length` adds the header length and the cast payload length of a built
segment.

`built_length_effect` states a run as `BuiltLengthRun`. This is the only file
that unfolds `output.Built.length`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Built::length` answers. -/
inductive BuiltLengthRun (self : output.Built) : Usize → Prop
  | mk {len : Usize}
      (add_len : self.header + UScalar.cast .Usize self.plan.text = ok len) :
      BuiltLengthRun self len

/-- `BuiltLengthRun` is deterministic. -/
theorem BuiltLengthRun.det {self : output.Built} {r1 r2 : Usize}
    (h1 : BuiltLengthRun self r1) (h2 : BuiltLengthRun self r2) : r1 = r2 := by
  match h1, h2 with
  | .mk (add_len := ha1), .mk (add_len := ha2) =>
    rw [ha1, Result.ok.injEq] at ha2
    exact ha2

theorem built_length_to_run {self : output.Built} {len : Usize}
    (h : output.Built.length self = ok len) : BuiltLengthRun self len := by
  unfold output.Built.length at h
  simp only [lift, bind_ok] at h
  exact .mk h

theorem built_length_of_run {self : output.Built} {len : Usize}
    (run : BuiltLengthRun self len) : output.Built.length self = ok len := by
  unfold output.Built.length
  match run with
  | .mk (add_len := hadd) =>
    simp only [lift, bind_ok]
    exact hadd

/-- The effect lemma of `Built::length`, the only proof that unfolds it. -/
theorem built_length_effect (self : output.Built) (len : Usize) :
    output.Built.length self = ok len ↔ BuiltLengthRun self len :=
  ⟨built_length_to_run, built_length_of_run⟩

end TcpEffect
