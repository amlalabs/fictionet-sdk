import FictionetLayerUdp.Groups.takes

/-! # `takes`, the one place proofs read it

`takes address specific1` decides whether a socket bound to `address` accepts
a datagram with specific destination `specific1`: wildcard sockets accept all
destinations, bound sockets reject `none`, and otherwise delegate to `bound_to`.

`takes_effect` states its run as `TakesRun`, summing the call step with
`bound_to` when called. This is the only file that unfolds `takes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `takes` answers and the steps it takes. -/
inductive TakesRun : Option fictionet_core.addresses.Address →
    Option fictionet_core.addresses.Address → Bool → Nat → Prop
  /-- Wildcard socket takes any destination. -/
  | wildcard {specific1 : Option fictionet_core.addresses.Address} :
      TakesRun none specific1 true 1
  /-- Specific socket rejects a datagram with no specific destination. -/
  | no_specific {a : fictionet_core.addresses.Address} :
      TakesRun (some a) none false 1
  /-- Specific socket checks `bound_to` against the specific destination. -/
  | check {a d : fictionet_core.addresses.Address} {res : Bool}
      (bound : bound_to (some a) d = ok res) :
      TakesRun (some a) (some d) res (1 + 1)

/-- Every run of `takes` produces the same boolean and step count. -/
theorem TakesRun.det {address specific1 : Option fictionet_core.addresses.Address}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : TakesRun address specific1 b1 s1) (r2 : TakesRun address specific1 b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .wildcard => cases r2; exact ⟨rfl, rfl⟩
  | .no_specific => cases r2; exact ⟨rfl, rfl⟩
  | .check (bound := hb1) =>
    match r2 with
    | .check (bound := hb2) =>
      rw [hb1, Result.ok.injEq] at hb2
      exact ⟨hb2, rfl⟩

/-- Exact step count of `takes` on `address` and `specific1`. -/
def takesSteps (address specific1 : Option fictionet_core.addresses.Address) : Nat :=
  match address, specific1 with
  | some _, some _ => 1 + 1
  | _, _ => 1

theorem takes_to_run {address specific1 : Option fictionet_core.addresses.Address} {out : Bool}
    (h : takes address specific1 = ok out) :
    TakesRun address specific1 out (takesSteps address specific1) := by
  unfold takes at h
  cases address with
  | none =>
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .wildcard
  | some a =>
    cases specific1 with
    | none =>
      have hout := Result.ok.injEq.mp h
      subst hout
      exact .no_specific
    | some d =>
      exact .check h

theorem takes_of_run {address specific1 : Option fictionet_core.addresses.Address}
    {out : Bool} {steps : Nat} (run : TakesRun address specific1 out steps) :
    takes address specific1 = ok out := by
  unfold takes
  match run with
  | .wildcard => rfl
  | .no_specific => rfl
  | .check (bound := hb) => exact hb

/-- `takes` returns `out` if and only if a `TakesRun` yields `out`. -/
theorem takes_effect (address specific1 : Option fictionet_core.addresses.Address) (out : Bool) :
    takes address specific1 = ok out ↔
      TakesRun address specific1 out (takesSteps address specific1) :=
  ⟨takes_to_run, takes_of_run⟩

end UdpEffect
