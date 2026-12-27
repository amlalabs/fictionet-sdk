import FictionetLayerUdp.Groups.takes
import FictionetLayerUdp.Groups.check

/-! # `takes`, the one place proofs read it

`takes address specific1` decides whether a socket bound to `address` accepts
a datagram with specific destination `specific1`: wildcard sockets accept all
destinations, bound sockets reject `none`, and otherwise delegate to `bound_to`.

`takes_effect` states its run as `TakesRun`. This is the only file that unfolds `takes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `takes` answers. -/
inductive TakesRun : Option fictionet_core.addresses.Address →
    Option fictionet_core.addresses.Address → Bool → Prop
  /-- Wildcard socket takes any destination. -/
  | wildcard {specific1 : Option fictionet_core.addresses.Address} :
      TakesRun none specific1 true
  /-- Specific socket rejects a datagram with no specific destination. -/
  | no_specific {a : fictionet_core.addresses.Address} :
      TakesRun (some a) none false
  /-- Specific socket checks `bound_to` against the specific destination. -/
  | check {a d : fictionet_core.addresses.Address} {res : Bool}
      (bound : bound_to (some a) d = ok res) :
      TakesRun (some a) (some d) res

theorem takes_to_run {address specific1 : Option fictionet_core.addresses.Address} {out : Bool}
    (h : takes address specific1 = ok out) :
    TakesRun address specific1 out := by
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
    {out : Bool} (run : TakesRun address specific1 out) :
    takes address specific1 = ok out := by
  unfold takes
  match run with
  | .wildcard => rfl
  | .no_specific => rfl
  | .check (bound := hb) => exact hb

/-- `takes` returns `out` if and only if a `TakesRun` yields `out`. -/
theorem takes_effect (address specific1 : Option fictionet_core.addresses.Address) (out : Bool) :
    takes address specific1 = ok out ↔
      TakesRun address specific1 out :=
  ⟨takes_to_run, takes_of_run⟩

end UdpEffect
