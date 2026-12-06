import FictionetLayerUdp.Groups.from_remote
import Library

/-! # `from_remote`, the one place proofs read it

`from_remote remote source source_port` checks whether an incoming datagram
from `(source, source_port)` matches a socket's optional connected remote peer:
unconnected sockets match any peer, while connected sockets require a nonzero
matching source port and `bound_to (some addr) source`.

`from_remote_effect` states its run as `FromRemoteRun`, summing the call step
with `bound_to` when connected. This is the only file that unfolds `from_remote`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `from_remote` answers and the steps it takes. -/
inductive FromRemoteRun : Option (fictionet_core.addresses.Address × U16) →
    fictionet_core.addresses.Address → U16 → Bool → Nat → Prop
  /-- Unconnected socket accepts any remote peer. -/
  | unconnected {source : fictionet_core.addresses.Address} {source_port : U16} :
      FromRemoteRun none source source_port true 1
  /-- Connected socket checks port equality (nonzero) and `bound_to`. -/
  | connected {a source : fictionet_core.addresses.Address} {port source_port : U16}
      {matched : Bool}
      (bound : bound_to (some a) source = ok matched) :
      FromRemoteRun (some (a, port)) source source_port
        (((port = source_port) && (source_port != 0#u16)) && matched) (1 + 1)

/-- Every run of `from_remote` produces the same boolean and step count. -/
theorem FromRemoteRun.det {remote : Option (fictionet_core.addresses.Address × U16)}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : FromRemoteRun remote source source_port b1 s1)
    (r2 : FromRemoteRun remote source source_port b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .unconnected => cases r2; exact ⟨rfl, rfl⟩
  | .connected (bound := hb1) =>
    match r2 with
    | .connected (bound := hb2) =>
      rw [hb1, Result.ok.injEq] at hb2
      subst hb2
      exact ⟨rfl, rfl⟩

/-- Exact step count of `from_remote` on `remote`. -/
def fromRemoteSteps (remote : Option (fictionet_core.addresses.Address × U16)) : Nat :=
  match remote with
  | none => 1
  | some _ => 1 + 1

theorem from_remote_to_run {remote : Option (fictionet_core.addresses.Address × U16)}
    {source : fictionet_core.addresses.Address} {source_port : U16} {out : Bool}
    (h : from_remote remote source source_port = ok out) :
    FromRemoteRun remote source source_port out (fromRemoteSteps remote) := by
  unfold from_remote at h
  cases remote with
  | none =>
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .unconnected
  | some p =>
    rcases p with ⟨a, port⟩
    simp only [uncurry_apply_pair] at h
    obtain ⟨matched, hb, hret⟩ := Library.bind_ok_inv h
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .connected hb

theorem from_remote_of_run {remote : Option (fictionet_core.addresses.Address × U16)}
    {source : fictionet_core.addresses.Address} {source_port : U16} {out : Bool} {steps : Nat}
    (run : FromRemoteRun remote source source_port out steps) :
    from_remote remote source source_port = ok out := by
  unfold from_remote
  match run with
  | .unconnected => rfl
  | .connected (bound := hb) =>
    simp only [uncurry_apply_pair]
    rw [hb, bind_ok]

/-- `from_remote` returns `out` if and only if a `FromRemoteRun` yields `out`. -/
theorem from_remote_effect (remote : Option (fictionet_core.addresses.Address × U16))
    (source : fictionet_core.addresses.Address) (source_port : U16) (out : Bool) :
    from_remote remote source source_port = ok out ↔
      FromRemoteRun remote source source_port out (fromRemoteSteps remote) :=
  ⟨from_remote_to_run, from_remote_of_run⟩

end UdpEffect
