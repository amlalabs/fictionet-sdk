import FictionetLayerUdp.Groups.matches_remote
import Library

/-! # `matches_remote`, the one place proofs read it

`matches_remote remote dest dst_port` checks whether an outbound destination
`(dest, dst_port)` matches a socket's optional connected remote peer:
unconnected sockets match any destination, while connected sockets require
port equality and `bound_to (some addr) dest`.

`matches_remote_effect` states its run as `MatchesRemoteRun`, summing the call
step with `bound_to` when connected. This is the only file that unfolds
`matches_remote`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `matches_remote` answers and the steps it takes. -/
inductive MatchesRemoteRun : Option (fictionet_core.addresses.Address × U16) →
    fictionet_core.addresses.Address → U16 → Bool → Nat → Prop
  /-- Unconnected socket matches any destination. -/
  | unconnected {dest : fictionet_core.addresses.Address} {dst_port : U16} :
      MatchesRemoteRun none dest dst_port true 1
  /-- Connected socket checks port equality and `bound_to`. -/
  | connected {a dest : fictionet_core.addresses.Address} {port dst_port : U16}
      {matched : Bool}
      (bound : bound_to (some a) dest = ok matched) :
      MatchesRemoteRun (some (a, port)) dest dst_port
        ((port = dst_port) && matched) (1 + 1)

/-- Every run of `matches_remote` produces the same boolean and step count. -/
theorem MatchesRemoteRun.det {remote : Option (fictionet_core.addresses.Address × U16)}
    {dest : fictionet_core.addresses.Address} {dst_port : U16}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : MatchesRemoteRun remote dest dst_port b1 s1)
    (r2 : MatchesRemoteRun remote dest dst_port b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .unconnected => cases r2; exact ⟨rfl, rfl⟩
  | .connected (bound := hb1) =>
    match r2 with
    | .connected (bound := hb2) =>
      rw [hb1, Result.ok.injEq] at hb2
      subst hb2
      exact ⟨rfl, rfl⟩

/-- Exact step count of `matches_remote` on `remote`. -/
def matchesRemoteSteps (remote : Option (fictionet_core.addresses.Address × U16)) : Nat :=
  match remote with
  | none => 1
  | some _ => 1 + 1

theorem matches_remote_to_run {remote : Option (fictionet_core.addresses.Address × U16)}
    {dest : fictionet_core.addresses.Address} {dst_port : U16} {out : Bool}
    (h : matches_remote remote dest dst_port = ok out) :
    MatchesRemoteRun remote dest dst_port out (matchesRemoteSteps remote) := by
  unfold matches_remote at h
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

theorem matches_remote_of_run {remote : Option (fictionet_core.addresses.Address × U16)}
    {dest : fictionet_core.addresses.Address} {dst_port : U16} {out : Bool} {steps : Nat}
    (run : MatchesRemoteRun remote dest dst_port out steps) :
    matches_remote remote dest dst_port = ok out := by
  unfold matches_remote
  match run with
  | .unconnected => rfl
  | .connected (bound := hb) =>
    simp only [uncurry_apply_pair]
    rw [hb, bind_ok]

/-- `matches_remote` returns `out` if and only if a `MatchesRemoteRun` yields `out`. -/
theorem matches_remote_effect (remote : Option (fictionet_core.addresses.Address × U16))
    (dest : fictionet_core.addresses.Address) (dst_port : U16) (out : Bool) :
    matches_remote remote dest dst_port = ok out ↔
      MatchesRemoteRun remote dest dst_port out (matchesRemoteSteps remote) :=
  ⟨matches_remote_to_run, matches_remote_of_run⟩

end UdpEffect
