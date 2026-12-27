import FictionetLayerUdp.Groups.matches_remote
import Library

/-! # `matches_remote`, the one place proofs read it

`matches_remote remote dest dst_port` checks whether an outbound destination
`(dest, dst_port)` matches a socket's optional connected remote peer:
unconnected sockets match any destination, while connected sockets require
port equality and `bound_to (some addr) dest`.

`matches_remote_effect` states its run as `MatchesRemoteRun`. This is the only file that unfolds
`matches_remote`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `matches_remote` answers. -/
inductive MatchesRemoteRun : Option (fictionet_core.addresses.Address × U16) →
    fictionet_core.addresses.Address → U16 → Bool → Prop
  /-- Unconnected socket matches any destination. -/
  | unconnected {dest : fictionet_core.addresses.Address} {dst_port : U16} :
      MatchesRemoteRun none dest dst_port true
  /-- Connected socket checks port equality and `bound_to`. -/
  | connected {a dest : fictionet_core.addresses.Address} {port dst_port : U16}
      {matched : Bool}
      (bound : bound_to (some a) dest = ok matched) :
      MatchesRemoteRun (some (a, port)) dest dst_port
        ((port = dst_port) && matched)

theorem matches_remote_to_run {remote : Option (fictionet_core.addresses.Address × U16)}
    {dest : fictionet_core.addresses.Address} {dst_port : U16} {out : Bool}
    (h : matches_remote remote dest dst_port = ok out) :
    MatchesRemoteRun remote dest dst_port out := by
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
    {dest : fictionet_core.addresses.Address} {dst_port : U16} {out : Bool}
    (run : MatchesRemoteRun remote dest dst_port out) :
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
      MatchesRemoteRun remote dest dst_port out :=
  ⟨matches_remote_to_run, matches_remote_of_run⟩

end UdpEffect
