import FictionetLayerUdp.Groups.from_remote
import Library

/-! # `from_remote`, the one place proofs read it

`from_remote remote source source_port` checks whether an incoming datagram
from `(source, source_port)` matches a socket's optional connected remote peer:
unconnected sockets match any peer, while connected sockets require a nonzero
matching source port and `bound_to (some addr) source`.

`from_remote_effect` states its run as `FromRemoteRun`. This is the only file that unfolds `from_remote`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `from_remote` answers. -/
inductive FromRemoteRun : Option (fictionet_core.addresses.Address × U16) →
    fictionet_core.addresses.Address → U16 → Bool → Prop
  /-- Unconnected socket accepts any remote peer. -/
  | unconnected {source : fictionet_core.addresses.Address} {source_port : U16} :
      FromRemoteRun none source source_port true
  /-- Connected socket checks port equality (nonzero) and `bound_to`. -/
  | connected {a source : fictionet_core.addresses.Address} {port source_port : U16}
      {matched : Bool}
      (bound : bound_to (some a) source = ok matched) :
      FromRemoteRun (some (a, port)) source source_port
        (((port = source_port) && (source_port != 0#u16)) && matched)

theorem from_remote_to_run {remote : Option (fictionet_core.addresses.Address × U16)}
    {source : fictionet_core.addresses.Address} {source_port : U16} {out : Bool}
    (h : from_remote remote source source_port = ok out) :
    FromRemoteRun remote source source_port out := by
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
    {source : fictionet_core.addresses.Address} {source_port : U16} {out : Bool}
    (run : FromRemoteRun remote source source_port out) :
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
      FromRemoteRun remote source source_port out :=
  ⟨from_remote_to_run, from_remote_of_run⟩

end UdpEffect
