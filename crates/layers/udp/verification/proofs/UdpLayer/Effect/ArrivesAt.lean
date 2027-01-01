import FictionetLayerUdp.Groups.arrives_at
import UdpLayer.Effect.RouteEnd

/-! # `arrives_at`, the one place proofs read it

The address the checksum covers is the one that `rfc/udp`'s `sourceRouted` names. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

theorem arrives_at_spec {source remote : fictionet_core.addresses.Address} {A : Udp.IpAddrs} {options : Slice U8}
    (short : options.length ≤ 65535) (pair : SameIp source remote A) :
    ∃ last, arrives_at remote options = ok last ∧ SameIp source last (Udp.sourceRouted A (octs options.val)) := by
  obtain ⟨last, ran, is⟩ := route_end_spec short 20
  unfold arrives_at
  rw [ran, bind_ok]
  match source, remote, A, pair with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨from_, to_⟩ =>
    cases last with
    | none => exact ⟨_, rfl, by simp [Udp.sourceRouted, (Option.map_eq_none_iff.1 is.symm), SameIp, from_, to_]⟩
    | some last =>
      obtain ⟨final, routed, octets⟩ := Option.map_eq_some_iff.1 is.symm
      exact ⟨_, rfl, by simp [Udp.sourceRouted, routed, SameIp, from_, octets]⟩
  | .V6 _, .V6 _, .v6 _ _ _ _, same_ => exact ⟨_, by cases last <;> rfl, same_⟩

end UdpEffect
