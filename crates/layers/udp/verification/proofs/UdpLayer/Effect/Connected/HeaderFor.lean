import FictionetLayerUdp.Groups.connected_ConnectedUdp_header_for
import UdpLayer.Effect.Connected.AddressNe
import UdpLayer.Effect.Connected.InnerCapacity
import UdpLayer.Top.Connected.Forwards

/-! # `ConnectedUdp::header_for`, the one place proofs read it

It admits a datagram between the binding's logical endpoints that fits the
carrying service, and asks IP for one between the two UDP endpoints. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_core.layer
open UdpLayerRfc (Forwards carried)

set_option autoImplicit false

namespace UdpEffect

/-- What `header_for` answers. -/
inductive HeaderForRun (binding : ConnectedUdp) (request : IpSend U32 fictionet_interface_datagrams.Leading) :
    Sending (IpSend U32 fictionet_interface_datagrams.Leading) SendRefusal → Prop
  | admitted {octets : U32} (forwards : Forwards binding request)
      (longer : octets.val = request.payload.val + 8) :
      HeaderForRun binding request
        (.Now { len := HEADER, requested := carried binding request octets, least := 0#usize })
  | refused {why : SendRefusal} (not_forwarded : ¬ Forwards binding request) :
      HeaderForRun binding request (.Never why)

theorem header_for_effect (binding : ConnectedUdp) (request : IpSend U32 fictionet_interface_datagrams.Leading) :
    ∃ answer, ConnectedUdp.header_for binding request = ok answer ∧
      HeaderForRun binding request answer := by
  obtain ⟨eight, header, value⟩ := header_octets
  obtain ⟨most, capacity, limit⟩ := inner_capacity_effect binding.outer_limit
  obtain ⟨otherSource, comparesSource, source⟩ := address_ne request.source binding.inner_source
  obtain ⟨otherDestination, comparesDestination, destination⟩ :=
    address_ne request.destination binding.inner_destination
  generalize run : ConnectedUdp.header_for binding request = result
  unfold ConnectedUdp.header_for at run
  simp only [comparesSource, comparesDestination, header, capacity, bind_ok, lift,
    core.option.Option.is_some, Option.isSome_iff_ne_none, connected.UDP] at run
  clear comparesSource comparesDestination header capacity
  rcases request with ⟨_, _, _, _, hops, fragments, _, payload, _, _⟩
  dsimp only at run source destination
  repeat' split at run
  all_goals try simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
  all_goals first
    | exact ⟨_, run.symm, .refused fun forwards => forwards.hops rfl⟩
    | exact ⟨_, run.symm, .refused fun forwards => by
        cases forwards
        grind⟩
    | obtain ⟨octets, sum, longer⟩ := Library.ok_of_spec
        (U32.add_spec (x := payload) (y := eight) (by scalar_tac))
      simp only [sum, bind_ok] at run
      exact ⟨_, run.symm, .admitted (by constructor <;> grind) (by grind)⟩

end UdpEffect
