import RfcFormTcpReading
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # A typed datagram's addresses as TCP and the reading name them

`dg_typed_addresses`: the address pair a datagram reports and its
`network_of` are the endpoints the carrier supplied, and they read as the
reading's source and destination (`tcpDgSource`, `tcpDgDestination`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerDatagram

theorem dg_typed_addresses (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      tcpToAddr src = tcpDgSource d.endpoints ∧
      tcpToAddr dst = tcpDgDestination d.endpoints ∧
      net = TcpEffect.endpointsNetwork d.endpoints ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  obtain ⟨src, dst, addresses, network, -⟩ := TcpEffect.typed_network d
  refine ⟨src, dst, _, addresses, network, ?_⟩
  cases h : d.endpoints with
  | V4 s t =>
    have e : (src, dst) = (.V4 (core.num.U32.to_be_bytes s), .V4 (core.num.U32.to_be_bytes t)) := by
      rw [← Result.ok.injEq, ← addresses]
      simp [fictionet_interface_datagrams.DatagramSharedASliceU8.addresses,
        fictionet_interface_datagrams.DatagramEndpoints.addresses, h,
        fictionet_core.addresses.Address.v4, lift]
    cases e
    refine ⟨by simp [tcpToAddr, tcpDgSource, TcpEffect.u32_from_to_be],
      by simp [tcpToAddr, tcpDgDestination, TcpEffect.u32_from_to_be], by first | rfl | simp [h], ?_⟩
    exact Or.inl ⟨_, _, rfl, rfl, by simp [h, TcpEffect.endpointsNetwork, TcpEffect.u32_from_to_be]⟩
  | V6 s t =>
    have e : (src, dst) = (.V6 (core.num.U128.to_be_bytes s), .V6 (core.num.U128.to_be_bytes t)) := by
      rw [← Result.ok.injEq, ← addresses]
      simp [fictionet_interface_datagrams.DatagramSharedASliceU8.addresses,
        fictionet_interface_datagrams.DatagramEndpoints.addresses, h,
        fictionet_core.addresses.Address.v6, lift]
    cases e
    refine ⟨by simp [tcpToAddr, tcpDgSource, TcpEffect.u128_from_to_be],
      by simp [tcpToAddr, tcpDgDestination, TcpEffect.u128_from_to_be], by first | rfl | simp [h], ?_⟩
    exact Or.inr ⟨_, _, rfl, rfl, by simp [h, TcpEffect.endpointsNetwork, TcpEffect.u128_from_to_be]⟩

end TcpLayerDatagram
