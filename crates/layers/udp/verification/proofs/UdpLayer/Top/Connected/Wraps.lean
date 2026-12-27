import UdpLayer.Effect.Connected.Wrap
import UdpLayer.Top.Connected.Sends

/-! # The octets `ConnectedUdp` puts in front of a datagram, against `rfc/udp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_interface_datagrams
open fictionet_layer_udp.connected.ConnectedUdp.Insts.Fictionet_coreLayerLayerIpSendU32TupleIpSendU32TupleSendRefusal (wrap)

set_option autoImplicit false

namespace UdpLayerRfc

/-- `wrap` always returns, with the binding unchanged. When the binding forwards
`request` and `out` holds eight octets and then the payload asked for, it makes
`out` an encoding of the datagram with that payload from the local port to the
remote port (RFC 768), its checksum over the addresses of the outer IP header.
Otherwise it writes nothing. -/
theorem connected_wrap_rfc {binding : ConnectedUdp} (made : Made binding) (now : U64)
    (request : IpSend U32 Unit) (out : Slice U8) :
    ∃ wrapped A, wrap binding now request out = ok (binding, wrapped) ∧
      SameIp binding.local.address binding.remote.address A ∧
      (Forwards binding request ∧ out.length = 8 + request.payload.val →
        Udp.Encodes { addrs := A }
          ⟨binding.local.port.val, binding.remote.port.val, octs (out.val.drop 8)⟩
          (octs wrapped.val)) ∧
      (¬ (Forwards binding request ∧ out.length = 8 + request.payload.val) → wrapped = out) := by
  by_cases long : 8 ≤ out.length
  · obtain ⟨header, payload, room, parts, wraps⟩ :=
      UdpEffect.wrap_long (binding := binding) (now := now) (request := request) long
    obtain ⟨-, wrote, written, A, writes, named, when, encodes, kept⟩ :=
      connected_send_rfc made request header payload
    have data : out.val.drop 8 = payload.val := parts ▸ List.drop_left' room
    have size : out.length = 8 + payload.length := by
      have := congrArg List.length parts
      rw [List.length_append] at this
      exact (this.symm.trans (congrArg (· + _) room))
    have wrote_when : wrote = true ↔
        Forwards binding request ∧ out.length = 8 + request.payload.val := by
      rw [when, size]
      simp [room]
    have written_length : written.length = 8 := by
      cases wrote with
      | false => rw [kept rfl, room]
      | true =>
        obtain ⟨-, -, -, _, layout, -⟩ := encodes rfl
        have := congrArg List.length layout
        rw [Udp.layout_eq, List.length_append, Udp.length_headerBytes, List.length_map,
          List.length_append, List.length_map] at this
        exact Nat.add_right_cancel this
    obtain ⟨wrapped, ran, value⟩ := wraps wrote written written_length writes
    refine ⟨wrapped, A, ran, named, fun asked => ?_, fun other => ?_⟩
    · rw [value, data]
      exact encodes (wrote_when.mpr asked)
    · obtain rfl : wrote = false := Bool.eq_false_iff.mpr fun is => other (wrote_when.mp is)
      exact Slice.ext _ _ (value.trans (by rw [kept rfl, parts]))
  · obtain ⟨-, _, _, A, -, named, -⟩ := connected_send_rfc made request out out
    exact ⟨out, A, UdpEffect.wrap_short (by omega), named, fun asked => by omega, fun _ => rfl⟩

end UdpLayerRfc
