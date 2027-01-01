import UdpLayer.Effect.Connected.Wrap
import UdpLayer.Top.Connected.Sends

/-! # The octets `ConnectedUdp` puts in front of a datagram, against `rfc/udp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_interface_datagrams
open fictionet_layer_udp.connected.ConnectedUdp.Insts.Fictionet_coreLayerLayerIpSendU32LeadingIpSendU32LeadingSendRefusal (wrap)

set_option autoImplicit false

namespace UdpLayerRfc

/-- `wrap` always returns, with the binding unchanged. When the binding forwards
`request` and `out` holds eight octets and then the IP options and the payload asked
for, it moves the options to the front, and what is behind them is an encoding of the
datagram with that payload from the local port to the remote port (RFC 768), its
checksum over the addresses of the outer IP header, with the last address of a source
route in the options as the destination. Otherwise it leaves `out` as it was. -/
theorem connected_wrap_rfc {binding : ConnectedUdp} (made : Made binding) (now : U64)
    (request : IpSend U32 fictionet_interface_datagrams.Leading) (out : Slice U8) :
    let count := request.options.len.val
    let options := (out.val.drop 8).take count
    ∃ wrapped A, wrap binding now request out = ok (binding, wrapped) ∧
      SameIp binding.local.address binding.remote.address A ∧
      (Forwards binding request ∧ count ≤ request.payload.val ∧ out.length = 8 + request.payload.val →
        wrapped.val.take count = options ∧
        Udp.Encodes { addrs := A, options := octs options }
          ⟨binding.local.port.val, binding.remote.port.val, octs (out.val.drop (count + 8))⟩
          (octs (wrapped.val.drop count))) ∧
      (¬ (Forwards binding request ∧ count ≤ request.payload.val ∧ out.length = 8 + request.payload.val) →
        wrapped = out) := by
  intro count options
  obtain ⟨_, _, ran⟩ := made
  obtain ⟨A, own⟩ := same_ip_of_pair (UdpEffect.new_to_run ran).outer.choose_spec
  by_cases asked : Forwards binding request ∧ count ≤ request.payload.val ∧ out.length = 8 + request.payload.val
  · obtain ⟨forwards, few, whole⟩ := asked
    obtain ⟨front, header, payload, isFront, room, parts, wraps⟩ :=
      UdpEffect.wrap_forwards (now := now) (out := out) forwards few whole
    have front_length : front.length = count := by
      simp only [Slice.length, isFront, List.length_take, List.length_drop] at whole ⊢; omega
    have data : out.val.drop (count + 8) = payload.val := by
      rw [← List.drop_drop, ← parts]; exact List.drop_left' room
    have size : count + payload.length = request.payload.val := by
      have := congrArg List.length parts
      simp only [List.length_append, List.length_drop, Slice.length] at this room whole ⊢
      omega
    obtain ⟨written, writes, eighth, encodes⟩ :=
      connected_encodes (payload := payload) own forwards room front_length (by rw [front_length]; exact size)
    obtain ⟨wrapped, wraps, value⟩ := wraps true written eighth writes
    rw [isFront] at encodes
    refine ⟨wrapped, A, wraps, own, fun _ => ?_, fun other => (other ⟨forwards, few, whole⟩).elim⟩
    rw [value, List.take_left' front_length, List.drop_left' front_length, data]
    exact ⟨isFront, encodes⟩
  · exact ⟨out, A, UdpEffect.wrap_kept asked, own, fun is => (asked is).elim, fun _ => rfl⟩

end UdpLayerRfc
