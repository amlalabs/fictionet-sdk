import UdpLayer.Effect.Connected.WriteHeader
import UdpLayer.Lemmas.Rfc.Prepare

/-! # The datagram `ConnectedUdp` writes around a payload -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_proto_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- The header `ConnectedUdp` writes and the payload behind it encode the
datagram from its local port to its remote port (RFC 768). -/
theorem connected_encodes {binding : ConnectedUdp} {request : IpSend U32 Unit}
    {header payload : Slice U8} {addresses : datagram.Addresses} (A : Udp.IpAddrs)
    (forwards : Forwards binding request)
    (room : header.length = 8) (whole : payload.length = request.payload.val)
    (pair : udp_addresses binding.local.address binding.remote.address = ok (some addresses))
    (named : same addresses A) :
    ∃ written, ConnectedUdp.write_header binding request header payload = ok (true, written) ∧
      Udp.Encodes { addrs := A }
        ⟨binding.local.port.val, binding.remote.port.val, octs payload.val⟩
        (octs (written.val ++ payload.val)) := by
  have fits := forwards.fits
  obtain ⟨packet, parts⟩ : ∃ packet : Slice U8, packet.val = header.val ++ payload.val :=
    ⟨.from _ (by rw [List.length_append]; scalar_tac), Slice.from_val ..⟩
  have data : packet.val.drop Udp.headerLen = payload.val := parts ▸ List.drop_left' room
  obtain ⟨out⟩ := UdpDatagram.write_out addresses { addrs := A }
    (by rw [checksumAddrs_eq]; exact named) binding.local.port binding.remote.port .Computed
    (by simp) packet
  obtain ⟨written, writes, -, joined⟩ :=
    ProtoUdpEffect.write_header_of_write room parts out.call
  have wrote : out.wrote = true := out.iff.mpr (by
    have size := congrArg List.length parts
    rw [List.length_append] at size
    rw [data]
    simp only [Udp.Datagram.Fits, Udp.headerLen, Udp.maxLength, List.length_map]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac)
  have encodes := out.encodes wrote
  rw [data, joined] at encodes
  refine ⟨written, ?_, encodes⟩
  rw [UdpEffect.write_header_eq forwards room whole pair, writes, wrote]

end UdpLayerRfc
