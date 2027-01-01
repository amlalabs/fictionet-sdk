import UdpLayer.Lemmas.Rfc.Prepare

/-! # The header written in front of a datagram's data -/

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- `datagram::write_header` writes the eight octets in front of `payload` that make the two together the datagram's
layout (RFC 768), with its checksum computed. -/
theorem header_written {addresses : datagram.Addresses} {A : Udp.IpAddrs} (named : same addresses A) (source dest : U16)
    {header payload : Slice U8} (room : header.length = 8) (fits : 8 + payload.length ≤ 65535) :
    ∃ written, datagram.write_header addresses source dest .Computed header payload = ok (true, written) ∧
      written.length = 8 ∧
      octs (written.val ++ payload.val) = Udp.layout ⟨source.val, dest.val, octs payload.val⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A (Udp.layout ⟨source.val, dest.val, octs payload.val⟩ 0))) := by
  obtain ⟨packet, parts⟩ : ∃ packet : Slice U8, packet.val = header.val ++ payload.val :=
    ⟨.from _ (by rw [List.length_append]; scalar_tac), Slice.from_val ..⟩
  have data : packet.val.drop Udp.headerLen = payload.val := parts ▸ List.drop_left' room
  obtain ⟨out⟩ := UdpDatagram.write_out addresses { addrs := A } (by rw [checksumAddrs_eq]; exact named) source dest
    .Computed (by simp) packet
  obtain ⟨written, writes, size, joined⟩ := ProtoUdpEffect.write_header_of_write room parts out.call
  have wrote : out.wrote = true := out.iff.mpr (by
    have size := congrArg List.length parts
    rw [List.length_append] at size
    rw [data]
    simp only [Udp.Datagram.Fits, Udp.headerLen, Udp.maxLength, List.length_map]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac)
  obtain ⟨-, -, -, checksum, is, computed | ⟨-, omitted⟩⟩ := out.encodes wrote
  · rw [data, joined] at is
    rw [computed, data, checksumAddrs_eq] at is
    exact ⟨written, wrote ▸ writes, size, is⟩
  · revert omitted
    cases A <;> simp [Udp.MayOmitChecksum, Udp.noTunnelPorts, Udp.TunnelPorts.modeAt, Udp.IpAddrs.isV6]

end UdpLayerRfc
