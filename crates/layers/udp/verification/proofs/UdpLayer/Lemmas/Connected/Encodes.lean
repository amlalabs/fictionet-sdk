import UdpLayer.Effect.Connected.WriteHeader
import UdpLayer.Effect.ArrivesAt
import UdpLayer.Lemmas.Rfc.HeaderWritten
import UdpLayer.Record.Clause.Proto

/-! # The datagram `ConnectedUdp` writes around a payload -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_proto_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- The header `ConnectedUdp` writes and the payload behind it encode the datagram from its local port to its remote
port (RFC 768), sent with the IP options `options`. -/
theorem connected_encodes {binding : ConnectedUdp} {request : IpSend U32 Leading} {options header payload : Slice U8}
    {A : Udp.IpAddrs} (own : SameIp binding.local.address binding.remote.address A) (forwards : Forwards binding request)
    (room : header.length = 8) (counted : options.length = request.options.len.val)
    (whole : options.length + payload.length = request.payload.val) :
    ∃ written, ConnectedUdp.write_header binding request options header payload = ok (true, written) ∧
      written.length = 8 ∧
      Udp.Encodes { addrs := A, options := octs options.val }
        ⟨binding.local.port.val, binding.remote.port.val, octs payload.val⟩ (octs (written.val ++ payload.val)) := by
  have fits := forwards.fits
  obtain ⟨last, arrives, routed⟩ := UdpEffect.arrives_at_spec (options := options) (by scalar_tac) own
  obtain ⟨addresses, pair, named⟩ := udp_addresses_spec _ _ _ routed
  obtain ⟨written, writes, size, layout⟩ := header_written named binding.local.port binding.remote.port
    (header := header) (payload := payload) room (by omega)
  refine ⟨written, (UdpEffect.write_header_eq forwards room counted whole arrives pair).trans writes, size, ?_⟩
  rw [layout]
  exact UdpClause.encodes_layout (by scalar_tac) (by scalar_tac) (by simp only [List.length_map]; scalar_tac)

end UdpLayerRfc
