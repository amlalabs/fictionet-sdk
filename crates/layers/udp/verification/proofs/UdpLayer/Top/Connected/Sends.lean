import UdpLayer.Lemmas.Connected.Encodes
import UdpLayer.Lemmas.Connected.Ends
import UdpLayer.Effect.Connected.New
import UdpLayer.Top.Connected.Made

/-! # What `ConnectedUdp` sends, against `rfc/udp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_core.layer

set_option autoImplicit false

namespace UdpLayerRfc

/-- What `header_for` answers: it admits what the binding forwards, and asks IP
for a datagram eight octets longer between the two UDP endpoints. It refuses
everything else. -/
def Admits (binding : ConnectedUdp) (request : IpSend U32 fictionet_interface_datagrams.Leading) :
    Sending (IpSend U32 fictionet_interface_datagrams.Leading) SendRefusal → Prop
  | .Now asked => Forwards binding request ∧ asked.len.val = 8 ∧ asked.least = 0#usize ∧
      ∃ octets : U32, octets.val = request.payload.val + 8 ∧
        asked.requested = carried binding request octets
  | .Later => False
  | .Never _ => ¬ Forwards binding request

/-- `header_for` and `write_header` always answer. `write_header` writes when
the binding forwards the request and the slices are the UDP header's eight
octets, and the IP options and the payload asked for. What it writes and the
payload behind it are then an encoding of the datagram from the local port to
the remote port (RFC 768), its checksum over the addresses of the outer IP
header, with the last address of a source route in the options as the
destination. Otherwise it writes nothing. -/
theorem connected_send_rfc {binding : ConnectedUdp} (made : Made binding)
    (request : IpSend U32 fictionet_interface_datagrams.Leading) (options header payload : Slice U8) :
    (∃ answer, ConnectedUdp.header_for binding request = ok answer ∧
      Admits binding request answer) ∧
    ∃ wrote written A, ConnectedUdp.write_header binding request options header payload =
        ok (wrote, written) ∧
      SameIp binding.local.address binding.remote.address A ∧
      (wrote = true ↔ Forwards binding request ∧ header.length = 8 ∧ options.length = request.options.len.val ∧
        options.length + payload.length = request.payload.val) ∧
      (wrote = true → Udp.Encodes { addrs := A, options := octs options.val }
        ⟨binding.local.port.val, binding.remote.port.val, octs payload.val⟩
        (octs (written.val ++ payload.val))) ∧
      (wrote = false → written = header) := by
  obtain ⟨limit, new, ran⟩ := made
  obtain ⟨_, outer⟩ := (UdpEffect.new_to_run ran).outer
  obtain ⟨A, own⟩ := same_ip_of_pair outer
  constructor
  · obtain ⟨answer, answers, run⟩ := UdpEffect.header_for_effect binding request
    refine ⟨answer, answers, ?_⟩
    cases run with
    | admitted forwards longer =>
      exact ⟨forwards, UdpLayerSend.header_val, rfl, _, longer, rfl⟩
    | refused not_forwarded => exact not_forwarded
  · by_cases writes : Forwards binding request ∧ header.length = 8 ∧ options.length = request.options.len.val ∧
        options.length + payload.length = request.payload.val
    · obtain ⟨written, wrote, -, encodes⟩ := connected_encodes own writes.1 writes.2.1 writes.2.2.1 writes.2.2.2
      exact ⟨true, written, A, wrote, own, iff_of_true rfl writes, fun _ => encodes, by simp⟩
    · exact ⟨false, header, A, UdpEffect.write_header_kept writes, own, by simp [writes],
        by simp, fun _ => rfl⟩

end UdpLayerRfc
