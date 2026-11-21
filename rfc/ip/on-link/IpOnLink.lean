import IpPadding
import LinkWireFormat

/-!
# IP over Ethernet: what IP receives is what the link delivers (RFC 894, RFC 2464)

rfc/link sends an IPv4 datagram in a type frame of EtherType 0x0800, zero
padded to the minimum frame size (`Link.Eth.Ipv4Encodes`, RFC 894), and its
receiver hands the client the frame's data with the pad, "which only the
client protocol can tell apart" (`Link.Eth.decode_of_encodes`). rfc/ip's
receivers (`Ipv4ReceiverContract`) take the link payload with its padding
and read only up to Total Length.

`ipv4_over_ethernet`: for every frame rfc/link encodes around a datagram that
rfc/ip encodes, the link decoder delivers EtherType 0x0800 data that every
IPv4 receiver meeting the contract accepts as the datagram encoded, and must
reject exactly when it must reject the datagram itself.

`ipv6_over_ethernet`: the same for IPv6 (RFC 2464 3, EtherType 0x86DD, "and
possibly padding octets to meet the minimum frame size"): every frame
rfc/link encodes around a packet that rfc/ip encodes is delivered as 0x86DD
data that every IPv6 receiver meeting the contract accepts as that packet.
-/

namespace FictionetSpec.Ip
namespace Witness

theorem ipv4_over_ethernet {dst src : Link.Eth.Mac} {tag : Option Link.Eth.Tci}
    {datagram w : Bytes} {d : Ipv4Datagram}
    (link : Link.Eth.Ipv4Encodes dst src tag datagram w) (ip : Ipv4Encodes d datagram)
    {dec : Bytes → Except Ipv4Error Ipv4Datagram} (c : Ipv4ReceiverContract dec) :
    ∃ f data, Link.Eth.decode w = .ok f ∧ f.client = some (Link.Eth.etherTypeIPv4, data) ∧
      (Ipv4MustReject data ↔ Ipv4MustReject datagram) ∧
      (¬ Ipv4MustReject datagram → dec data = .ok d) := by
  obtain ⟨-, encodes, -⟩ := link
  obtain ⟨pad, -, decoded⟩ := Link.Eth.decode_of_encodes encodes
  refine ⟨_, datagram ++ pad, decoded, Link.Eth.Frame.client_typed rfl, ?_⟩
  exact ipv4_encode_decode_pad c ip pad

/-- The link payload the IPv4 receiver gets from a frame rfc/link encodes is
the datagram followed by octets of zero (RFC 894: "padded (with octets of
zero)"). -/
theorem ipv4_link_payload {dst src : Link.Eth.Mac} {tag : Option Link.Eth.Tci}
    {datagram w : Bytes} (link : Link.Eth.Ipv4Encodes dst src tag datagram w) :
    ∃ f pad, Link.Eth.decode w = .ok f ∧
      f.client = some (Link.Eth.etherTypeIPv4, datagram ++ pad) ∧ ∀ x ∈ pad, x = 0 := by
  obtain ⟨-, encodes, zeroPad, rest, zero⟩ := link
  obtain ⟨pad, layout, decoded⟩ := Link.Eth.decode_of_encodes encodes
  refine ⟨_, pad, decoded, Link.Eth.Frame.client_typed rfl, ?_⟩
  have same : pad = zeroPad := by
    have := layout.symm.trans zero
    simpa using this
  subst same
  exact rest

theorem ipv6_over_ethernet {linkMtu : Nat} {dst : Link.Nd.Ip6} {packet w : Bytes}
    {r : Link.Eth.Request} {cfg : Ipv6Config} {p : Ipv6Packet}
    (link : Link.Nd.Ipv6Encodes linkMtu dst packet r w) (ip : Ipv6Encodes cfg p packet)
    {dec : Bytes → Except Ipv6Error Ipv6Packet} (c : Ipv6ReceiverContract cfg dec) :
    ∃ f data, Link.Eth.decode w = .ok f ∧ f.client = some (Link.Eth.etherTypeIPv6, data) ∧
      dec data = .ok p := by
  obtain ⟨-, -, body, -, encodes⟩ := link
  obtain ⟨pad, -, decoded⟩ := Link.Eth.decode_of_encodes encodes
  refine ⟨_, packet ++ pad, decoded, Link.Eth.Frame.client_typed ?_,
    ipv6_encode_decode_pad c ip pad⟩
  simp [Link.Eth.received, body]

end Witness
end FictionetSpec.Ip
