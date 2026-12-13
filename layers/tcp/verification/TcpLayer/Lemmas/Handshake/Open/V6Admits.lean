import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Conn.V6Device

/-! # An admitted active OPEN runs on a network the device carries

`tcpAdmits` admits an active OPEN of an IPv6 connection only on a device that carries
IPv6 (RFC 8200 section 5), so the network `network_of` makes of its addresses is one
the device carries (`v6Device_of_admits`). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpen

theorem v6Device_of_admits {mtu : U32} {row : Usize} {la ra : fictionet_core.addresses.Address}
    {lp rp : U16} {data : Slice U8} {net : fictionet_proto_tcp.segment.Network}
    (admits : TcpProtoSpec.HostCalls.tcpAdmits mtu (.OpenActive row la lp ra rp, data))
    (hnet : fictionet_layer_tcp.network_of la ra = ok (some net)) :
    TcpEffect.V6Device net mtu := by
  cases la <;> cases ra <;>
    simp [TcpEffect.network_of_eq, lift, bind_ok] at hnet <;> subst hnet
  · trivial
  · exact admits

end TcpLayerTopHandshakeOpen
