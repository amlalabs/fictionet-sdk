import TcpLayer.Effect.Conn.V6Device
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Tcp.EndsOf

/-! # The arrival evidence of a datagram, as the network it names

`tcpArrivalEvidence mtu b` is what the layer below states about a record `b` it
hands TCP: an IPv6 datagram comes from a link that carries IPv6 (RFC 8200
section 5). For a datagram whose address pair names `net` (`network_of`), the
evidence is `V6Device net mtu`: `v6Device_of_arrival` reads it one way,
`arrival_of_v6Device` the other. The ends a connection takes from the datagram
(`ends_of`) are on the same family (`v6Device_ends_of`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The network a datagram's address pair names is its endpoints' network. -/
private theorem net_eq_endpoints {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net)) :
    net = endpointsNetwork dg.endpoints := by
  have h := network_of_addresses dg addresses network
  rw [transport_network_eq, Result.ok.injEq] at h
  exact h.symm

/-- A record that meets TCP's arrival evidence, a datagram whose address pair names
`net`, is on a network the device carries. -/
theorem v6Device_of_arrival {mtu : U32} {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    (ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence mtu (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net)) :
    V6Device net mtu := by
  rw [net_eq_endpoints addresses network]
  simp only [TcpProtoSpec.HostCalls.tcpArrivalEvidence] at ev
  cases he : dg.endpoints with
  | V4 a b => trivial
  | V6 a b =>
    rw [he] at ev
    exact ev

/-- A datagram whose address pair names a network the device carries meets TCP's
arrival evidence. -/
theorem arrival_of_v6Device {mtu : U32} {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    (device : V6Device net mtu)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net)) :
    TcpProtoSpec.HostCalls.tcpArrivalEvidence mtu (.Upward (.Transport proto dg)) := by
  rw [net_eq_endpoints addresses network] at device
  simp only [TcpProtoSpec.HostCalls.tcpArrivalEvidence]
  cases he : dg.endpoints with
  | V4 a b => trivial
  | V6 a b =>
    rw [he] at device
    exact device

/-- The ends `ends_of` reads from a datagram of `net` are on a network the device
carries when `net` is. -/
theorem v6Device_ends_of {mtu : U32} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {ends : fictionet_layer_tcp.conn.Ends}
    (he : ends_of net sp dp = ok ends) (device : V6Device net mtu) :
    V6Device ends.network mtu := by
  rw [ends_of_eq] at he
  cases net with
  | V4 a b =>
    obtain rfl := Result.ok_injective he
    trivial
  | V6 a b =>
    obtain rfl := Result.ok_injective he
    exact device

end TcpEffect
