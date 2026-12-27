import RfcFormTcpReading
import TcpLayer.Effect.Conn.DeviceMss

/-! # A connection's network on the device TCP was put on

`V6Device network mtu`: an IPv4 network runs on any device; an IPv6 network on
one that carries IPv6 (`tcpV6Device`: IP MTU 0, TCP standalone, or at least the
1280 octets RFC 8200 section 5 asks of every link). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpEffect

/-- The device of IP MTU `mtu` carries `network`: always for IPv4, for IPv6 only
with an MTU of 0 or at least 1280 octets (RFC 8200 section 5). -/
def V6Device (network : fictionet_proto_tcp.segment.Network) (mtu : U32) : Prop :=
  match network with
  | .V4 _ _ => True
  | .V6 _ _ => TcpProtoSpec.HostCalls.tcpV6Device mtu

/-- A device that carries IPv6 has an IP MTU of 0 or at least 72 octets. -/
theorem tcpV6Device_ge_72 {mtu : U32} (h : TcpProtoSpec.HostCalls.tcpV6Device mtu) :
    mtu = 0#u32 ∨ 72 ≤ mtu.val := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

end TcpEffect
