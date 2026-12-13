import RfcFormTcpReading
import TcpLayer.Effect.Conn.DeviceMss

/-! # The device MMS bounds

`tcpDeviceMms v mtu` is what the device of IP MTU `mtu` carries for IP version
`v`, TCP header included (`RfcFormTcpReading`). It is at least the 20-octet TCP
header, at most the network's largest segment, and it is the MSS TCP offers on
that device plus 20 (`TcpEffect.deviceMss`). -/

open Aeneas Aeneas.Std
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerDeviceMms

theorem ge_twenty (v : IpVersion) (mtu : Nat) : 20 ≤ tcpDeviceMms v mtu := by
  unfold tcpDeviceMms; split <;> cases v <;> simp <;> omega

theorem v4_le (mtu : Nat) : tcpDeviceMms .v4 mtu ≤ 65515 := by
  unfold tcpDeviceMms; split <;> simp <;> omega

theorem v6_le (mtu : Nat) : tcpDeviceMms .v6 mtu ≤ 65535 := by
  unfold tcpDeviceMms; split <;> simp <;> omega

/-- The IPv6 value is at most the IPv4 one up to an MTU of 65555. -/
theorem v6_le_v4 (mtu : Nat) (small : mtu ≤ 65555) : tcpDeviceMms .v6 mtu ≤ tcpDeviceMms .v4 mtu := by
  unfold tcpDeviceMms; split <;> simp <;> omega

theorem le_maxSegmentLen (net : Network) (mtu : Nat) :
    tcpDeviceMms .v4 mtu ≤ maxSegmentLen net := by
  have := v4_le mtu
  cases net <;> simp [maxSegmentLen] <;> omega

theorem version_le_maxSegmentLen (net : Network) (mtu : Nat) :
    tcpDeviceMms net.version mtu ≤ maxSegmentLen net := by
  cases net <;> simp [maxSegmentLen, Network.version] <;> unfold tcpDeviceMms <;> split <;> simp <;> omega

/-- The IP version of a native network. -/
def nativeVersion : fictionet_proto_tcp.segment.Network → IpVersion
  | .V4 _ _ => .v4
  | .V6 _ _ => .v6

/-- The MSS TCP offers on the device, plus the TCP header, is what the device
carries. -/
theorem deviceMss_add_twenty (n : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    (TcpEffect.deviceMss n mtu).val + 20 = tcpDeviceMms (nativeVersion n) mtu.val := by
  rw [TcpEffect.deviceMss_val]
  cases n <;> simp only [TcpEffect.deviceMssNat, tcpDeviceMms, nativeVersion] <;> split <;> omega

end TcpLayerDeviceMms
