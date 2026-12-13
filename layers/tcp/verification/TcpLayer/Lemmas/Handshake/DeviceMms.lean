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
  unfold tcpDeviceMms; split <;> cases v <;> simp

theorem v4_le (mtu : Nat) : tcpDeviceMms .v4 mtu ≤ 65515 := by
  unfold tcpDeviceMms; split <;> simp

theorem v6_le (mtu : Nat) : tcpDeviceMms .v6 mtu ≤ 65535 := by
  unfold tcpDeviceMms; split <;> simp

/-- The IPv6 value is at most the IPv4 one up to an MTU of 65555. -/
theorem v6_le_v4 (mtu : Nat) (small : mtu ≤ 65555) : tcpDeviceMms .v6 mtu ≤ tcpDeviceMms .v4 mtu := by
  unfold tcpDeviceMms; split <;> simp; omega

theorem le_maxSegmentLen (net : Network) (mtu : Nat) :
    tcpDeviceMms .v4 mtu ≤ maxSegmentLen net := by
  have := v4_le mtu
  cases net <;> simp [maxSegmentLen] <;> omega

theorem version_le_maxSegmentLen (net : Network) (mtu : Nat) :
    tcpDeviceMms net.version mtu ≤ maxSegmentLen net := by
  cases net <;> simp [maxSegmentLen, Network.version] <;> unfold tcpDeviceMms <;> split <;> simp

/-- The configuration's MMS_R and MMS_S at OPEN lie between the TCP header
and the network's largest segment (the bounds `ValidTrace` reads). -/
theorem config_bounds (receiveBytes : Usize) (mtu : U32) (key : Std.Array U8 32#usize)
    (net : Network) :
    fixedHeaderLen ≤ (tcpLocalConfigOf receiveBytes mtu key).mmsR ∧
    (tcpLocalConfigOf receiveBytes mtu key).mmsR ≤ maxSegmentLen net ∧
    fixedHeaderLen ≤ ((tcpLocalConfigOf receiveBytes mtu key).pathVersion net.version).initialPathLimit ∧
    ((tcpLocalConfigOf receiveBytes mtu key).pathVersion net.version).initialPathLimit ≤
      maxSegmentLen net := by
  refine ⟨ge_twenty .v4 mtu.val, le_maxSegmentLen net mtu.val, ?_, ?_⟩ <;>
    cases net <;> simp only [LocalConfig.pathVersion, Network.version, tcpLocalConfigOf]
  · exact ge_twenty _ _
  · exact ge_twenty _ _
  · exact version_le_maxSegmentLen (.ipv4 _ _) _
  · exact version_le_maxSegmentLen (.ipv6 _ _) _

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
