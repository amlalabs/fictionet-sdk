import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Lemmas.Handshake.DeviceMms

/-! # The MSS a cookie <SYN,ACK> advertises, at the device MTU

`cookie_overflow` advertises the device MSS (`conn::device_mss` at the device
MTU `mtu`, capped at a 16-bit value): `advertisedOf route` with
`device_mss network mtu = route`. For a device MTU the host can be put on
(0, or 68 to 65535 octets) it is the device MSS itself, it is not zero, and
with the TCP header it fits MMS_R, the IPv4 device MMS
(`tcpDeviceMms .v4 mtu`, RFC 9293 §3.7.1), which is at least the IPv6 one.

* `advertised_val`: the advertised MSS is the device MSS.
* `advertised_device`: it is not zero and fits MMS_R.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (tcpDeviceMms)

set_option autoImplicit false

namespace TcpLayerCookieAdvertised

open TcpEffect.Cookie (advertisedOf)

/-- The advertised MSS is the device MSS. -/
theorem advertised_val (network : fictionet_proto_tcp.segment.Network) (mtu : U32) {route : U64}
    (h : conn.device_mss network mtu = ok route) :
    (advertisedOf route).val = (TcpEffect.deviceMss network mtu).val := by
  rw [TcpEffect.device_mss_eq] at h
  cases Library.ok_inj h
  have lt := TcpEffect.deviceMss_lt_65536 network mtu
  have hm : (core.num.U16.MAX).val = 65535 := rfl
  have hb : (2 : Nat) ^ UScalarTy.U16.numBits = 65536 := rfl
  simp only [advertisedOf, UScalar.cast_val_eq, core.cmp.impls.OrdU64.min_val,
    core.convert.num.FromU64U16.from_val_eq, hm, hb]
  omega

/-- At a device MTU of 0 or 68 to 65535 octets, the advertised MSS is not
zero and, with the 20-octet TCP header, fits MMS_R (`tcpDeviceMms .v4 mtu`). -/
theorem advertised_device (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (range : mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535)) {route : U64}
    (h : conn.device_mss network mtu = ok route) :
    (advertisedOf route).val + 20 ≤ tcpDeviceMms .v4 mtu.val ∧ advertisedOf route ≠ 0#u16 := by
  have hv := advertised_val network mtu h
  have add := TcpLayerDeviceMms.deviceMss_add_twenty network mtu
  have mtuLe : mtu.val ≤ 65555 := by
    rcases range with rfl | ⟨-, hi⟩
    · simp
    · omega
  have v6 := TcpProtoSpec.HostCalls.tcpDeviceMms_v6_le_v4 mtu.val mtuLe
  refine ⟨?_, ?_⟩
  · rw [hv]
    cases network <;> simp only [TcpLayerDeviceMms.nativeVersion] at add <;> omega
  · intro z
    have zv := congrArg UScalar.val z
    rw [hv, TcpEffect.deviceMss_val] at zv
    have z0 : (0#u16 : U16).val = 0 := rfl
    rw [z0] at zv
    unfold TcpEffect.deviceMssNat at zv
    rcases range with rfl | ⟨lo, hi⟩
    · cases network <;> simp at zv
    · have : mtu.val ≠ 0 := by omega
      cases network <;> simp only [this, ↓reduceIte] at zv <;> omega

/-- At a device MTU of 0 or 68 to 65535 octets the device MSS is positive. -/
theorem deviceMss_pos (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (range : mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535)) :
    0 < (TcpEffect.deviceMss network mtu).val := by
  rw [TcpEffect.deviceMss_val]
  unfold TcpEffect.deviceMssNat
  rcases range with rfl | ⟨lo, hi⟩
  · cases network <;> simp
  · have : mtu.val ≠ 0 := by omega
    cases network <;> simp only [this, ↓reduceIte] <;> omega

/-- At a device MTU of 0 or 68 to 65535 octets the device MSS with the TCP
header fits MMS_R, the IPv4 device MMS. -/
theorem deviceMss_add_twenty_le (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (range : mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535)) :
    (TcpEffect.deviceMss network mtu).val + 20 ≤ tcpDeviceMms .v4 mtu.val := by
  have add := TcpLayerDeviceMms.deviceMss_add_twenty network mtu
  have mtuLe : mtu.val ≤ 65555 := by
    rcases range with rfl | ⟨-, hi⟩
    · simp
    · omega
  have v6 := TcpProtoSpec.HostCalls.tcpDeviceMms_v6_le_v4 mtu.val mtuLe
  cases network <;> simp only [TcpLayerDeviceMms.nativeVersion] at add <;> omega

end TcpLayerCookieAdvertised
