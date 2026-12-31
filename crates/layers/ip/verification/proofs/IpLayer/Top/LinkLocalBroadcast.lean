import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! # The broadcast address of the Link-Local prefix, for IP's users

`rfc/ip`'s test of an address for 169.254.255.255 (RFC 3927 2.6.2) and the native constant say the same. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

theorem link_local_broadcast_iff {a : U32} : linkLocalBroadcast4 (natBytes 4 a.val) = true ↔ a = LINK_LOCAL_BROADCAST := by
  rw [IpLayerV4.linkLocalBroadcast4_natBytes, IpEffect.link_local_broadcast_eq]
  exact ⟨fun is => UScalar.eq_of_val_eq is, fun is => is ▸ rfl⟩

theorem link_local_broadcast_octets {octets : Std.Array U8 4#usize} :
    linkLocalBroadcast4 (IpLayerWire.wire octets.val) = true ↔ core.num.U32.from_be_bytes octets = LINK_LOCAL_BROADCAST := by
  rw [← IpLayerWire.u32_from_be_bytes_wire, link_local_broadcast_iff]

end IpLayerTop
