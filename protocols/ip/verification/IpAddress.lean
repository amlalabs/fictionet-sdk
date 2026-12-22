import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv6Walk.Constants

/-! # The forms of an address (RFC 1122 3.2.1.3 and 3.3.6, RFC 4291 2.7.1)

Each function of `address` decides exactly the spec's predicate on the same
address: the IPv4 address classes and special forms (`v4IsMulticast`,
`v4IsLimitedBroadcast`, `v4IsLoopback`, `v4IsClassE`, `v4IsThisNetwork`,
`v4IsZeroBroadcast`), read from the 32 bits of the address, and the IPv6
All-Nodes addresses (`v6IsAllNodes`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace IpAddress

theorem eq_iff (x y : U32) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem shr (a i : U32) (k : Nat) (h : i.val = a.val >>> k) : i.val = a.val / 2 ^ k := by
  rw [h, Nat.shiftRight_eq_div_pow]

/-- RFC 1122 3.2.1.3: Class D, the multicast addresses. -/
theorem multicast4_rfc (a : U32) :
    address.is_multicast4 a ⦃ b => (b = true ↔ v4IsMulticast a.bv) ⦄ := by
  unfold address.is_multicast4
  step as ⟨i, hi, _⟩
  rw [decide_eq_true_iff]
  have := shr a i 28 hi
  have ha : a.bv.toNat = a.val := rfl
  unfold v4IsMulticast
  rw [ha, ← this]
  rw [eq_iff, show (14#u32 : U32).val = 14 by simp]

/-- RFC 1122 3.2.1.3 (c): the limited broadcast `{ -1, -1 }`. -/
theorem limited_broadcast4_rfc (a : U32) :
    address.is_limited_broadcast4 a ⦃ b => (b = true ↔ v4IsLimitedBroadcast a.bv) ⦄ := by
  unfold address.is_limited_broadcast4
  rw [WP.spec_ok, decide_eq_true_iff]
  have ha : a.bv.toNat = a.val := rfl
  unfold v4IsLimitedBroadcast
  rw [ha]
  rw [eq_iff, show (core.num.U32.MAX : U32).val = 2 ^ 32 - 1 by rfl]

/-- RFC 1122 3.2.1.3 (g): the loopback addresses `{ 127, <any> }`. -/
theorem loopback4_rfc (a : U32) :
    address.is_loopback4 a ⦃ b => (b = true ↔ v4IsLoopback a.bv) ⦄ := by
  unfold address.is_loopback4
  step as ⟨i, hi, _⟩
  rw [decide_eq_true_iff]
  have := shr a i 24 hi
  have ha : a.bv.toNat = a.val := rfl
  unfold v4IsLoopback
  rw [ha, ← this]
  rw [eq_iff, show (127#u32 : U32).val = 127 by simp]

/-- RFC 1122 3.2.1.3: Class E, without the limited broadcast. -/
theorem class_e4_rfc (a : U32) :
    address.is_class_e4 a ⦃ b => (b = true ↔ v4IsClassE a.bv) ⦄ := by
  unfold address.is_class_e4
  step as ⟨i, hi, _⟩
  have := shr a i 28 hi
  have ha : a.bv.toNat = a.val := rfl
  unfold v4IsClassE v4IsLimitedBroadcast
  rw [ha, ← this, Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq,
    eq_iff i, show (15#u32 : U32).val = 15 by simp]
  have : a = core.num.U32.MAX ↔ a.val = 2 ^ 32 - 1 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [h]; rfl
  rw [this]

/-- RFC 1122 3.2.1.3 (a), (b): "this network", `{ 0, <any> }`. -/
theorem this_network4_rfc (a : U32) :
    address.is_this_network4 a ⦃ b => (b = true ↔ v4IsThisNetwork a.bv) ⦄ := by
  unfold address.is_this_network4
  step as ⟨i, hi, _⟩
  rw [decide_eq_true_iff]
  have := shr a i 24 hi
  have ha : a.bv.toNat = a.val := rfl
  unfold v4IsThisNetwork
  rw [ha, ← this]
  rw [eq_iff, show (0#u32 : U32).val = 0 by simp]

/-- RFC 1122 3.3.6: the broadcast `0.0.0.0` of hosts "substituting 0 for -1". -/
theorem zero_broadcast4_rfc (a : U32) :
    address.is_zero_broadcast4 a ⦃ b => (b = true ↔ v4IsZeroBroadcast a.bv) ⦄ := by
  unfold address.is_zero_broadcast4
  rw [WP.spec_ok, decide_eq_true_iff]
  have ha : a.bv.toNat = a.val := rfl
  unfold v4IsZeroBroadcast
  rw [ha]
  rw [eq_iff, show (0#u32 : U32).val = 0 by simp]

/-- RFC 4291 2.7.1: the All-Nodes addresses `ff01::1` and `ff02::1`. -/
theorem all_nodes6_rfc (a : U128) :
    address.is_all_nodes6 a ⦃ b => (b = true ↔ v6IsAllNodes a.val) ⦄ := by
  unfold address.is_all_nodes6
  rw [WP.spec_ok, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  unfold v6IsAllNodes
  have e1 : a = address.ALL_NODES_INTERFACE ↔ a.val = 0xff01 * 2 ^ 112 + 1 := by
    constructor
    · intro h; rw [h, ProtoIp.address_ALL_NODES_INTERFACE_eq]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [h, ProtoIp.address_ALL_NODES_INTERFACE_eq]; rfl
  have e2 : a = address.ALL_NODES_LINK ↔ a.val = 0xff02 * 2 ^ 112 + 1 := by
    constructor
    · intro h; rw [h, ProtoIp.address_ALL_NODES_LINK_eq]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [h, ProtoIp.address_ALL_NODES_LINK_eq]; rfl
  rw [e1, e2]

end IpAddress
