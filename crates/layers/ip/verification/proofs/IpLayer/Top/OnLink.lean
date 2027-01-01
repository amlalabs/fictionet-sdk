import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.HostAddresses

/-! # Which IPv4 packets go straight to their destination

`direct4_iff` says in the numbers of the addresses when a packet needs no router, and `hop4WithStatic_iff`
which router any other packet goes to when no Redirect changed its path. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- A packet goes straight to its destination between link-local addresses (RFC 3927 2.6.2), to an address of the
host itself from any source, to a broadcast address or a group, and to a network of the address it comes from
(RFC 1122 3.3.1.1). -/
theorem direct4_iff (c : Config) {e4 : List Cidr4} (sizes : ∀ e ∈ e4, e.«prefix».val ≤ 32) (src dst : U32) :
    direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true ↔
      src.val / 2 ^ 16 = 0xa9fe ∨ dst.val / 2 ^ 16 = 0xa9fe ∨ (∃ e ∈ e4, e.address.val = dst.val) ∨ dst.val = 0 ∨ dst.val = 2 ^ 32 -
          1 ∨
      dst.val / 2 ^ 28 = 14 ∨ (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = dst.val) ∨
      ∃ e ∈ e4, e.address.val = src.val ∧
        dst.val / 2 ^ (32 - e.«prefix».val) = e.address.val / 2 ^ (32 - e.«prefix».val) := by
  have value (x : U32) : be32 (natBytes 4 x.val) 0 = x.val :=
    (beNat_natBytes 4 x.val).trans (Nat.mod_eq_of_lt (u32_lt x))
  have near : (hostOf c e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 src.val) = true ∧
        sameNet4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true ↔
      ∃ e ∈ e4, e.address.val = src.val ∧
        dst.val / 2 ^ (32 - e.«prefix».val) = e.address.val / 2 ^ (32 - e.«prefix».val) := by
    have net (e : Cidr4) (mem : e ∈ e4) (same : e.address.val = src.val) :
        Nat.land dst.val (maskOf e.«prefix».val).toNat = Nat.land src.val (maskOf e.«prefix».val).toNat ↔
          dst.val / 2 ^ (32 - e.«prefix».val) = e.address.val / 2 ^ (32 - e.«prefix».val) := by
      rw [← same]
      refine Iff.trans ?_ (same_network4_iff dst.bv e.address.bv _ (sizes e mem))
      exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩
    simp only [local4_hostOf_iff, IsLocal4, sameNet4, hostOf_masks4, value, List.any_map, List.any_filter,
      List.any_eq_true, Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨-, e, mem, named, inside⟩
      have same := (natBytes4_inj _ _ (u32_lt _) (u32_lt _) named).symm
      exact ⟨e, mem, same, (net e mem same).mp inside⟩
    · rintro ⟨e, mem, same, inside⟩
      exact ⟨⟨e, mem, same⟩, e, mem, by rw [same], (net e mem same).mpr inside⟩
  have own : (hostOf c e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 dst.val) = true ↔ ∃ e ∈ e4, e.address.val = dst.val :=
    local4_hostOf_iff ..
  simp only [direct4, connected4, Bool.or_eq_true, Bool.and_eq_true, near, own, linkLocal4_natBytes, limited4_natBytes,
    multicast4_natBytes, broadcastTo4_hostOf_iff, IsBcast4, decide_eq_true_eq]
  norm_num
  grind

/-- A router that no packet is sent to: the limited broadcast address, that of the link-local network
(RFC 3927 2.6.2) or that of a network of the host. -/
theorem bcastHop4_iff (e4 : List Cidr4) (hop : U32) : bcastHop4 e4 hop = true ↔
    hop.val = 2 ^ 32 - 1 ∨ hop.val = 0xa9feffff ∨ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = hop.val := by
  simp [bcastHop4, bcast4, or_left_comm]

/-- With no Redirect, a packet that needs a router goes to that of the row chosen for it, or to the default
gateway when there is none, and never to a broadcast address. -/
theorem hop4WithStatic_iff (c : Config) (e4 : List Cidr4) (selected : Option U32) (src dst : U32) (tos : U8) (hop : U32) :
    hop4WithStatic c e4 none selected src dst tos = some hop ↔
      if direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then hop = dst
      else (selected = some hop ∨ selected = none ∧ c.gateway4 = hop ∧ hop ≠ 0#u32) ∧ bcastHop4 e4 hop = false := by
  have chosen : hop4WithStatic c e4 none selected src dst tos =
      if direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
      else match selected with
        | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
        | some gateway => gatewayHop4 e4 gateway := rfl
  rw [chosen]
  cases selected <;> grind [gatewayHop4]

end IpLayerTop
