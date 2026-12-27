import IpLayer.Step.DropTo
import IpLayer.Effect.Constants

/-! # The owed IPv6 messages after a reconfiguration

`Host::revalidate_owed` keeps the owed IPv6 frames `revalidate_frame6` keeps, and those are the ones
`rfc/ip` keeps (`Whole.Revalidated6`, `revalidated6_filterMap`): an IPv4 frame stays, an IPv6 one
from a source IP still holds (`sourceHeld6_iff`) goes to the first hop of its path, and any other
is dropped. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

private theorem ite_yes {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_no {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

theorem zeros16 : List.replicate 16 (0 : UInt8) = natBytes 16 0 := by decide

theorem mldv2_routers_bytes :
    ([255, 2] : List UInt8) ++ List.replicate 13 0 ++ [22] = natBytes 16 mld.ALL_MLDV2_ROUTERS.val := by
  rw [IpEffect.mld_ALL_MLDV2_ROUTERS_eq]
  decide

/-- The source IP may still send from, read on the octets: the native test of
`Host::revalidated_owed_hop` is `rfc/ip`'s `SourceHeld6`. -/
theorem sourceHeld6_iff (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (b : List UInt8) (h40 : 40 ≤ b.length) :
    Whole.SourceHeld6 (hostOf c e4 e6 g4 g6) b ↔
      (((⟨BitVec.ofNat 128 (v6Src b)⟩ : U128) = 0#u128 ∧
          (⟨BitVec.ofNat 128 (v6Dst b)⟩ : U128) = mld.ALL_MLDV2_ROUTERS) ∨
        e6.held.any (fun address => decide (address.address = ⟨BitVec.ofNat 128 (v6Src b)⟩)) = true) := by
  set src : U128 := ⟨BitVec.ofNat 128 (v6Src b)⟩
  set dst : U128 := ⟨BitVec.ofNat 128 (v6Dst b)⟩
  have hsv : src.val = v6Src b := by
    change (BitVec.ofNat 128 (v6Src b)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (beNat_lt _ 8 16)
  have hdv : dst.val = v6Dst b := by
    change (BitVec.ofNat 128 (v6Dst b)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (beNat_lt _ 24 16)
  have hs : source6 b = natBytes 16 src.val := by rw [IpLayerV6.source6_eq b h40, hsv]
  have hd : destination6 b = natBytes 16 dst.val := by rw [IpLayerV6.destination6_eq b h40, hdv]
  have lt : ∀ x : U128, x.val < 2 ^ 128 := fun x => by have := x.hBounds; simpa using this
  unfold Whole.SourceHeld6
  rw [hostOf_own6, hs, hd, zeros16, mldv2_routers_bytes]
  have hany : (e6.held.any fun e => natBytes 16 src.val == natBytes 16 e.address.val) =
      e6.held.any (fun address => decide (address.address = src)) := by
    congr 1
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; exact (UScalar.eq_of_val_eq (natBytes16_inj _ _ (lt _) (lt _) h)).symm
    · intro h; rw [h]
  rw [hany]
  have h0 : natBytes 16 src.val = natBytes 16 0 ↔ src = 0#u128 := by
    constructor
    · intro h; exact UScalar.eq_of_val_eq (natBytes16_inj _ _ (lt _) (by norm_num) h)
    · intro h; rw [h]; rfl
  have hm : natBytes 16 dst.val = natBytes 16 mld.ALL_MLDV2_ROUTERS.val ↔ dst = mld.ALL_MLDV2_ROUTERS := by
    constructor
    · intro h; exact UScalar.eq_of_val_eq (natBytes16_inj _ _ (lt _) (lt _) h)
    · intro h; rw [h]
  constructor
  · rintro (h | ⟨ha, hb⟩)
    · exact Or.inr h
    · exact Or.inl ⟨h0.mp ha, hm.mp hb⟩
  · rintro (⟨ha, hb⟩ | h)
    · exact Or.inr ⟨h0.mpr ha, hm.mpr hb⟩
    · exact Or.inl h

/-- One owed frame, revalidated as `Host::revalidated_owed_hop` does (`revalidate_frame6`), is
revalidated as `rfc/ip` says (`Whole.Revalidated6`): an IPv4 frame stays, an IPv6 one from a
source IP still holds goes to the first hop of its path, any other is dropped. -/
theorem revalidated6_cons (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    (f : StackBoundary.Frame) {rest rest' : List StackBoundary.Frame}
    (tail : Whole.Revalidated6 (hostOf c e4 e6 g4 g6) st rest rest') :
    Whole.Revalidated6 (hostOf c e4 e6 g4 g6) st (f :: rest)
      ((revalidate_frame6 c.gateway6 e6 f).toList ++ rest') := by
  by_cases family : f.nextHop.length = 4
  · simp only [revalidate_frame6, family, ↓reduceIte, Option.toList_some, List.singleton_append]
    exact .keep4 family tail
  · by_cases ipv6 : 40 ≤ f.bytes.length ∧ v6Version f.bytes = 6
    · set src : U128 := ⟨BitVec.ofNat 128 (v6Src f.bytes)⟩
      set dst : U128 := ⟨BitVec.ofNat 128 (v6Dst f.bytes)⟩
      have hdv : dst.val = v6Dst f.bytes := by
        change (BitVec.ofNat 128 (v6Dst f.bytes)).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (beNat_lt _ 24 16)
      have key : Whole.key6 f.bytes =
          ⟨true, source6 f.bytes, natBytes 16 dst.val, trafficClass6 f.bytes⟩ := by
        unfold Whole.key6
        rw [IpLayerV6.destination6_eq _ ipv6.1, hdv]
      have held := sourceHeld6_iff c e4 e6 g4 g6 f.bytes ipv6.1
      have route := firstHop6_of_hop6 c e4 e6 g4 g6 redir st hp (source6 f.bytes) dst (trafficClass6 f.bytes)
      by_cases hc : (src = 0#u128 ∧ dst = mld.ALL_MLDV2_ROUTERS) ∨
          e6.held.any (fun address => decide (address.address = src)) = true
      · cases hh : hop6Of c.gateway6 e6 dst with
        | none =>
          have hr : revalidate_frame6 c.gateway6 e6 f = none := by
            simp only [revalidate_frame6, family, ipv6, and_self, ↓reduceIte]
            change (if (src = 0#u128 ∧ dst = mld.ALL_MLDV2_ROUTERS) ∨
              e6.held.any (fun address => decide (address.address = src)) = true then
              (hop6Of c.gateway6 e6 dst).map (fun hop => { f with nextHop := natBytes 16 hop.val })
              else none) = none
            rw [ite_yes hc, hh]; rfl
          rw [hr]
          refine .drop6 family (Or.inr (Or.inr ?_)) tail
          rw [hh] at route
          rw [key]
          exact route
        | some hop =>
          have hr : revalidate_frame6 c.gateway6 e6 f = some { f with nextHop := natBytes 16 hop.val } := by
            simp only [revalidate_frame6, family, ipv6, and_self, ↓reduceIte]
            change (if (src = 0#u128 ∧ dst = mld.ALL_MLDV2_ROUTERS) ∨
              e6.held.any (fun address => decide (address.address = src)) = true then
              (hop6Of c.gateway6 e6 dst).map (fun hop => { f with nextHop := natBytes 16 hop.val })
              else none) = _
            rw [ite_yes hc, hh]; rfl
          rw [hr]
          rw [hh] at route
          refine .keep6 family ipv6 (held.mpr hc) ?_ tail
          rw [key]
          exact route.1
      · have hr : revalidate_frame6 c.gateway6 e6 f = none := by
          simp only [revalidate_frame6, family, ipv6, and_self, ↓reduceIte]
          change (if (src = 0#u128 ∧ dst = mld.ALL_MLDV2_ROUTERS) ∨
            e6.held.any (fun address => decide (address.address = src)) = true then
            (hop6Of c.gateway6 e6 dst).map (fun hop => { f with nextHop := natBytes 16 hop.val })
            else none) = none
          rw [ite_no hc]
        rw [hr]
        exact .drop6 family (Or.inr (Or.inl (fun h => hc (held.mp h)))) tail
    · have hr : revalidate_frame6 c.gateway6 e6 f = none := by
        simp only [revalidate_frame6, family, ipv6, ↓reduceIte]
      rw [hr]
      exact .drop6 family (Or.inl ipv6) tail

/-- The owed frames `Host::revalidate_owed` keeps for IPv6 are those `rfc/ip` revalidates
(`Whole.Revalidated6`). -/
theorem revalidated6_filterMap (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st) :
    ∀ fs : List StackBoundary.Frame, Whole.Revalidated6 (hostOf c e4 e6 g4 g6) st fs
      (fs.filterMap (revalidate_frame6 c.gateway6 e6))
  | [] => .nil
  | f :: fs => by
    have h := revalidated6_cons c e4 e6 g4 g6 redir st hp f (revalidated6_filterMap c e4 e6 g4 g6 redir st hp fs)
    rw [List.filterMap_cons]
    cases hr : revalidate_frame6 c.gateway6 e6 f with
    | none => rw [hr] at h; simpa using h
    | some f' => rw [hr] at h; simpa using h

end IpLayerDropTo
