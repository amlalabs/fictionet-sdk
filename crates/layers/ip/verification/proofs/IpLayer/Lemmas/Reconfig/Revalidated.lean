import IpLayer.Lemmas.Queue.EachOwed
import IpLayer.Step.DropTo
import IpLayer.Effect.Constants

/-! # The owed IPv6 messages after a reconfiguration

`Host::revalidate_owed` keeps the owed IPv6 frames `revalidate_frame6` keeps, and those are the ones
`rfc/ip` keeps (`Whole.Revalidated6`, `revalidated6_owed`): an IPv4 frame stays, an IPv6 one
from a source IP still holds (`sourceHeld6_iff`) goes to the first hop of its path, and any other
is dropped. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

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

/-- What the IPv6 check makes of a packet: it goes when the host still holds its source. The rest of a datagram that has `begun` to
leave keeps its hop, and any other goes to the first hop of its path. -/
theorem revalidate_frame6_six (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {f : StackBoundary.Frame} (family : f.nextHop.length ≠ 4) (ipv6 : 40 ≤ f.bytes.length ∧ v6Version f.bytes = 6) :
    ∃ dst : U128, Whole.key6 f.bytes = ⟨true, source6 f.bytes, natBytes 16 dst.val, trafficClass6 f.bytes⟩ ∧ ∀ begun,
      (Whole.SourceHeld6 (hostOf c e4 e6 g4 g6) f.bytes → revalidate_frame6 c.gateway6 e6 begun f =
        if begun then some f else (hop6Of c.gateway6 e6 dst).map fun hop => { f with nextHop := natBytes 16 hop.val }) ∧
      (¬ Whole.SourceHeld6 (hostOf c e4 e6 g4 g6) f.bytes → revalidate_frame6 c.gateway6 e6 begun f = none) := by
  refine ⟨⟨BitVec.ofNat 128 (v6Dst f.bytes)⟩, ?_, fun begun => ?_⟩
  · have value : (⟨BitVec.ofNat 128 (v6Dst f.bytes)⟩ : U128).val = v6Dst f.bytes :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (beNat_lt _ 24 16))
    rw [Whole.key6, IpLayerV6.destination6_eq _ ipv6.1, value]
  · rw [sourceHeld6_iff c e4 e6 g4 g6 f.bytes ipv6.1]
    simp only [revalidate_frame6, family, ipv6, and_self, ↓reduceIte]
    exact ⟨fun held => ite_eq_left held, fun gone => ite_eq_right gone⟩

/-- The owed frames `Host::revalidate_owed` keeps for IPv6 are those `rfc/ip` revalidates (`Whole.Revalidated6`): an IPv4 frame
stays, an IPv6 one from a source IP still holds goes on, any other is dropped. -/
theorem revalidated6_owed (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    {fs : List StackBoundary.Frame} (way : Whole.SameWay fs) :
    Whole.EachOwed (Whole.Revalidated6 (hostOf c e4 e6 g4 g6) st) fs (IpLayerTop.recheckAll (revalidate_frame6 c.gateway6 e6)
        fs) := by
  refine IpLayerTop.recheckAll_each way fun begun o _ => ?_
  induction o with
  | nil => exact .nil
  | cons f rest ih =>
    have tail := ih fun g there => ‹f :: rest ⊆ fs› (.tail _ there)
    rw [List.filterMap_cons]
    by_cases family : f.nextHop.length = 4
    · simpa only [revalidate_frame6, family, ↓reduceIte] using .keep4 family tail
    by_cases ipv6 : 40 ≤ f.bytes.length ∧ v6Version f.bytes = 6
    · obtain ⟨dst, key, runs⟩ := revalidate_frame6_six c e4 e6 g4 g6 family ipv6
      by_cases held : Whole.SourceHeld6 (hostOf c e4 e6 g4 g6) f.bytes
      · rw [(runs begun).1 held]
        cases begun with
        | true =>
          exact .keep6 (hop := f.nextHop) family ipv6 held
            ⟨rfl, legal6 (by simp [Whole.frameKey, show byteAt f.bytes 0 / 16 = 6 from ipv6.2, ipv6.1, Whole.key6]) _⟩ tail
        | false =>
          have route := firstHop6_of_hop6 c e4 e6 g4 g6 redir st hp (source6 f.bytes) dst (trafficClass6 f.bytes)
          rw [← key] at route
          cases chosen : hop6Of c.gateway6 e6 dst with
          | none => rw [chosen] at route; exact .drop6 family (.inr (.inr (by simpa [Whole.OwedHop] using route))) tail
          | some hop => rw [chosen] at route; exact .keep6 family ipv6 held (by simpa [Whole.OwedHop] using route.1) tail
      · rw [(runs begun).2 held]
        exact .drop6 family (.inr (.inl held)) tail
    · simpa only [revalidate_frame6, family, ipv6, ↓reduceIte] using .drop6 family (.inl ipv6) tail

end IpLayerDropTo
