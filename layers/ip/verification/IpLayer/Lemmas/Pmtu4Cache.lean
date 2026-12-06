import IpLayer.Effect.PayloadMax4

/-! Read the configured IPv4 cache from its native arena. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerPmtu

/-- The abstract cache contains the configured prefix of the backing slice. -/
def ipv4CacheOf (entries : Slice PathMtu4) (count : Nat) : Pmtu4Cache :=
  ⟨count, fun i => ((entries.val.take count)[i]?).bind fun row =>
    if row.mtu = 0#u16 then none else some (row.destination.bv, row.mtu.val)⟩

/-- The cache accepts only an occupied bucket that names the queried destination. -/
theorem ipv4CacheOf_limit (entries : Slice PathMtu4) (count link : Nat) (dst : U32) :
    let e := pathSlot4 entries count dst
    (ipv4CacheOf entries count).limit link dst.bv =
      if e.mtu ≠ 0#u16 ∧ e.destination = dst then min link e.mtu.val else link := by
  dsimp only
  by_cases disabled : count = 0
  · subst count
    simp [Pmtu4Cache.limit, ipv4CacheOf, pathSlot4, empty4]
  unfold Pmtu4Cache.limit Pmtu4Cache.slot ipv4CacheOf pathSlot4
  dsimp only
  rw [ite_eq_right disabled, List.getD_eq_getElem?_getD]
  cases item : (entries.val.take count)[dst.val % count]? with
  | none => simp [item, empty4]
  | some row =>
    have tag : row.destination.bv = dst.bv ↔ row.destination = dst :=
      ⟨fun eq => UScalar.eq_of_val_eq (congrArg BitVec.toNat eq), fun eq => congrArg UScalar.bv eq⟩
    by_cases empty : row.mtu = 0#u16 <;> simp [item, empty, tag]

/-- Replacing one configured bucket changes only its own tagged estimate. -/
theorem ipv4CacheOf_write (entries : Slice PathMtu4) (count : Nat) (index : Usize)
    (inCache : index.val < count) (inArena : index.val < entries.length)
    (row : PathMtu4) (occupied : row.mtu ≠ 0#u16) :
    ipv4CacheOf (entries.set index row) count =
      Pmtu4Cache.mk count (fun i =>
        if i = index.val then (some (row.destination.bv, row.mtu.val))
        else (ipv4CacheOf entries count).entry i) := by
  apply congrArg (Pmtu4Cache.mk count)
  funext i
  rw [Slice.set_val_eq]
  by_cases inPrefix : i < count
  · rw [List.getElem?_take_of_lt inPrefix]
    by_cases eq : i = index.val
    · subst i
      rw [List.getElem?_set_self inArena]
      simp [occupied]
    · simp only [ipv4CacheOf, List.getElem?_take_of_lt inPrefix, List.getElem?_set_ne (Ne.symm eq),
        eq, ↓reduceIte]
  · have hleft : ((entries.val.set index.val row).take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    have hright : (entries.val.take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    have ne : i ≠ index.val := by omega
    simp only [hleft, hright, ipv4CacheOf, ne, ↓reduceIte]

theorem pathSlot4_floor (entries : Slice PathMtu4) (count : Nat) (dst : U32)
    (floor : ∀ row ∈ entries.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) :
    (pathSlot4 entries count dst).mtu ≠ 0#u16 →
      68 ≤ (pathSlot4 entries count dst).mtu.val := by
  unfold pathSlot4
  rw [List.getD_eq_getElem?_getD]
  cases selected : (entries.val.take count)[dst.val % count]? with
  | none => simp [empty4]
  | some row => exact floor row (List.mem_of_mem_take (List.mem_of_getElem? selected))

end IpLayerPmtu
