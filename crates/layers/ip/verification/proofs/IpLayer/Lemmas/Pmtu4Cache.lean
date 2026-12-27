import IpLayer.Effect.PayloadMax4

/-! Read the configured IPv4 cache from its native arena. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerPmtu

/-- Read the recorded floor lock for an occupied native bucket. -/
def pmtu4RowLock (row : PathMtu4) : Bool :=
  match row.df with
  | .Set => false
  | .Clear => true

/-- The abstract cache contains the configured prefix of the backing slice. -/
def ipv4CacheOf (entries : Slice PathMtu4) (count : Nat) : Pmtu4Cache :=
  ⟨count, fun i => ((entries.val.take count)[i]?).bind fun row =>
    if row.mtu = 0#u16 then none else some (row.destination.bv, row.mtu.val),
   fun _ => none,
   fun i => ((entries.val.take count)[i]?).any fun row =>
     decide (row.mtu ≠ 0#u16) && pmtu4RowLock row⟩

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
        else (ipv4CacheOf entries count).entry i) (fun _ => none)
        (fun i => if i = index.val then pmtu4RowLock row else (ipv4CacheOf entries count).floorHeldAt i) := by
  have hne0 : row.mtu.val ≠ 0 := fun hv => occupied (UScalar.eq_of_val_eq hv)
  simp only [ipv4CacheOf]
  congr 1 <;> funext i <;> rw [Slice.set_val_eq] <;> by_cases inPrefix : i < count
  all_goals first
  | have hprefix : i < count := inPrefix
    rw [List.getElem?_take_of_lt hprefix]
    by_cases eq : i = index.val
    · subst i
      rw [List.getElem?_set_self inArena]
      simp [hne0]
    · simp [List.getElem?_take_of_lt hprefix, List.getElem?_set_ne (Ne.symm eq), eq]
  | have hleft : ((entries.val.set index.val row).take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    have hright : (entries.val.take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    have ne : i ≠ index.val := by omega
    simp [hleft, hright, ne]

theorem pathSlot4_floor_take (entries : Slice PathMtu4) (count : Nat) (dst : U32) {least : Nat}
    (floor : ∀ row ∈ entries.val.take count, row.mtu ≠ 0#u16 → least ≤ row.mtu.val) :
    (pathSlot4 entries count dst).mtu ≠ 0#u16 →
      least ≤ (pathSlot4 entries count dst).mtu.val := by
  unfold pathSlot4
  rw [List.getD_eq_getElem?_getD]
  cases selected : (entries.val.take count)[dst.val % count]? with
  | none => simp [empty4]
  | some row => exact floor row (List.mem_of_getElem? selected)

theorem pathSlot4_floor (entries : Slice PathMtu4) (count : Nat) (dst : U32) {least : Nat}
    (floor : ∀ row ∈ entries.val, row.mtu ≠ 0#u16 → least ≤ row.mtu.val) :
    (pathSlot4 entries count dst).mtu ≠ 0#u16 →
      least ≤ (pathSlot4 entries count dst).mtu.val :=
  pathSlot4_floor_take entries count dst (fun row hmem => floor row (List.mem_of_mem_take hmem))

/-- The abstract cache contains the unexpired occupied buckets at the given time. -/
def ipv4CacheAtN (entries : Slice PathMtu4) (count now : Nat) (expiry : U64) : Pmtu4Cache :=
  ⟨count, fun i => ((entries.val.take count)[i]?).bind fun row =>
    if row.mtu ≠ 0#u16 ∧ now - row.set_at.val < expiry.val
    then some (row.destination.bv, row.mtu.val)
    else none,
   fun _ => none,
   fun i => ((entries.val.take count)[i]?).any fun row =>
     decide (row.mtu ≠ 0#u16 ∧ now - row.set_at.val < expiry.val) && pmtu4RowLock row⟩

def ipv4CacheAt (entries : Slice PathMtu4) (count : Nat) (now expiry : U64) : Pmtu4Cache :=
  ipv4CacheAtN entries count now.val expiry

/-- At host time `now` under `expiry`, the cache accepts only an occupied
unexpired bucket that names the queried destination. -/
theorem ipv4CacheAt_limit (entries : Slice PathMtu4) (count link : Nat)
    (now expiry : U64) (dst : U32) :
    let e := pathSlot4 entries count dst
    (ipv4CacheAt entries count now expiry).limit link dst.bv =
      if holds4 e dst now expiry then min link e.mtu.val else link := by
  dsimp only
  by_cases disabled : count = 0
  · subst count
    simp [Pmtu4Cache.limit, ipv4CacheAt, ipv4CacheAtN, pathSlot4, empty4, holds4]
  unfold Pmtu4Cache.limit Pmtu4Cache.slot ipv4CacheAt ipv4CacheAtN pathSlot4 holds4
  dsimp only
  rw [ite_eq_right disabled, List.getD_eq_getElem?_getD]
  cases item : (entries.val.take count)[dst.val % count]? with
  | none => simp [item, empty4]
  | some row =>
    have tag : row.destination.bv = dst.bv ↔ row.destination = dst :=
      ⟨fun eq => UScalar.eq_of_val_eq (congrArg BitVec.toNat eq), fun eq => congrArg UScalar.bv eq⟩
    have hval0 : row.mtu ≠ 0#u16 ↔ row.mtu.val ≠ 0 :=
      ⟨fun h hv => h (UScalar.eq_of_val_eq hv), fun hv h => hv (congrArg UScalar.val h)⟩
    by_cases hlive : row.mtu ≠ 0#u16 ∧ now.val - row.set_at.val < expiry.val
    · have hne0 : row.mtu.val ≠ 0 := hval0.mp hlive.1
      by_cases hdst : row.destination = dst
      · simp [item, hne0, hlive.2, hdst]
      · have hne : row.destination.bv ≠ dst.bv := fun h => hdst (tag.mp h)
        simp [item, hne0, hlive.2, hdst, hne]
    · have hnot1 : ¬ (row.mtu.val ≠ 0 ∧ now.val - row.set_at.val < expiry.val) :=
        fun ⟨h1, h2⟩ => hlive ⟨hval0.mpr h1, h2⟩
      have hnot2 : ¬ (row.mtu.val ≠ 0 ∧ row.destination = dst ∧ now.val - row.set_at.val < expiry.val) :=
        fun ⟨h1, _, h3⟩ => hlive ⟨hval0.mpr h1, h3⟩
      simp [item, hnot1, hnot2]

/-- A held cache lock requires an unexpired entry for this exact destination. -/
theorem ipv4CacheAt_floorHeld (entries : Slice PathMtu4) (count : Nat)
    (now expiry : U64) (dst : U32) :
    let e := pathSlot4 entries count dst
    (ipv4CacheAt entries count now expiry).floorHeld dst.bv =
      if holds4 e dst now expiry then pmtu4RowLock e else false := by
  dsimp only
  by_cases disabled : count = 0
  · subst count
    simp [Pmtu4Cache.floorHeld, ipv4CacheAt, ipv4CacheAtN, pathSlot4, empty4, holds4]
  unfold Pmtu4Cache.floorHeld Pmtu4Cache.slot ipv4CacheAt ipv4CacheAtN pathSlot4 holds4
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases item : (entries.val.take count)[dst.val % count]? with
  | none => simp [item, disabled, empty4]
  | some row =>
    have tag : row.destination.bv = dst.bv ↔ row.destination = dst :=
      ⟨fun eq => UScalar.eq_of_val_eq (congrArg BitVec.toNat eq), fun eq => congrArg UScalar.bv eq⟩
    have hval0 : row.mtu ≠ 0#u16 ↔ row.mtu.val ≠ 0 :=
      ⟨fun h hv => h (UScalar.eq_of_val_eq hv), fun hv h => hv (congrArg UScalar.val h)⟩
    by_cases hm : row.mtu.val = 0 <;> by_cases ht : row.destination = dst <;>
      by_cases he : now.val - row.set_at.val < expiry.val <;>
      simp [item, disabled, hval0, tag, hm, ht, he]

/-- Replacing one configured bucket with an unexpired entry updates only that
bucket's tagged estimate at `now`. -/
theorem ipv4CacheAt_write (entries : Slice PathMtu4) (count : Nat) (now expiry : U64)
    (index : Usize) (inCache : index.val < count) (inArena : index.val < entries.length)
    (row : PathMtu4) (occupied : row.mtu ≠ 0#u16)
    (unexpired : now.val - row.set_at.val < expiry.val) :
    ipv4CacheAt (entries.set index row) count now expiry =
      Pmtu4Cache.mk count (fun i =>
        if i = index.val then some (row.destination.bv, row.mtu.val)
        else (ipv4CacheAt entries count now expiry).entry i) (fun _ => none)
        (fun i => if i = index.val then pmtu4RowLock row else (ipv4CacheAt entries count now expiry).floorHeldAt i) := by
  have hne0 : row.mtu.val ≠ 0 := fun hv => occupied (UScalar.eq_of_val_eq hv)
  simp only [ipv4CacheAt, ipv4CacheAtN]
  congr 1 <;> funext i <;> rw [Slice.set_val_eq] <;> by_cases inPrefix : i < count
  all_goals first
  | have hprefix : i < count := inPrefix
    rw [List.getElem?_take_of_lt hprefix]
    by_cases eq : i = index.val
    · subst i
      rw [List.getElem?_set_self inArena]
      simp [hne0, unexpired]
    · simp [List.getElem?_take_of_lt hprefix, List.getElem?_set_ne (Ne.symm eq), eq]
  | have hleft : ((entries.val.set index.val row).take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    have hright : (entries.val.take count)[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_take]
      omega
    have ne : i ≠ index.val := by omega
    simp [hleft, hright, ne]

/-- When every configured bucket is empty, `ipv4CacheAt` agrees with `ipv4CacheOf`
at every clock `now` and expiry `expiry`. -/
theorem ipv4CacheAt_eq_of_unlearned (entries : Slice PathMtu4) (count : Nat)
    (now expiry : U64) (hempty : ∀ e ∈ entries.val.take count, e.mtu = 0#u16) :
    ipv4CacheAt entries count now expiry = ipv4CacheOf entries count := by
  simp only [ipv4CacheAt, ipv4CacheAtN, ipv4CacheOf]
  congr 1 <;> funext i <;> cases h : (entries.val.take count)[i]?
  all_goals first
  | rfl
  | rename_i row
    have h0 : row.mtu = 0#u16 := hempty row (List.mem_of_getElem? h)
    simp [h0]

end IpLayerPmtu
