import DnsEngine.Lemmas.Responder.Store.SameData
import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Top.Loaded.Given

/-! # The store keeps each RR in the zone that it is in

The store's rules (`Base`, `Share`, `NestedV`) speak of two zones at a time. `IsIn` names the one zone that an RR is in, and the one above it for
the RRs at a cut. Each zone holds only RRs that are in it (`isIn`), and an RR that one zone holds is in every zone that it is in (`held_in`). -/

open DnsResponderStore DnsResponderStoreShare
open DnsResponderLookupSets (sameRR_trans)

set_option autoImplicit false

namespace DnsLoaded

variable {n : Nat} {org : Nat → Dns.Name} {cl : Nat → Fin (2 ^ 16)} {rrs : Nat → List Dns.RR} {cuts : Nat → List Dns.Name}

/-- The origins and the classes of the first `n` zones. -/
def apexes (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) : List Apex := (List.range n).map fun k => (org k, cl k)

theorem apexes_mem {apex : Apex} : apex ∈ apexes n org cl ↔ ∃ k < n, (org k, cl k) = apex := by simp [apexes]

/-- Each zone below the zone `i` that has the name `r.name` under it makes a cut there, where the zone `i` has NS and DS records alone. -/
theorem isIn (base : Base n org cl rrs) (owned : OwnedV n org cl rrs) {i : Nat} (hi : i < n) {r : Dns.RR} (mem : r ∈ rrs i) :
    IsIn (apexes n org cl) (org i, cl i) r := by
  obtain ⟨rclass, here⟩ := base.inZone i hi r mem
  refine ⟨rclass, ?_⟩
  have cut {k : Nat} (hk : k < n) (cls : cl k = cl i) (under : Dns.Name.AtOrBelow r.name (org k)) (lower : ¬ Dns.Name.AtOrBelow (org i) (org k)) :
      Dns.Name.Equiv r.name (org k) ∧ (r.type.val = Dns.RRType.ns ∨ r.type.val = 43) :=
    owned i k hi hk (fun same => lower (same ▸ below_refl _)) cls.symm ((below_total here under).resolve_left lower) r mem under
  by_cases inner : ∃ k < n, cl k = cl i ∧ Dns.Name.AtOrBelow r.name (org k) ∧ ¬ Dns.Name.AtOrBelow (org i) (org k)
  · obtain ⟨k, hk, cls, under, lower⟩ := inner
    obtain ⟨atCut, kind⟩ := cut hk cls under lower
    refine .inr ⟨kind, ⟨here, fun atOrigin => lower (below_of_eqv (eqv_trans (eqv_symm atOrigin) atCut))⟩, ?_⟩
    rintro _ other cls ⟨under, no⟩
    obtain ⟨k, hk, rfl⟩ := apexes_mem.mp other
    exact not_not.mp fun lower => no (cut hk cls under lower).1
  · have lowest (other : Apex) (isZone : other ∈ apexes n org cl) (cls : other.2 = cl i) (under : Dns.Name.AtOrBelow r.name other.1) :
        Dns.Name.AtOrBelow (org i) other.1 := by
      obtain ⟨k, hk, rfl⟩ := apexes_mem.mp isZone
      exact not_not.mp fun lower => inner ⟨k, hk, cls, under, lower⟩
    by_cases ds : r.type.val = 43
    · exact .inr ⟨.inr ds, ⟨here, base.dsOff i hi r mem ds⟩, fun other isZone cls under => lowest other isZone cls under.1⟩
    · exact .inl ⟨ds, here, lowest⟩

/-- A copy `y` of the RR `r` is in the zone `j`, and `r` is in the zone `i`. Then the zone `i` has a copy too, but for an NS record below a cut. -/
theorem held_in (base : Base n org cl rrs) (share : Share n org cl rrs) (nested : NestedV n org cl cuts)
    (isCut : ∀ k < n, ∀ c ∈ cuts k, ∃ a ∈ rrs k, a.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv a.name c) {i j : Nat} (hi : i < n) (hj : j < n)
    {y r : Dns.RR} (mem : y ∈ rrs j) (same : Dns.SameRR y r) (there : IsIn (apexes n org cl) (org i, cl i) r) :
    (∃ copy ∈ rrs i, Dns.SameRR copy r) ∨ r.type.val = Dns.RRType.ns ∧ ∃ c ∈ cuts i, Below r.name c := by
  by_cases one : i = j
  · exact .inl ⟨y, one ▸ mem, same⟩
  obtain ⟨classY, placeY⟩ := isIn base share.owned hj mem
  obtain ⟨classR, placeR⟩ := there
  have set_ := sameRRSet_iff.mp same.1
  have cls : cl i = cl j := classR.symm.trans (set_.rclass.symm.trans classY)
  have apex {k : Nat} (hk : k < n) : (org k, cl k) ∈ apexes n org cl := apexes_mem.mpr ⟨k, hk, rfl⟩
  have apart (up : Dns.Name.AtOrBelow (org i) (org j)) (down : Dns.Name.AtOrBelow (org j) (org i)) : False :=
    base.distinct i j hi hj one cls (below_anti up down)
  have move {a : Dns.Name} : Dns.Name.AtOrBelow y.name a ↔ Dns.Name.AtOrBelow r.name a := by
    unfold Dns.Name.AtOrBelow; rw [show Dns.Name.canon y.name = _ from set_.owner]
  have copied : (∃ copy ∈ rrs i, Dns.SameRR copy y) → ∃ copy ∈ rrs i, Dns.SameRR copy r :=
    fun ⟨copy, held, is⟩ => ⟨copy, held, sameRR_trans is same⟩
  rw [set_.type] at placeY
  rcases placeR with ⟨notDs, under, lowest⟩ | ⟨kind, ⟨under, no⟩, lowest⟩ <;>
    rcases placeY with ⟨notDs', underY, lowestY⟩ | ⟨kindY, ⟨underY, noY⟩, lowestY⟩
  · exact (apart (lowest _ (apex hj) cls.symm (move.mp underY)) (lowestY _ (apex hi) cls (move.mpr under))).elim
  · -- the zone `j` is the one above, and `r` is an NS record at the origin of the zone `i`
    have ns := kindY.resolve_right notDs
    by_cases atOrigin : Dns.Name.Equiv y.name (org i)
    · exact .inl (copied (share.mirror i j hi hj (Ne.symm one) y mem (set_.type ▸ ns) (classY.trans cls.symm) atOrigin))
    · exact (apart (lowest _ (apex hj) cls.symm (move.mp underY)) (lowestY _ (apex hi) cls ⟨move.mpr under, atOrigin⟩)).elim
  · -- the zone `i` is the one above, and is cut at or above the origin of the zone `j`
    have ns := kind.resolve_right notDs'
    obtain ⟨c, mem', below⟩ := nested i j hi hj one cls (lowestY _ (apex hi) cls (move.mpr under))
    have belowCut := below_trans (move.mp underY) below
    by_cases atCut : Dns.Name.Equiv r.name c
    · obtain ⟨a, held, isNs, owner⟩ := isCut i hi c mem'
      have sameSet := sameSet_ns isNs (set_.type ▸ ns) (eqv_trans owner (eqv_symm (eqv_trans set_.owner atCut)))
        ((base.inZone i hi a held).1.trans (cls.trans classY.symm))
      exact .inl (copied (share.rrsets i j hi hj one a held y mem sameSet).2)
    · exact .inr ⟨ns, c, mem', belowCut, atCut⟩
  · exact (apart (lowest _ (apex hj) cls.symm ⟨move.mp underY, fun atOrigin => noY (eqv_trans set_.owner atOrigin)⟩)
      (lowestY _ (apex hi) cls ⟨move.mpr under, fun atOrigin => no (eqv_trans (eqv_symm set_.owner) atOrigin)⟩)).elim

end DnsLoaded
