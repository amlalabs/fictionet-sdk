import DnsEngine.Top.Loaded.InZone

/-! # An RR has one place in the store

A zone holds an RR as one of its own or, where a zone below it begins, as an NS record of the cut (`AtCut`). No RR has the same of these two places
in two zones (`one_place`), and the place of a copy that a new zone takes is free (`copy_place`). -/

open DnsResponderStore DnsResponderStoreShare

set_option autoImplicit false

namespace DnsLoaded

variable {n : Nat} {org : Nat → Dns.Name} {cl : Nat → Fin (2 ^ 16)} {rrs : Nat → List Dns.RR} {r : Dns.RR} {i j : Nat}

/-- The zone `i` holds the NS record `r` for the zone below it that begins at its owner. -/
def AtCut (n : Nat) (org : Nat → Dns.Name) (cl : Nat → Fin (2 ^ 16)) (i : Nat) (r : Dns.RR) : Prop :=
  r.type.val = Dns.RRType.ns ∧ ¬ Lowest Dns.Name.AtOrBelow (apexes n org cl) (org i, cl i) r.name

theorem one_place (base : Base n org cl rrs) (owned : OwnedV n org cl rrs) (hi : i < n) (hj : j < n) (memI : r ∈ rrs i) (memJ : r ∈ rrs j)
    (same : AtCut n org cl i r ↔ AtCut n org cl j r) : i = j := by
  obtain ⟨classI, placeI⟩ := isIn base owned hi memI
  obtain ⟨classJ, placeJ⟩ := isIn base owned hj memJ
  have cls : cl i = cl j := classI.symm.trans classJ
  by_contra ne
  have apart {Under : Dns.Name → Dns.Name → Prop} (lowI : Lowest Under (apexes n org cl) (org i, cl i) r.name)
      (lowJ : Lowest Under (apexes n org cl) (org j, cl j) r.name) : False :=
    base.distinct i j hi hj ne cls (below_anti (lowI.2 _ (apexes_mem.mpr ⟨j, hj, rfl⟩) cls.symm lowJ.1)
      (lowJ.2 _ (apexes_mem.mpr ⟨i, hi, rfl⟩) cls lowI.1))
  rcases placeI with ⟨notDs, lowI⟩ | ⟨type, lowI⟩ <;> rcases placeJ with ⟨notDs', lowJ⟩ | ⟨type', lowJ⟩
  · exact apart lowI lowJ
  · exact apart lowI (not_not.mp fun no => (same.mpr ⟨type'.resolve_right notDs, no⟩).2 lowI)
  · exact apart (not_not.mp fun no => (same.mp ⟨type.resolve_right notDs', no⟩).2 lowJ) lowJ
  · exact apart lowI lowJ

variable {cuts : Nat → List Dns.Name} {cls : Fin (2 ^ 16)} {on : Dns.Name} {up : Option Nat}

/-- No zone holds, as the NS record of a cut, an NS record that the new zone takes a copy of. -/
theorem copy_place (base : Base n org cl rrs) (owned : OwnedV n org cl rrs) (place : Place n org cl rrs cuts cls on up) (hj : j < n)
    (memJ : r ∈ rrs j) (rclass : r.rclass = cls) (shares : SharesCut n org cl rrs cls on up i r.name) : ¬ AtCut n org cl j r := by
  rintro ⟨isNs, notOwn⟩
  obtain ⟨classJ, placeJ⟩ := isIn base owned hj memJ
  have low := (placeJ.resolve_left fun own => notOwn own.2).2
  rcases shares with atOn | ⟨atI, inside, free⟩
  · -- no zone begins at `on`, so the zone that has the name below it has it as its own
    refine notOwn ⟨low.1.1, fun other mem sameClass under => low.2 other mem sameClass ⟨under, fun begins => ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := apexes_mem.mp mem
    exact place.fresh k hk (sameClass.trans (classJ.symm.trans rclass)) (eqv_trans (eqv_symm begins) atOn)
  · have belowOn := below_cg (eqv_symm atI) (eqv_rf _) inside.inside.1
    by_cases inner : Dns.Name.AtOrBelow (org j) on
    · exact inside.nearest j hj (classJ.symm.trans rclass) ⟨inner, place.fresh j hj (classJ.symm.trans rclass)⟩ (StrictlyBelow.congr atI low.1)
    · rcases place.outer j hj r memJ rclass belowOn inner with ⟨-, atOn⟩ | ⟨-, isUp, -⟩
      · exact inside.inside.2 (eqv_trans (eqv_symm atI) atOn)
      · exact free j isUp r memJ isNs (eqv_refl _)

end DnsLoaded
