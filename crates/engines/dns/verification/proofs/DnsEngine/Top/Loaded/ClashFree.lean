import DnsEngine.Lemmas.Responder.Lookup.Chain.Store
import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Top.Loaded.Refused

/-! # The RRs of a zone do not rule out each other -/

open DnsResponderStore
open DnsResponderStoreShare (StrictlyBelow.congr below_anti)

set_option autoImplicit false

namespace DnsLoaded

variable {origin : Dns.Name} {a a' b b' : Dns.RR}

/-- A clash is one of owners and TYPEs, which a copy of an RR has too. -/
theorem Clash.congr (sameA : Dns.SameRR a a') (sameB : Dns.SameRR b b') (clash : Clash origin a b) : Clash origin a' b' := by
  obtain ⟨ownerA, -, typeA, -⟩ := sameRRSet_iff.mp sameA.1
  obtain ⟨ownerB, -, typeB, -⟩ := sameRRSet_iff.mp sameB.1
  have owners (same : Dns.Name.Equiv b.name a.name) : Dns.Name.Equiv b'.name a'.name := eqv_trans (eqv_symm ownerB) (eqv_trans same ownerA)
  have below (under : Below b.name a.name) : Below b'.name a'.name :=
    ⟨below_congr ownerB ownerA under.1, fun same => under.2 (eqv_trans ownerB (eqv_trans same (eqv_symm ownerA)))⟩
  cases clash with
  | cname is owner other => exact .cname (typeA ▸ is) (owners owner) (typeB ▸ other)
  | nxt is other owner => exact .nxt (typeA ▸ is) (typeB ▸ other) (owners owner)
  | dname is other owner => exact .dname (typeA ▸ is) (typeB ▸ other) (owners owner)
  | belowDname is under => exact .belowDname (typeA ▸ is) (below under)
  | dnameAtCut is cut other owner => exact .dnameAtCut (typeA ▸ is) (StrictlyBelow.congr ownerA cut) (typeB ▸ other) (owners owner)
  | dsBelowCut is cut other under => exact .dsBelowCut (typeA ▸ is) (StrictlyBelow.congr ownerA cut) (typeB ▸ other) (below under)

/-- The rules of a zone leave one clash between two of its RRs: a DNAME record at a cut. -/
theorem clash_only {z : Dns.Zone} {cls : Fin (2 ^ 16)} {rrs : List Dns.RR} (rules : RulesSans z cls rrs) (memA : a ∈ rrs) (memB : b ∈ rrs)
    (clash : Clash z.origin a b) :
    Dns.SameRR a b ∨ a.type.val = Dns.RRType.ns ∧ Below a.name z.origin ∧ b.type.val = 39 ∧ Dns.Name.Equiv b.name a.name := by
  have rclass := (rules.in_zone a memA).1.trans (rules.in_zone b memB).1.symm
  have cuts := rules.structure_sans
  cases clash with
  | cname isCname owner other =>
    have := rules.cname_exclusive a memA isCname b memB owner rclass.symm
    unfold Dns.BesideCnameType at other
    obtain ⟨isCname', data⟩ : b.type.val = Dns.RRType.cname ∧ b.rdata.canon = a.rdata.canon := by tauto
    exact .inl (DnsResponderLookupChain.sameRR_cname isCname isCname' (eqv_symm owner) rclass data.symm)
  | nxt isNxt other owner =>
    have type : a.type = b.type := Fin.ext (isNxt.trans other.symm)
    have data := cuts.nxt_unique a memA isNxt b memB ⟨eqv_symm owner, rclass, type⟩
    exact .inl ⟨sameRRSet_iff.mpr { owner := eqv_symm owner, rclass, type, covered := by rw [Dns.RR.covered, Dns.RR.covered, type, data],
                                    nxt := fun _ => data }, by rw [data]⟩
  | dname isDname other owner => exact .inl ((rules.dname_rules a memA isDname).2 b memB other owner ▸ sameRR_refl b)
  | belowDname isDname below => exact (below.2 ((rules.dname_rules a memA isDname).1 b memB below.1)).elim
  | dnameAtCut isNs cut isDname owner => exact .inr ⟨isNs, cut, isDname, owner⟩
  | dsBelowCut isNs cut isDs below =>
    -- the cut of the DS record would be below the one of the NS record
    exfalso
    obtain ⟨c, isCut, atCut⟩ := cuts.ds_at_cut b memB (rules.in_zone b memB).1 isDs
    obtain ⟨d, isCut', under⟩ := cuts.ns_under_cut a memA (rules.in_zone a memA).1 isNs cut.1 cut.2
    by_cases one : c = d
    · subst one
      exact below.2 (below_anti below.1 (below_congr (eqv_refl _) (eqv_symm atCut) under))
    · have : Std.Symm fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a := ⟨fun _ _ => And.symm⟩
      exact (cuts.cuts_disjoint.forall isCut isCut' one).1 (below_congr atCut (eqv_refl _) (below_trans below.1 under))

end DnsLoaded
