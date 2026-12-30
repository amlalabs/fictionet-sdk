import DnsEngine.Lemmas.Responder.Store.CutPartner
import DnsEngine.Top.Loaded.InZone

/-! # The server refuses a record that is outside its zone

`cut_partner` looks for the zone that has the owner of a new record. It refuses the record exactly when it is not one of the zone that the
program named, or when it is a record for a cut that this zone does not have. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsResponderStoreShare (below_anti below_cg below_eqv below_tr below_of_length no_third)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {w : Option Nat}
  {s : responder.Server M Z R B O S X} {zone : Usize} {x : Slice U8} {kind : U16} {r : Dns.RR}

/-- The zone `i` has no place for `r`. -/
inductive NoPlace (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (i : Nat) (r : Dns.RR) : Prop
  | notIn (out : ¬ IsIn (apexes (zoneRows MI s).length (orgOf MI s) (clOf MI s)) (orgOf MI s i, clOf MI s i) r)
  | noCut (isDs : r.type.val = 43) (none : ∀ cut ∈ cutsAt MI s i, ¬ Dns.Name.Equiv r.name cut)
  | notDelegated {inner : Nat} {cut : Dns.Name} (isNs : r.type.val = Dns.RRType.ns) (inUse : inner < (zoneRows MI s).length)
      (rclass : clOf MI s inner = clOf MI s i) (origin : Dns.Name.Equiv r.name (orgOf MI s inner)) (isCut : cut ∈ cutsAt MI s i)
      (higher : Below r.name cut) (none : ∀ y ∈ zoneRRs MI s i, y.type.val = Dns.RRType.ns → ¬ Dns.Name.Equiv y.name r.name)

theorem cut_partner_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (cuts : Cuts MI s)
    (inUse : zone.val < (zoneRows MI s).length) (valid : r.name.Valid) (wire : wireOf x.val = r.name.flat) (type : r.type = fin16 kind)
    {why : responder.Refusal} (run : responder.store.Server.cut_partner MI s zone x kind = ok (.Err why)) :
    why = .Outside ∧ NoPlace MI s zone.val r := by
  have base := base_of MI good
  have refused := (DnsEffect.Responder.Store.cut_partner_effect ..).mp run
  by_cases inZone : IsIn (apexes (zoneRows MI s).length (orgOf MI s) (clOf MI s)) (orgOf MI s zone.val, clOf MI s zone.val) r
  swap
  · refine ⟨?_, .notIn inZone⟩
    cases refused with
    | delegated _ _ _ _ _ place =>
      rw [DnsEffect.Responder.Store.delegation_data_eq, ok.injEq, DnsEffect.Responder.Store.delegationData] at place
      split_ifs at place; cases place; rfl
    | _ => rfl
  have under : Dns.Name.AtOrBelow r.name (orgOf MI s zone.val) := by
    rcases inZone.2 with ⟨_, under, _⟩ | ⟨_, under, _⟩
    exacts [under, under.1]
  -- the closest zone is another one: the record is at its origin
  have atOrigin {best : Nat} {cls : U16} (same : clOf MI s best = clOf MI s zone.val) (closest : ClosestZone MI s r.name cls best)
      (ne : best ≠ zone.val) : Dns.Name.Equiv r.name (orgOf MI s best) ∧ (r.type.val = Dns.RRType.ns ∨ r.type.val = 43) := by
    have apex : (orgOf MI s best, clOf MI s best) ∈ apexes (zoneRows MI s).length (orgOf MI s) (clOf MI s) := apexes_mem.mpr ⟨best, closest.lt, rfl⟩
    have notAbove (above : Dns.Name.AtOrBelow (orgOf MI s zone.val) (orgOf MI s best)) : False :=
      base.distinct _ _ inUse closest.lt ne.symm same.symm
        (below_of_length above (closest.most _ inUse (same.symm.trans closest.cls_eq) under))
    rcases inZone.2 with ⟨_, _, lowest⟩ | ⟨kind, _, lowest⟩
    · exact (notAbove (lowest _ apex same closest.below)).elim
    · exact ⟨not_not.mp fun no => notAbove (lowest _ apex same ⟨closest.below, no⟩), kind⟩
  -- and the zone has no NS record there
  have noPlace {best : Nat} {cls : U16} (same : clOf MI s best = clOf MI s zone.val) (closest : ClosestZone MI s r.name cls best)
      (ne : best ≠ zone.val) (none : ∀ y ∈ zoneRRs MI s zone.val, y.type.val = Dns.RRType.ns → ¬ Dns.Name.Equiv y.name r.name) :
      NoPlace MI s zone.val r := by
    obtain ⟨origin, kind⟩ := atOrigin same closest ne
    have apart : ∀ cut ∈ cutsAt MI s zone.val, ¬ Dns.Name.Equiv r.name cut := fun cut mem same => by
      obtain ⟨y, source⟩ := (cutsOf_source _ _).source cut (cutsAt_of MI s inUse ▸ mem)
      exact none y source.mem source.ns (source.name_eq ▸ eqv_symm same)
    rcases kind with isNs | isDs
    · obtain ⟨cut, isCut, below⟩ := cuts.nested _ _ inUse closest.lt ne.symm same.symm (below_cg origin (eqv_refl _) under)
      exact .notDelegated isNs closest.lt same origin isCut ⟨below_cg (eqv_symm origin) (eqv_refl _) below, apart cut isCut⟩ none
    · exact .noCut isDs apart
  cases refused with
  | noZone read closest =>
    obtain ⟨_, view⟩ := zone_origin MI hlaw good zone inUse
    obtain rfl := DnsEffect.Lib.ok_inj (view.read.symm.trans read)
    exact ((best_zone_max MI hlaw good x 0#usize r.name [] valid (by simpa [wireOf] using wire) _ _ closest).2 rfl _ inUse view.cls under).elim
  | notApex found other inner =>
    obtain ⟨same, closest, apex⟩ := closest_found MI hlaw good inUse valid wire found
    exact absurd ((apex inner).mpr (atOrigin same closest (by simpa [UScalar.eq_equiv] using other)).1) (by simp)
  | @notDelegated _ best _ found other inner none =>
    obtain ⟨same, closest, apex⟩ := closest_found MI hlaw good inUse valid wire found
    have ne : best.val ≠ zone.val := by simpa [UScalar.eq_equiv] using other
    refine ⟨rfl, noPlace same closest ne fun y mem isNs owner => ?_⟩
    exact delegating_none_rrs MI hlaw good best (zoneRows_length MI good ▸ closest.lt) none _ inUse ne.symm y mem isNs
      ((base.inZone _ inUse y mem).1.trans same.symm) (eqv_trans owner ((apex inner).mp rfl))
  | @otherOuter _ best outer _ found other inner delegates notZone =>
    obtain ⟨same, closest, apex⟩ := closest_found MI hlaw good inUse valid wire found
    have ne : best.val ≠ zone.val := by simpa [UScalar.eq_equiv] using other
    obtain ⟨lt, ne', cls, a, held⟩ := delegating_some_rrs MI hlaw good best (zoneRows_length MI good ▸ closest.lt) delegates
    -- else three zones hold the NS records of one cut
    refine ⟨rfl, noPlace same closest ne fun y mem _ owner => ?_⟩
    have aClass := (base.inZone _ lt a held.mem).1.trans cls
    obtain ⟨b, mem', is⟩ := cuts.share.mirror best.val outer.val closest.lt lt ne' a held.mem held.ns aClass held.owner
    have set_ := sameRRSet_iff.mp is.1
    have yClass := (base.inZone _ inUse y mem).1.trans same.symm
    exact no_third base cuts.share.owned inUse lt closest.lt (fun h => notZone (UScalar.eq_of_val_eq h.symm)) ne.symm ne' mem held.mem mem'
      (eqv_trans (eqv_trans owner ((apex inner).mp rfl)) (eqv_symm held.owner))
      (eqv_trans (eqv_trans (eqv_trans owner ((apex inner).mp rfl)) (eqv_symm held.owner)) (eqv_symm set_.owner))
      (yClass.trans aClass.symm) (yClass.trans (aClass.symm.trans set_.rclass.symm))
  | @delegated _ best _ _ _ found other inner delegates isZone place =>
    obtain ⟨same, closest, apex⟩ := closest_found MI hlaw good inUse valid wire found
    have kinds := (atOrigin same closest (by simpa [UScalar.eq_equiv] using other)).2
    rw [type, fin16_val] at kinds
    rw [DnsEffect.Responder.Store.delegation_data_eq, ok.injEq, DnsEffect.Responder.Store.delegationData] at place
    split_ifs at place with notNs notDs
    rcases kinds with isNs | isDs
    · exact (notNs (UScalar.eq_of_val_eq (isNs.trans NS_val.symm))).elim
    · exact (notDs (UScalar.eq_of_val_eq (isDs.trans DS_val.symm))).elim

end DnsLoaded
