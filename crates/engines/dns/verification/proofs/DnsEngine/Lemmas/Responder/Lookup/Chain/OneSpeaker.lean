import DnsEngine.Lemmas.Responder.Lookup.Chain.OneAlias

/-! # One zone speaks for a name

A name is in one zone at most (`WellKept.apart`). A query for the DS records of a zone goes to the zone above it, which has the name only as a cut
(RFC 4035, section 3.1.4.1), and it does not go to the zone itself. So one zone speaks for a name there too (`one_speaker`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupNegative

set_option autoImplicit false

namespace DnsResponderLookupChain

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {z z' : HeldZone} {n above : Dns.Name}

/-- A zone has its own origin. -/
theorem contains_origin (rules : ZoneRules z.1 z.2.1 z.2.2) : z.1.Contains z.1.origin :=
  ⟨DnsResponderStore.below_of_eqv (eqv_refl _), fun cut isCut below =>
    have ok_ := (zoneStructure_fields.mp rules.zone_structure).cuts_ok cut isCut
    ok_.ne_origin (DnsResponderLookupChain.below_antisymm ok_.below below)⟩

/-- A zone has the names between a cut and its origin. -/
theorem contains_over_cut (rules : ZoneRules z.1 z.2.1 z.2.2) {cut : Dns.Name} (isCut : cut ∈ z.1.cuts) (below : Dns.Name.AtOrBelow cut above)
    (other : ¬ Dns.Name.Equiv cut above) (inZone : Dns.Name.AtOrBelow above z.1.origin) : z.1.Contains above := by
  refine ⟨inZone, fun cut' isCut' under => other ?_⟩
  obtain rfl := pairwise_eq_of_below (zoneStructure_fields.mp rules.zone_structure).cuts_disjoint isCut isCut'
    (DnsResponderStore.below_trans below under)
  exact DnsResponderLookupChain.below_antisymm below under

/-- A zone that speaks for `n` has the names between `n` and its origin. -/
theorem SpeaksFor.contains_above (rules : ZoneRules z.1 z.2.1 z.2.2) (speaks : SpeaksFor zones q qn z n) (below : Dns.Name.AtOrBelow n above)
    (other : ¬ Dns.Name.Equiv n above) (inZone : Dns.Name.AtOrBelow above z.1.origin) : z.1.Contains above := by
  rcases speaks.here with ⟨here, -⟩ | ⟨-, cut, isCut, atCut⟩
  · exact contains_up here below inZone
  · exact contains_over_cut rules isCut (DnsResponderStore.below_congr atCut (eqv_refl _) below) (fun same => other (atCut.trans same)) inZone

/-- A zone that has nothing at or below `n` speaks for it only as the zone that `n` is in. -/
theorem SpeaksFor.inside (rules : ZoneRules z.1 z.2.1 z.2.2) (speaks : SpeaksFor zones q qn z n) (absent : ¬ z.1.NameExists z.2.1 z.2.2 n) :
    z.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt zones q z ∧ Dns.Name.Equiv n z.1.origin) :=
  speaks.here.resolve_right fun ⟨_, cut, isCut, atCut⟩ =>
    have ⟨ns, isNs⟩ := ((zoneStructure_fields.mp rules.zone_structure).cuts_ok cut isCut).ns
    absent ⟨ns, isNs.mem, isNs.rclass, (rules.in_zone ns isNs.mem).2, DnsResponderStore.below_of_eqv (isNs.owner.trans atCut.symm)⟩

theorem SpeaksFor.origin (rules : ZoneRules z.1 z.2.1 z.2.2) (speaks : SpeaksFor zones q qn z n) : Dns.Name.AtOrBelow n z.1.origin :=
  speaks.here.elim (fun here => here.1.1) fun ⟨_, cut, isCut, atCut⟩ =>
    DnsResponderStore.below_congr atCut.symm (eqv_refl _) ((zoneStructure_fields.mp rules.zone_structure).cuts_ok cut isCut).below

theorem one_speaker (kept : WellKept zones) (isQuestion : qn ∈ q.question) (speaks : SpeaksFor zones q qn z n) (speaks' : SpeaksFor zones q qn z' n) :
    z = z' := by
  have origin {z} (speaks : SpeaksFor zones q qn z n) := SpeaksFor.origin (kept.rules z speaks.isZone) speaks
  wlog inner : Dns.Name.AtOrBelow z.1.origin z'.1.origin generalizing z z'
  · exact (this speaks' speaks ((DnsResponderLookupExact.suffix_total (origin speaks) (origin speaks')).resolve_right inner)).symm
  have rclass := speaks.rclass.trans speaks'.rclass.symm
  have one := kept.apart z speaks.isZone z' speaks'.isZone rclass
  by_cases atOrigin : Dns.Name.Equiv n z.1.origin
  · rcases speaks.here with ⟨here, notChild⟩ | ⟨-, cut, isCut, atCut⟩
    · refine speaks'.here.elim (fun here' => one n here here'.1) fun ⟨ds, cut, isCut, atCut⟩ => ?_
      exact (notChild ⟨⟨⟨qn, isQuestion, ds, speaks.rclass.symm⟩, z', speaks'.isZone, rclass.symm, cut, isCut, atCut.symm.trans atOrigin⟩,
        atOrigin⟩).elim
    · exact (((zoneStructure_fields.mp (kept.rules z speaks.isZone).zone_structure).cuts_ok cut isCut).ne_origin (atCut.symm.trans atOrigin)).elim
  · exact one _ (contains_origin (kept.rules z speaks.isZone))
      (SpeaksFor.contains_above (kept.rules z' speaks'.isZone) speaks' (origin speaks) atOrigin inner)

/-- No zone speaks for a name that a zone refers on. -/
theorem LeftAt.no_speaker (kept : WellKept zones) {cut : Dns.Name} (left : LeftAt zones qn z cut n) : ¬ SpeaksFor zones q qn z' n := fun speaks => by
  have rules := kept.rules z left.isZone
  have rules' := kept.rules z' speaks.isZone
  have rclass := left.rclass.trans speaks.rclass.symm
  have ok_ := (zoneStructure_fields.mp rules.zone_structure).cuts_ok cut left.isCut
  have origin := SpeaksFor.origin rules' speaks
  -- the zone that speaks is the one that refers the name on
  have same : z = z' := by
    rcases DnsResponderLookupExact.suffix_total origin (DnsResponderStore.below_trans left.below ok_.below) with inner | inner
    · refine kept.apart z left.isZone z' speaks.isZone rclass z.1.origin (contains_origin rules)
        (SpeaksFor.contains_above rules' speaks (DnsResponderStore.below_trans left.below ok_.below) (fun same => ok_.ne_origin ?_) inner)
      exact DnsResponderLookupChain.below_antisymm ok_.below (DnsResponderStore.below_congr same (eqv_refl _) left.below)
    · have under : ¬ Dns.Name.AtOrBelow z'.1.origin cut := fun under => left.noZone ⟨z', speaks.isZone, rclass.symm, origin, under⟩
      have over := (DnsResponderLookupExact.suffix_total origin left.below).resolve_right under
      exact kept.apart z left.isZone z' speaks.isZone rclass z'.1.origin
        (contains_over_cut rules left.isCut over (fun same => under (DnsResponderStore.below_of_eqv same.symm)) inner) (contains_origin rules')
  subst same
  rcases speaks.here with ⟨here, -⟩ | ⟨ds, cut', isCut', atCut⟩
  · exact here.2 cut left.isCut left.below
  · obtain rfl := pairwise_eq_of_below (zoneStructure_fields.mp rules.zone_structure).cuts_disjoint isCut' left.isCut
      (DnsResponderStore.below_congr atCut (eqv_refl _) left.below)
    exact left.notDs ⟨ds, atCut⟩

end DnsResponderLookupChain
