import DnsEngine.Lemmas.Responder.Lookup.Chain.Store
import DnsEngine.Lemmas.Responder.Lookup.Full.NameOwed
import DnsEngine.Lemmas.Responder.Lookup.Full.Star

/-! # `wildcard` fails only when too many records are demanded

`wildcard` goes through the rows once for the CNAME and for the TYPE that is answered. A name with a CNAME has no other RRs but those that may be
beside one (RFC 2181, section 10.1), so it takes the CNAME alone when that is followed, and only the TYPE that is answered when it is not. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupNegative
  DnsResponderLookupSets
open DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {demand : Demand}
  {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {qtype wanted : U16} {any : responder.write.AnyAnswer}
  {z : Usize} {source : Dns.Name} {put : Dns.RR → Dns.RR} {cname : Bool}

/-- `BesideAt` said of the zone's RRs. -/
theorem beside_iff : BesideAt (recordRows MI s) (octetsOf MI s) z qtype source ↔
    Dns.BesideCnameType qtype.val ∧ ∃ y ∈ zoneRRs MI s z.val, Dns.Name.Equiv y.name source ∧ y.type.val = qtype.val := by
  refine and_congr_right fun _ => ⟨fun ⟨r, mem, y, rr, zone, kind, owner⟩ => ?_, fun ⟨y, mem, owner, type⟩ => ?_⟩
  · obtain ⟨j, inUse, rfl⟩ := List.getElem_of_mem mem
    exact ⟨y, ZoneRow.held ⟨inUse, zone, rr⟩, owner, by rw [(rrOf_fields rr).1, fin16_val, kind]⟩
  · obtain ⟨j, inUse, zone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ y).mp mem
    exact ⟨_, List.getElem_mem inUse, y, rr, UScalar.eq_of_val_eq zone,
      UScalar.eq_of_val_eq (by rw [← type, (rrOf_fields rr).1, fin16_val]), owner⟩

/-- Beside a CNAME are only the RRs that may be there. -/
theorem beside_cname (good : StoreGood MI config s) (isZone : z.val < s.zones_len.val) {c y : Dns.RR} (cHeld : c ∈ zoneRRs MI s z.val)
    (isCname : c.type.val = Dns.RRType.cname) (cOwner : Dns.Name.Equiv c.name source) (held : y ∈ zoneRRs MI s z.val)
    (owner : Dns.Name.Equiv y.name source) : Dns.BesideCnameType y.type.val ∨ y.type.val = Dns.RRType.cname := by
  rw [← zoneRows_length MI (good.toW MI none)] at isZone
  have cls := zone_rr_facts MI good z.val isZone
  have := (DnsResponderLookupChain.zone_rules MI good z.val isZone).cname_exclusive c cHeld isCname y held (eqv_trans owner (eqv_symm cOwner))
    ((cls y held).1.trans (cls c cHeld).1.symm)
  unfold Dns.BesideCnameType
  tauto

/-- The CNAME of the name is taken, and nothing else, when it is followed. -/
theorem Leads.wants (good : StoreGood MI config s) (isZone : z.val < s.zones_len.val) {c : Dns.RR} (led : Leads MI s qtype z source c)
    (answered : AnsweredSpec (zoneRRs MI s z.val) qtype any source wanted)
    (cnames : cname = true ↔ ¬ BesideAt (recordRows MI s) (octetsOf MI s) z wanted source) {y : Dns.RR} (held : y ∈ zoneRRs MI s z.val)
    (owner : Dns.Name.Equiv y.name source) : StarWants wanted cname y.type.val ↔ y.type.val = Dns.RRType.cname := by
  obtain rfl := answered.qtype_of_not_any led.notAny
  refine ⟨fun wants => ?_, fun isCname => .inr ⟨isCname, cnames.mpr led.alone⟩⟩
  rcases wants with selects | ⟨isCname, -⟩
  · refine (beside_cname good isZone led.held led.isCname led.owner held owner).resolve_left fun beside => led.alone ?_
    have : y.type.val = wanted.val := by
      have : wanted.val ≠ 255 := fun is => led.notAny (UScalar.eq_of_val_eq (is.trans DnsResponderLookupNegative.ANY_val.symm))
      simp only [Dns.BesideCnameType, Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.maila, Dns.RRType.md, Dns.RRType.mf] at beside selects
      omega
    exact beside_iff.mpr ⟨this ▸ beside, y, held, owner, this⟩
  · exact isCname

/-- When no CNAME is followed, only the RRs of the TYPE that is answered are taken. -/
theorem wants_selected (good : StoreGood MI config s) (isZone : z.val < s.zones_len.val) (notLed : ∀ y, ¬ Leads MI s qtype z source y)
    (answered : AnsweredSpec (zoneRRs MI s z.val) qtype any source wanted)
    (cnames : cname = true ↔ ¬ BesideAt (recordRows MI s) (octetsOf MI s) z wanted source) {y : Dns.RR} (held : y ∈ zoneRRs MI s z.val)
    (owner : Dns.Name.Equiv y.name source) : StarWants wanted cname y.type.val ↔ Dns.QuestionSelectsType wanted.val y.type.val := by
  refine ⟨fun wants => wants.elim id fun ⟨isCname, taken⟩ => ?_, .inl⟩
  have alone := cnames.mp taken
  by_cases isAny : qtype = responder.resolve.ANY
  · cases answered with
    | keep | empty => rw [isAny, DnsResponderLookupNegative.ANY_val]; exact .inr (.inl rfl)
    | held _ _ mem owner' type =>
      rcases beside_cname good isZone held isCname owner mem owner' with beside | isCname'
      · exact absurd (beside_iff.mpr ⟨type ▸ beside, _, mem, owner', type⟩) alone
      · exact .inl (type.symm.trans (isCname'.trans isCname.symm))
  · obtain rfl := answered.qtype_of_not_any isAny
    by_contra other
    refine notLed y ⟨fun is => other (.inl ?_), isAny, alone, held, owner, isCname⟩
    rw [isCname, is, CNAME_val]; rfl

/-- What the wildcard's records ask for is demanded of each record that `wildcard` takes. -/
theorem NameOwed.star (good : StoreGood MI config s) (isZone : z.val < s.zones_len.val) (owed : NameOwed MI demand s qtype any z source put)
    (answered : AnsweredSpec (zoneRRs MI s z.val) qtype any source wanted)
    (cnames : cname = true ↔ ¬ BesideAt (recordRows MI s) (octetsOf MI s) z wanted source) :
    OwedAt MI demand s z.val (AtName source (StarWants wanted cname)) put := by
  by_cases led : ∃ c, Leads MI s qtype z source c
  · obtain ⟨c, led⟩ := led
    have wants {y : Dns.RR} := led.wants good isZone answered cnames (y := y)
    exact ⟨fun y held ⟨owner, taken⟩ => owed.alias y { led with held, owner, isCname := (wants held owner).mp taken },
      fun none_ => absurd ⟨led.owner, (wants led.held led.owner).mpr led.isCname⟩ (none_ c led.held), owed.addresses⟩
  · have notLed := not_exists.mp led
    have wants {y : Dns.RR} := wants_selected good isZone notLed answered cnames (y := y)
    exact ⟨fun y held ⟨owner, taken⟩ => owed.rows notLed wanted answered y held ⟨owner, (wants held owner).mp taken⟩,
      fun none_ => owed.soa notLed wanted answered fun y held ⟨owner, taken⟩ => none_ y held ⟨owner, (wants held owner).mpr taken⟩, owed.addresses⟩

open Classical in
theorem star_full (law : DnsResponderArena.MemoryLawful MI) {at_ len star : Usize} {m : Dns.Name}
    (saying : Saying MI config most demand .Answer L s rp 255) (named : NameIs MI s rp at_ len m) (starNamed : StagedName MI s rp star source)
    (valid : source.Valid) (isZone : z.val < s.zones_len.val)
    (olds : ∀ x ∈ L.an, ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.SameRR x { y with «name» := m })
    (owed : NameOwed MI demand s rp.qtype rp.any z source (fun y => { y with «name» := m }))
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.wildcard MI s rp z at_ len star = ok (r, s', rp')) :
    Comes most demand (After MI config most demand s' rp') r := by
  have good := saying.good
  cases (wildcard_effect ..).mp run with
  | unheld answered =>
    obtain ⟨isAny, none_⟩ := answered_type_none MI law good z star source valid starNamed answered
    exact .full saying.due (absurd · (owed.untried isAny none_))
  | @mk wanted b _ _ _ answered beside walk =>
  obtain ⟨_, beside', besideAt⟩ := beside_answers_spec MI law good z star wanted source valid starNamed
  obtain rfl := DnsEffect.Lib.ok_inj (beside.symm.trans beside')
  have answered := answered_type_spec MI law good z star source valid starNamed answered
  have cnames : decide (¬ b = true) = true ↔ ¬ BesideAt (recordRows MI s) (octetsOf MI s) z wanted source := by
    rw [decide_eq_true_iff, besideAt]
  refine star_walk_full law («alias» := decide (∃ c, Leads MI s rp.qtype z source c)) valid walk (saying.mono (by simp [starExtra])) {
    named, starNamed, isZone, olds := fun x mem => olds x mem, owed := owed.star good isZone answered cnames
    isAlias := fun y held ⟨owner, taken⟩ isCname notCname notAny => ?_
    onlyAlias := fun led y held ⟨owner, taken⟩ => ?_ } (.start fun _ => id) (fun no => absurd rfl no)
  · obtain rfl := answered.qtype_of_not_any notAny
    refine decide_eq_true ⟨y, notCname, notAny, fun beside => ?_, held, owner, isCname⟩
    rcases taken with selects | ⟨-, taken⟩
    · refine notCname (UScalar.eq_of_val_eq ?_)
      rw [← beside_selects beside.1 selects, isCname, CNAME_val]; rfl
    · exact cnames.mp taken beside
  · obtain ⟨c, led⟩ := of_decide_eq_true led
    exact (led.wants good isZone answered cnames held owner).mp taken

end DnsResponderFull
