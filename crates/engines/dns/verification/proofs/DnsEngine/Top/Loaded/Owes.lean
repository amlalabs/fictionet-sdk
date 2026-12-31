import DnsEngine.Lemmas.Responder.Lookup.Full.Owed
import DnsEngine.Lemmas.Responder.Lookup.Full.Way
import DnsEngine.Top.Loaded.ByZones

/-! # A reply that is owed has what each name asks for

A lookup puts records in its reply for each name that it comes to (`Asks`). A reply `full` that answers by the rules of the zones has a copy of each
one (`ByZones.asks`). ANY over UDP is apart: `full` may have one RRset of the name in place of all (RFC 8482, section 4.1), so it has what a
lookup puts there that chooses the TYPE of that RRset (`ByZones.one_rrset`). -/

open Aeneas Aeneas.Std fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupNegative DnsResponderFull

set_option autoImplicit false

namespace DnsLoaded

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n m source : Dns.Name} {minimalAny : Bool} {z : HeldZone}
  {x : Dns.RR} {put : Dns.RR → Dns.RR}

theorem copy_trans {owed : List Dns.RR} {a b : Dns.RR} (copy : CopyIn owed a) (same : Dns.SameRR a b) : CopyIn owed b :=
  let ⟨y, mem, is⟩ := copy
  ⟨y, mem, DnsResponderLookupSets.sameRR_trans is same⟩

theorem LeadsTo.on (leads : LeadsTo p.zones q qn n m) : LeadsOn p q qn n m :=
  let ⟨z, x, speaks, is, rdata⟩ := leads
  ⟨⟨z, speaks, ⟨x, is.said, is.isCname, rdata⟩, is.alone⟩, is.notCname, is.notAny⟩

/-- The reply leads to each name that a lookup comes to. -/
theorem ByZones.reaches (by_ : ByZones p q full qn minimalAny) (reaches : Reaches p.zones q qn n) : Dns.AnswerName qn full.answer qn.qclass n :=
  let ⟨_, way, same⟩ := reaches
  .equiv _ _ (by_.along (.question _ (eqv_refl _)) (Relation.ReflTransGen.mono (fun _ _ => LeadsTo.on) _ _ way)).2 same

/-! ## The records of a name -/

/-- The reply has the records of the name `source`, as `put` writes them. For ANY it may have those of one TYPE. -/
structure Found (full : Dns.Message) (qn : Dns.Question) (z : HeldZone) (minimalAny : Bool) (n source : Dns.Name) (put : Dns.RR → Dns.RR) :
    Prop where
  src : Source qn z n source put
  noError : full.rcode = Dns.Rcode.noError
  rows : ¬ (minimalAny = true ∧ qn.qtype.val = Dns.RRType.any) → ∀ y ∈ z.2.2, Dns.Name.Equiv y.name source →
    Dns.QuestionSelectsType qn.qtype.val y.type.val → CopyIn full.answer (put y)
  oneType : minimalAny = true → qn.qtype.val = Dns.RRType.any → (∃ y ∈ z.2.2, Dns.Name.Equiv y.name source) →
    ∃ y ∈ z.2.2, Dns.Name.Equiv y.name source ∧ ∀ r ∈ z.2.2, Dns.Name.Equiv r.name source → r.type.val = y.type.val → CopyIn full.answer (put r)

theorem ByZones.found_own (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (speaks : SpeaksFor p.zones q qn z n)
    (inZone : z.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt p.zones q z ∧ Dns.Name.Equiv n z.1.origin)) (ends : ∀ y, ¬ Followed qn z n y)
    (exists_ : z.1.NameExists z.2.1 z.2.2 n) : Found full qn z minimalAny n n id := by
  have data := by_.kept.rules z speaks.isZone
  have cls := speaks.rclass
  have src := Source.own (qn := qn) data exists_
  have ends := src.terminal data ends
  obtain ⟨-, -, positive, -, rows, -⟩ := (by_.zones z speaks.isZone).1
  have noError := by_.answers.resolve_right (not_or.mpr (positive qn by_.isQuestion cls.symm n (cls ▸ led) inZone exists_ ends))
  have rule := rows noError qn by_.isQuestion (.inl cls.symm) n (cls ▸ led) inZone ends
  refine ⟨src, noError, fun whole y held owner selects => ?_, fun minimal asksAny ⟨y, held, owner⟩ => ?_⟩
  · rw [ite_eq_right (by simpa using whole)] at rule
    exact rule y held (data.in_zone y held).1 owner selects
  · rw [ite_eq_left (by simp [minimal, asksAny])] at rule
    obtain ⟨_, ⟨a, held, -, owner, rfl⟩, rows⟩ := rule ⟨y, held, (data.in_zone y held).1, owner, .inr (.inl asksAny)⟩
    exact ⟨a, held, owner, fun r held atSource type => rows r held (data.in_zone r held).1 atSource type⟩

theorem ByZones.found_star (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (speaks : SpeaksFor p.zones q qn z n)
    (ends : ∀ y, ¬ Followed qn z n y) (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n source) :
    Found full qn z minimalAny n source fun y => { y with «name» := n } := by
  have data := by_.kept.rules z speaks.isZone
  have cls := speaks.rclass
  have src := Source.star (qn := qn) data covers
  have ends := src.terminal data ends
  obtain ⟨positive, rows, -⟩ := ((by_.zones z speaks.isZone).2.1 qn by_.isQuestion cls.symm n (cls ▸ led)
    (SpeaksFor.inside data speaks covers.2.1)).2.1 covers.2.1 src.noDname
  have noError := by_.answers.resolve_right (not_or.mpr (positive ⟨source, covers, ends⟩))
  have rule := rows source covers noError
  -- a query that selects the CNAME is for CNAME or for ANY, and neither can be beside it
  have notBeside {y : Dns.RR} (selects : Dns.QuestionSelectsType qn.qtype.val y.type.val) (isCname : y.type.val = Dns.RRType.cname) :
      ¬ Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val source := fun ⟨beside, _⟩ => by
    refine not_selects_cname (fun is => ?_) (fun is => ?_) isCname selects <;> rw [is] at beside <;> revert beside <;> decide
  refine ⟨src, noError, fun whole y held owner selects => ?_, fun minimal asksAny ⟨y, held, owner⟩ => ?_⟩
  · rw [ite_eq_right (by simpa using whole)] at rule
    exact rule y held (data.in_zone y held).1 owner (.inl selects) (notBeside selects)
  · rw [ite_eq_left (by simp [minimal, asksAny])] at rule
    have selects : Dns.QuestionSelectsType qn.qtype.val y.type.val := .inr (.inl asksAny)
    obtain ⟨_, ⟨a, held, -, owner, rfl⟩, rows⟩ := rule ⟨y, held, (data.in_zone y held).1, owner, .inl selects, notBeside selects⟩
    exact ⟨a, held, owner, fun r held atSource type => rows r held (data.in_zone r held).1 atSource type⟩

theorem ByZones.found (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n) (speaks : SpeaksFor p.zones q qn z n)
    (inZone : z.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt p.zones q z ∧ Dns.Name.Equiv n z.1.origin)) (ends : ∀ y, ¬ Followed qn z n y)
    (has : Has z n) : ∃ source put, Found full qn z minimalAny n source put :=
  has.elim (fun exists_ => ⟨_, _, by_.found_own led speaks inZone ends exists_⟩) fun ⟨_, covers⟩ => ⟨_, _, by_.found_star led speaks ends covers⟩

/-- A record of a name is one that the zone has for it, or the alias that a DNAME gives it. -/
theorem has_or_made (rules : ZoneRules z.1 z.2.1 z.2.2) (said : InAnswer qn z n x) (owner : Dns.Name.Equiv x.name n) :
    Has z n ∨ ∃ d ∈ z.2.2, Dns.CnameSynthesizable d x := by
  cases said with
  | own held => exact .inl (.inl (exists_of_owner rules held owner))
  | wildcard _ covers => exact .inl (.inr ⟨_, covers⟩)
  | dname _ _ _ other => exact absurd owner.symm other
  | synthesized held made => exact .inr ⟨_, held, made⟩

/-- The reply has the records of the last name. -/
theorem ByZones.row (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n) (speaks : SpeaksFor p.zones q qn z n)
    (whole : ¬ (minimalAny = true ∧ qn.qtype.val = Dns.RRType.any)) (said : InAnswer qn z n x) (owner : Dns.Name.Equiv x.name n)
    (ends : ∀ y, ¬ Followed qn z n y) (selects : Dns.QuestionSelectsType qn.qtype.val x.type.val) : CopyIn full.answer x := by
  have data := by_.kept.rules z speaks.isZone
  rcases has_or_made data said owner with has | ⟨d, held, made⟩
  · rcases speaks.here with inZone | ⟨ds, cut, isCut, atCut⟩
    · obtain ⟨source, put, found⟩ := by_.found led speaks inZone ends has
      obtain ⟨y, held, atSource, type, -, same⟩ := found.src.back x said owner
      exact copy_trans (found.rows whole y held atSource (type ▸ selects)) same
    -- the DS records at a cut
    · have rule := (by_.zones z speaks.isZone).2.2.2.1 qn by_.isQuestion ds speaks.rclass.symm n (speaks.rclass ▸ led) cut isCut atCut
      cases said with
      | own held =>
        have type : x.type.val = 43 := by
          simp only [Dns.QuestionSelectsType, ds, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] at selects
          omega
        exact rule.2.2.1 x held (data.in_zone x held).1 type (owner.trans atCut)
      | wildcard _ covers => exact absurd (DnsResponderStore.below_of_eqv atCut) (covers.1.2 cut isCut)
      | dname _ _ _ other => exact absurd owner.symm other
      | synthesized held made => exact by_.synthesized led speaks held made owner
  · exact by_.synthesized led speaks held made owner

/-- The reply has the records of `n` that a lookup puts there when `any` is what it answers to ANY. -/
def HasRows (p : Dns.Run.Responder) (q full : Dns.Message) (qn : Dns.Question) (any : responder.write.AnyAnswer) (n : Dns.Name) : Prop :=
  ∀ z, SpeaksFor p.zones q qn z n → ∀ x, InAnswer qn z n x → Dns.Name.Equiv x.name n → Chosen any qn z n x → CopyIn full.answer x

/-- A reply with one RRset of a name in place of all has what a lookup puts there that chooses its TYPE. A name with no RRs in the zone has no
TYPE to choose. -/
theorem ByZones.one_rrset (by_ : ByZones p q full qn true) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (asksAny : qn.qtype.val = Dns.RRType.any) :
    (∀ any, HasRows p q full qn any n) ∨
      ∃ z ∈ p.zones, ∃ y ∈ z.2.2, ∀ kind : U16, kind.val = y.type.val →
        HasRows p q full qn (.One (some kind)) n ∧ HasTried (.One (some kind)) p.zones q qn n := by
  by_cases has : ∃ z source put, SpeaksFor p.zones q qn z n ∧ Found full qn z true n source put ∧ ∃ y ∈ z.2.2, Dns.Name.Equiv y.name source
  · obtain ⟨z, source, put, speaks, found, some_⟩ := has
    obtain ⟨y, held, atSource, rows⟩ := found.oneType rfl asksAny some_
    refine .inr ⟨z, speaks.isZone, y, held, fun kind isKind => ?_⟩
    have tried : HasTried (.One (some kind)) p.zones q qn n := by
      rintro _ ⟨⟩
      refine ⟨asksAny, ⟨z, speaks⟩, fun z' speaks' => ?_⟩
      obtain rfl := one_speaker by_.kept by_.isQuestion speaks speaks'
      exact ⟨put y, found.src.told y held atSource (.inl (.inr (.inl asksAny))), found.src.owner y atSource, by rw [found.src.type, isKind]⟩
    refine ⟨fun z' speaks' x said owner chosen => ?_, tried⟩
    have ofKind := chosen kind asksAny rfl ((tried kind rfl).row z' speaks')
    obtain rfl := one_speaker by_.kept by_.isQuestion speaks speaks'
    obtain ⟨r, held', atSource', type, -, same⟩ := found.src.back x said owner
    exact copy_trans (rows r held' atSource' (by rw [← type, ofKind, isKind])) same
  · refine .inl fun any z speaks x said owner _ => ?_
    have data := by_.kept.rules z speaks.isZone
    rcases has_or_made data said owner with isThere | ⟨d, held, made⟩
    · have inZone := speaks.here.resolve_right fun ⟨ds, _⟩ => by rw [asksAny] at ds; revert ds; decide
      obtain ⟨source, put, found⟩ := by_.found led speaks inZone (fun _ is => is.notAny asksAny) isThere
      obtain ⟨y, held, atSource, -⟩ := found.src.back x said owner
      exact absurd ⟨z, source, put, speaks, found, y, held, atSource⟩ has
    · exact by_.synthesized led speaks held made owner

end DnsLoaded
