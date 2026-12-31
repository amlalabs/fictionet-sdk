import DnsEngine.Lemmas.Responder.Lookup.Chain.OneSpeaker
import DnsEngine.Lemmas.Responder.Lookup.Full.Asks
import DnsEngine.Lemmas.Responder.RunFields
import DnsEngine.Top.Loaded.Errors

/-! # The aliases that a reply must have

A reply that answers keeps the rules of the zones (`ByZones`). So for each name that it leads to it has the DNAME above the name, and the alias of
the name. The alias leads it on to the next name (`ByZones.next`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupNegative DnsResponderFull

set_option autoImplicit false

namespace DnsLoaded

/-- `full` answers the question `qn` as the rules of the zones ask. Its RCODE is one of those that say what there is, or that there is no such
name. -/
structure ByZones (p : Dns.Run.Responder) (q full : Dns.Message) (qn : Dns.Question) (minimalAny : Bool) : Prop where
  kept : WellKept p.zones
  one : q.question = [qn]
  zones : ∀ z ∈ p.zones, Dns.Run.ServedZoneRules p.zones q full z minimalAny
  tells : OnlyTells p q full
  answers : full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain

/-- A CNAME of `answer` leads from `n` to `target`. -/
def Shows (answer : List Dns.RR) (cls : Fin (2 ^ 16)) (n target : Dns.Name) : Prop :=
  ∃ c ∈ answer, c.type.val = Dns.RRType.cname ∧ c.rclass = cls ∧ Dns.Name.Equiv c.name n ∧ ∃ t, c.rdata = .cname t ∧ Dns.Name.Equiv t target

variable {p : Dns.Run.Responder} {on : Dns.Transport} {q full : Dns.Message} {qn : Dns.Question} {n target : Dns.Name} {minimalAny : Bool}
  {z : HeldZone} {x d : Dns.RR}

/-- The query has one question and EDNS version 0, or none: other queries get FORMERR or BADVERS, and no zone is asked. -/
theorem Owed.byZones (is : Owed p on q full) (kept : WellKept p.zones) (standard : q.header.opcode.val = Dns.Opcode.query) (one : q.question = [qn])
    (version : ∀ opt, q.opt? = some opt → opt.version.val = 0) : ByZones p q full qn (on == .udp && p.minimalAnyOnUdp) where
  kept
  one
  zones := (DnsResponderSpec.responderFullOk_iff.mp is.rules).zones standard (by simp [Dns.StandardQuestionOverflow, one]) version
    (fun refused => by have := is.answers; rw [refused.2.1] at this; revert this; decide)
    (fun failed => by have := is.answers; rw [failed.1] at this; revert this; decide)
  tells := is.tells
  answers := is.answers

theorem ByZones.isQuestion (by_ : ByZones p q full qn minimalAny) : qn ∈ q.question := by simp [by_.one]

/-- The reply has the DNAME above a name, and the alias that the DNAME gives the name (RFC 6672, sections 3.1 and 3.2). -/
theorem ByZones.redirected (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (speaks : SpeaksFor p.zones q qn z n) (mem : d ∈ z.2.2) (type : d.type.val = 39) (below : Dns.Name.AtOrBelow n d.name)
    (other : ¬ Dns.Name.Equiv n d.name) {there : Dns.Name} (rdata : d.rdata = .fields [] [there] []) :
    (∃ y ∈ full.answer, Dns.SameRR y d) ∧
      ∀ to_, n.dnameSubstitute d.name there = .redirected to_ → ∃ y ∈ full.answer, Dns.Name.Equiv y.name n ∧ Dns.CnameSynthesizable d y := by
  have data := by_.kept.rules z speaks.isZone
  have absent := redirected_absent data.dname_rules mem type below other
  obtain ⟨rclass, inZone⟩ := data.in_zone d mem
  obtain ⟨long, short⟩ := ((by_.zones z speaks.isZone).2.1 qn by_.isQuestion speaks.rclass.symm n (speaks.rclass ▸ led)
    (SpeaksFor.inside data speaks absent)).1 absent d mem rclass type inZone below other there rdata
  refine ⟨?_, fun to_ moved => ?_⟩
  · rw [dnameSubstitute_below below other] at long short
    split_ifs at long short
    · exact (short _ rfl).2.2.1
    · exact (long rfl).2.2
  · obtain ⟨-, -, -, y, isThere, owner, made, -⟩ := short to_ moved
    exact ⟨y, isThere, owner, made⟩

/-- The reply has the alias that a DNAME gives a name. -/
theorem ByZones.synthesized (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (speaks : SpeaksFor p.zones q qn z n) (mem : d ∈ z.2.2) (made : Dns.CnameSynthesizable d x) (owner : Dns.Name.Equiv x.name n) :
    ∃ y ∈ full.answer, Dns.SameRR y x := by
  obtain ⟨below, other⟩ := redirected_below made
  obtain ⟨isDname, isCname, rclass, there, target, isTo, rdata, _, moved, _⟩ := id made
  obtain ⟨_, moved⟩ := (subst_yx_congr (t := there) owner below other).2.mp ⟨_, moved⟩
  obtain ⟨y, isThere, named, made'⟩ := (by_.redirected led speaks mem isDname (DnsResponderStore.below_congr owner (eqv_refl _) below)
    (fun same => other (owner.trans same)) isTo).2 _ moved
  obtain ⟨-, isCname', rclass', _, target', -, rdata', -⟩ := id made'
  have same := one_replacement made' made (named.trans owner.symm) rdata' rdata
  exact ⟨y, isThere, sameRR_cname isCname' isCname (named.trans owner.symm) (rclass'.trans rclass.symm)
    (by rw [rdata, rdata']; exact congrArg Dns.RData.cname same)⟩

/-- The reply has the alias of a name that it leads to. -/
theorem ByZones.alias (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (speaks : SpeaksFor p.zones q qn z n) (is : Followed qn z n x) : ∃ y ∈ full.answer, Dns.SameRR y x := by
  obtain ⟨said, type, notCname, notAny, alone⟩ := is
  have data := by_.kept.rules z speaks.isZone
  have cls := speaks.rclass
  have inZone := SpeaksFor.contains data speaks said type
  obtain ⟨complete, wild, -⟩ := by_.zones z speaks.isZone
  cases said with
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized held made owner => exact by_.synthesized led speaks held made owner
  | own held owner wanted =>
    exact complete.2.2.2.1 by_.answers qn by_.isQuestion (.inl cls.symm) notCname notAny n (cls ▸ led) inZone x held (data.in_zone x held).1
      owner type fun ⟨_, a, held', _, named, isType⟩ => alone a (.own held' named (.inl (.inl isType.symm))) named (Fin.ext isType)
  | @wildcard source star held covers atStar owner copy wanted =>
    have isCname : source.type.val = Dns.RRType.cname := by rw [copy] at type; exact type
    have notBeside : ¬ Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val star := fun ⟨_, a, held', _, named, isType⟩ =>
      alone { a with «name» := n } (.wildcard held' covers named (eqv_refl _) rfl (.inl (.inl isType.symm))) (eqv_refl _) (Fin.ext isType)
    have rule := (wild qn by_.isQuestion cls.symm n (cls ▸ led) inZone).2.1 covers.2.1 (covered_no_dname data covers)
    have ⟨y, mem, same⟩ : ∃ y ∈ full.answer, Dns.SameRR y { source with «name» := n } := by
      rcases by_.answers with answers | answers
      · have := rule.2.1 star covers answers
        simp only [beq_iff_eq, notAny, Bool.and_eq_true, and_false, ite_false] at this
        exact this source held (data.in_zone _ held).1 atStar (.inr isCname) fun _ => notBeside
      · exact rule.2.2.2.1 star covers answers notCname notAny source held (data.in_zone _ held).1 atStar isCname
    exact ⟨y, mem, by rw [copy]; exact sameRR_rename same owner.symm⟩

/-- The alias of a name leads the reply on. -/
theorem ByZones.next (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n) (leads : LeadsOn p q qn n target) :
    Shows full.answer qn.qclass n target ∧ Dns.AnswerName qn full.answer qn.qclass target := by
  obtain ⟨⟨z, speaks, ⟨x, said, type, rdata⟩, alone⟩, notCname, notAny⟩ := leads
  have is : Followed qn z n x := ⟨said, type, notCname, notAny, alone⟩
  obtain ⟨y, mem, same⟩ := by_.alias led speaks is
  have set_ := sameRRSet_iff.mp same.1
  have owner := set_.owner.trans (followed_owner is)
  have rclass := (set_.rclass.trans (inAnswer_rclass (fun y mem => ((by_.kept.rules z speaks.isZone).in_zone y mem).1) said)).trans speaks.rclass
  have type := set_.type ▸ type
  obtain ⟨t, rdata', -⟩ := rdata_cname (n := target.canon) (by rw [same.2, rdata]; rfl)
  have there := canon_target same.2 rdata' rdata
  exact ⟨⟨y, mem, type, rclass, owner, t, rdata', there⟩,
    .equiv _ _ (.cname y t mem rclass type rdata' (.equiv _ _ led owner.symm) notCname notAny) there⟩

/-- The reply shows each alias on a way, and leads to its end. -/
theorem ByZones.along (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (leads : Relation.ReflTransGen (LeadsOn p q qn) n target) :
    Relation.ReflTransGen (Shows full.answer qn.qclass) n target ∧ Dns.AnswerName qn full.answer qn.qclass target := by
  induction leads with
  | refl => exact ⟨.refl, led⟩
  | tail _ last ih =>
    obtain ⟨shows, led⟩ := by_.next ih.2 last
    exact ⟨ih.1.tail shows, led⟩

/-- An alias of the reply leads where the server's own alias leads. -/
theorem ByZones.one_target (by_ : ByZones p q full qn minimalAny) (speaks : SpeaksFor p.zones q qn z n) (is : Alias qn z n target x) {c : Dns.RR}
    (mem : c ∈ full.answer) (type : c.type.val = Dns.RRType.cname) {t : Dns.Name} (rdata : c.rdata = .cname t) (owner : Dns.Name.Equiv c.name n) :
    Dns.Name.Equiv t target := by
  obtain ⟨_, isQuestion, _, m, _, z', speaks', said⟩ := by_.tells.answer c mem
  obtain rfl := List.mem_singleton.mp (by_.one ▸ isQuestion)
  have here : Alias _ z' m t c := ⟨said, type, rdata⟩
  have same := here.owner.symm.trans owner
  obtain rfl := one_speaker by_.kept isQuestion (SpeaksFor.congr speaks' same) speaks
  exact DnsResponderLookupChain.one_target (by_.kept.rules _ speaks.isZone) (here.congr same) is

end DnsLoaded
