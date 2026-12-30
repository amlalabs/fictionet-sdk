import DnsEngine.Lemmas.Responder.RunFields
import DnsEngine.Top.Loaded.Errors
import DnsEngine.Top.Loaded.OneAlias
import DnsEngine.Top.Loaded.Tables

/-! # No reply is owed on a loop

A reply with one of the RCODEs of an answer has every alias that the query leads to (`copied`). On a loop these are the aliases that lead back to
themselves, so NOERROR breaks the rule that a loop is an error (RFC 1034, section 3.6.2). NXDOMAIN and YXDOMAIN speak of the last name of the
chain (RFC 6604, section 3). There is none: each name that the reply leads to has its alias in it. -/

open Aeneas Aeneas.Std
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupNegative

set_option autoImplicit false

namespace DnsLoaded

/-- A CNAME of `answer` leads from `n` to `target`. -/
def Shows (answer : List Dns.RR) (cls : Fin (2 ^ 16)) (n target : Dns.Name) : Prop :=
  ∃ c ∈ answer, c.type.val = Dns.RRType.cname ∧ c.rclass = cls ∧ Dns.Name.Equiv c.name n ∧ ∃ t, c.rdata = .cname t ∧ Dns.Name.Equiv t target

/-! ## A loop in the answer -/

section Answer

variable {answer : List Dns.RR} {cls : Fin (2 ^ 16)} {n m again : Dns.Name}

/-- The CNAMEs along a way through the answer, to which others can be added at its end. -/
theorem chain_of (way : Relation.ReflTransGen (Shows answer cls) n m) :
    ∃ chain, (∀ r ∈ chain, r ∈ answer) ∧ ∀ rest, Dns.CnameChainFrom cls m rest → Dns.CnameChainFrom cls n (chain ++ rest) := by
  induction way using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], nofun, fun _ => id⟩
  | head first _ ih =>
    obtain ⟨c, mem, type, rclass, owner, t, rdata, there⟩ := first
    obtain ⟨chain, inAnswer, extend⟩ := ih
    refine ⟨c :: chain, by simpa [mem] using inAnswer, fun rest led => ⟨type, rclass, owner, t, rdata, ?_⟩⟩
    have led := extend rest led
    show Dns.CnameChainFrom cls t (chain ++ rest)
    cases joined : chain ++ rest with
    | nil => trivial
    | cons r tail =>
      rw [joined] at led
      exact ⟨led.1, led.2.1, led.2.2.1.trans there.symm, led.2.2.2⟩

theorem loop_in {qn : Dns.Question} (toLoop : Relation.ReflTransGen (Shows answer qn.qclass) qn.qname n)
    (around : Relation.TransGen (Shows answer qn.qclass) n again) (same : Dns.Name.Equiv again n) : Dns.CnameLoopIn qn answer := by
  obtain ⟨m, way, last, mem, type, rclass, owner, t, rdata, there⟩ := Relation.TransGen.tail'_iff.mp around
  obtain ⟨before, inAnswer, extend⟩ := chain_of toLoop
  obtain ⟨loop, inAnswer', extend'⟩ := chain_of way
  have round := extend' [last] ⟨type, rclass, owner, t, rdata, trivial⟩
  refine ⟨before ++ loop, last, t, fun r isHere => ?_, by simpa using extend _ round, rdata, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at isHere
    rcases isHere with (isHere | isHere) | rfl
    · exact inAnswer r isHere
    · exact inAnswer' r isHere
    · exact mem
  · cases joined : loop ++ [last] with
    | nil => simp at joined
    | cons r tail =>
      rw [joined] at round
      exact ⟨r, by rw [List.append_assoc, joined]; simp, round.2.2.1.trans (same.symm.trans there.symm)⟩

end Answer

/-! ## The aliases that a reply must have -/

variable {p : Dns.Run.Responder} {on : Dns.Transport} {q full : Dns.Message} {qn : Dns.Question} {n target : Dns.Name}

/-- A reply with one of these RCODEs has the alias of each name that it leads to. -/
theorem copied (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) {minimalAny : Bool}
    (zones : ∀ z ∈ p.zones, Dns.Run.ServedZoneRules p.zones q full z minimalAny)
    (answers : full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain)
    (led : Dns.AnswerName qn full.answer qn.qclass n) (leads : LeadsOn p q qn n target) : Shows full.answer qn.qclass n target := by
  obtain ⟨⟨z, speaks, ⟨x, said, type, rdata⟩, alone⟩, notCname, notAny⟩ := leads
  have data := kept.rules z speaks.isZone
  have cls := speaks.rclass
  have inZone := SpeaksFor.contains data speaks ⟨said, type, rdata⟩
  obtain ⟨complete, wild, -⟩ := zones z speaks.isZone
  rw [← cls] at led ⊢
  have shown {y : Dns.RR} (mem : y ∈ full.answer) (same : Dns.SameRR y x) (owner : Dns.Name.Equiv x.name n) :
      Shows full.answer z.2.1 n target := by
    have set_ := sameRRSet_iff.mp same.1
    obtain ⟨t, is⟩ := rdata_cname (n := target.canon) (by rw [same.2, rdata]; rfl)
    have rclass : x.rclass = z.2.1 := by
      cases said with
      | own held => exact (data.in_zone x held).1
      | wildcard held _ _ _ copy => rw [copy]; exact (data.in_zone _ held).1
      | dname held => exact (data.in_zone x held).1
      | synthesized held made => exact made.2.2.1.trans (data.in_zone _ held).1
    exact ⟨y, mem, set_.type ▸ type, set_.rclass.trans rclass, set_.owner.trans owner, t, is.1, canon_target same.2 is.1 rdata⟩
  cases said with
  | own held owner wanted =>
    have ⟨_, mem, same⟩ := complete.2.2.2.1 answers qn isQuestion (.inl cls.symm) notCname notAny n led inZone x held (data.in_zone x held).1
      owner type fun ⟨_, a, held', _, named, isType⟩ => alone a (.own held' named (.inl (.inl isType.symm))) named (Fin.ext isType)
    exact shown mem same owner
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | @wildcard source star held covers atStar owner copy wanted =>
    have isCname : source.type.val = Dns.RRType.cname := by rw [copy] at type; exact type
    have notBeside : ¬ Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val star := fun ⟨_, a, held', _, named, isType⟩ =>
      alone { a with «name» := n } (.wildcard held' covers named (eqv_refl _) rfl (.inl (.inl isType.symm))) (eqv_refl _) (Fin.ext isType)
    have rule := (wild qn isQuestion cls.symm n led inZone).2.1 covers.2.1 (covered_no_dname data covers)
    have ⟨_, mem, same⟩ : ∃ y ∈ full.answer, Dns.SameRR y { source with «name» := n } := by
      rcases answers with answers | answers
      · have := rule.2.1 star covers answers
        simp only [beq_iff_eq, notAny, Bool.and_eq_true, and_false, ite_false] at this
        exact this source held (data.in_zone _ held).1 atStar (.inr isCname) fun _ => notBeside
      · exact rule.2.2.2.1 star covers answers notCname notAny source held (data.in_zone _ held).1 atStar isCname
    exact shown mem (by rw [copy]; exact sameRR_rename same owner.symm) owner
  | @synthesized d held made owner =>
    obtain ⟨below, other⟩ := redirected_below made
    have below := DnsResponderStore.below_congr owner (eqv_refl _) below
    have other := fun same => other (owner.trans same)
    obtain ⟨_, _, _, there, _, isTo, _, _, moved, _⟩ := id made
    obtain ⟨_, moved'⟩ := (subst_yx_congr (t := there) owner (redirected_below made).1 (redirected_below made).2).2.mp ⟨_, moved⟩
    have absent := redirected_absent data.dname_rules held made.1 below other
    obtain ⟨-, -, -, c, mem, named, made', -⟩ := ((wild qn isQuestion cls.symm n led inZone).1 absent
      d held (data.in_zone d held).1 made.1 (data.in_zone d held).2 below other there isTo).2 _ moved'
    obtain ⟨_, _, _, _, t, _, is, _⟩ := id made'
    exact ⟨c, mem, made'.2.1, made'.2.2.1.trans (data.in_zone d held).1, named, t, is, one_replacement made' made (named.trans owner.symm) is rdata⟩

/-! ## No reply is owed -/

/-- An alias of the reply leads where the server's own alias leads. -/
theorem told_target (kept : WellKept p.zones) (tells : OnlyTells p q full) (one : q.question = [qn]) (leads : LeadsOn p q qn n target) {c : Dns.RR}
    (mem : c ∈ full.answer) (type : c.type.val = Dns.RRType.cname) {t : Dns.Name} (rdata : c.rdata = .cname t) (owner : Dns.Name.Equiv c.name n) :
    Dns.Name.Equiv t target := by
  obtain ⟨z, speaks, ⟨x, is⟩, -⟩ := leads.held
  obtain ⟨_, isQuestion, _, m, _, z', speaks', said⟩ := tells.answer c mem
  obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
  have here : Alias _ z' m t c := ⟨said, type, rdata⟩
  have same := here.owner.symm.trans owner
  have there : Alias _ z n target x := ⟨is.1, is.2.1, is.2.2⟩
  obtain rfl := kept.apart z' speaks'.isZone z speaks.isZone (speaks'.rclass.trans speaks.rclass.symm) n
    (contains_congr same (SpeaksFor.contains (kept.rules _ speaks'.isZone) speaks' here).1)
    (SpeaksFor.contains (kept.rules _ speaks.isZone) speaks there).1
  exact one_target (kept.rules _ speaks.isZone) (here.congr same) there

/-- No reply is owed to a query that leads into a loop. The query has one question and EDNS version 0, or none: other queries get FORMERR or
BADVERS, and no zone is asked. -/
theorem nothing_owed (kept : WellKept p.zones) (standard : q.header.opcode.val = Dns.Opcode.query) (one : q.question = [qn])
    (version : ∀ opt, q.opt? = some opt → opt.version.val = 0) (loop : LeadsIntoLoop p q) : ¬ Owed p on q full := fun is => by
  have rules := DnsResponderSpec.responderFullOk_iff.mp is.rules
  have answers := is.answers
  have zones := rules.zones standard (by simp [Dns.StandardQuestionOverflow, one]) version
    (fun refused => by rw [refused.2.1] at answers; revert answers; decide) (fun failed => by rw [failed.1] at answers; revert answers; decide)
  obtain ⟨qn', isQuestion, n, again, toLoop, around, same⟩ := loop
  obtain rfl : qn = qn' := (List.mem_singleton.mp (one ▸ isQuestion)).symm
  obtain ⟨_, first, -⟩ := Relation.TransGen.head'_iff.mp around
  -- the reply shows each alias on the way
  have step {v w} (led : Dns.AnswerName qn full.answer qn.qclass v) (leads : LeadsOn p q qn v w) :
      Shows full.answer qn.qclass v w ∧ Dns.AnswerName qn full.answer qn.qclass w := by
    have shows := copied kept isQuestion zones answers led leads
    obtain ⟨c, mem, type, rclass, owner, t, rdata, there⟩ := id shows
    exact ⟨shows, .equiv _ _ (.cname c t mem rclass type rdata (.equiv _ _ led owner.symm) leads.notCname leads.notAny) there⟩
  have way {v w} (led : Dns.AnswerName qn full.answer qn.qclass v) (leads : Relation.ReflTransGen (LeadsOn p q qn) v w) :
      Relation.ReflTransGen (Shows full.answer qn.qclass) v w ∧ Dns.AnswerName qn full.answer qn.qclass w := by
    induction leads with
    | refl => exact ⟨.refl, led⟩
    | tail _ last ih => exact ⟨ih.1.tail (step ih.2 last).1, (step ih.2 last).2⟩
  have start := way (.question _ (eqv_refl _)) toLoop
  rcases answers with noError | denied
  · obtain ⟨m, before, last⟩ := Relation.TransGen.tail'_iff.mp around
    have round := way start.2 before
    exact rules.cname_loop qn isQuestion first.notCname first.notAny (loop_in start.1 (.tail' round.1 (step round.2 last).1) same) noError
  -- each name that the reply leads to has an alias
  · let Comes (v : Dns.Name) := ∃ e, Relation.ReflTransGen (LeadsOn p q qn) v e ∧ Dns.Name.Equiv e n
    have next {v} : Comes v → ∃ v' w, Dns.Name.Equiv v v' ∧ LeadsOn p q qn v' w ∧ Comes w := by
      rintro ⟨e, leads, atLoop⟩
      rcases Relation.ReflTransGen.cases_head leads with rfl | ⟨w, first, rest⟩
      · obtain ⟨w, first, rest⟩ := Relation.TransGen.head'_iff.mp around
        exact ⟨n, w, atLoop, first, again, rest, same⟩
      · exact ⟨v, w, eqv_refl _, first, e, rest, atLoop⟩
    have aliased {m} (led : Dns.AnswerName qn full.answer qn.qclass m) : ∃ v w, Dns.Name.Equiv m v ∧ LeadsOn p q qn v w ∧ Comes w := by
      induction led with
      | question m named =>
        obtain ⟨v, w, at_, leads⟩ := next ⟨n, toLoop, eqv_refl _⟩
        exact ⟨v, w, named.trans at_, leads⟩
      | cname c t mem _ type rdata _ _ _ ih =>
        obtain ⟨_, w, at_, leads, comes⟩ := ih
        obtain ⟨v, w', at', leads'⟩ := next comes
        exact ⟨v, w', (told_target kept is.tells one leads mem type rdata at_).trans at', leads'⟩
      | equiv m m' _ named ih =>
        obtain ⟨v, w, at_, leads⟩ := ih
        exact ⟨v, w, named.symm.trans at_, leads⟩
    have last : ∃ m, Dns.Run.LastName qn full.answer m := by
      rcases denied with denied | denied
      · obtain ⟨_, mem, m, last, -⟩ := rules.last_name.1 denied
        exact ⟨m, List.mem_singleton.mp (one ▸ mem) ▸ last⟩
      · obtain ⟨_, mem, m, last, -⟩ := rules.last_name.2 denied
        exact ⟨m, List.mem_singleton.mp (one ▸ mem) ▸ last⟩
    obtain ⟨m, led, last⟩ := last
    obtain ⟨v, w, at_, leads, -⟩ := aliased led
    obtain ⟨c, mem, type, rclass, owner, -⟩ := (step (.equiv _ _ led at_) leads).1
    exact last ⟨c, mem, type, rclass, owner.trans at_.symm⟩

/-! ## The server that runs -/

/-- The zones that a program loaded are well kept. -/
theorem well_kept {M Z R B O S X : Type} {MI : fictionet_engine_dns.responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {limits : fictionet_engine_dns.responder.Limits} {udp : Nat} {loads : Loads} {s : fictionet_engine_dns.responder.Server M Z R B O S X}
    (given : Given (engine MI) limits udp loads s) : WellKept (dataOf MI s).zones := by
  obtain ⟨_, good, -⟩ := (tables hlaw given).good
  refine ⟨good.zones, fun z mem z' mem' rclass n here there => ?_⟩
  obtain ⟨p, inUse, rfl⟩ := DnsResponderLookupExact.mem_zones MI s mem'
  exact zone_unique MI good mem p inUse rclass here there

end DnsLoaded
