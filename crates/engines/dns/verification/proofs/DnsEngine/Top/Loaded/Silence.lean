import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Top.Loaded.Owes

/-! # A reply says when there is nothing to say

The aliases of a reply lead to one last name (`ByZones.one_end`). When the zone has nothing for a name that the reply leads to, that is the last one,
and the reply has the SOA of the zone (`ByZones.soa`; RFC 2308, section 3). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupNegative DnsResponderFull

set_option autoImplicit false

namespace DnsLoaded

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n m : Dns.Name} {minimalAny : Bool} {z : HeldZone} {x : Dns.RR}

/-- No CNAME of the answer is for the name `n`. -/
def NoAlias (answer : List Dns.RR) (cls : Fin (2 ^ 16)) (n : Dns.Name) : Prop :=
  ¬ ∃ c ∈ answer, c.type.val = Dns.RRType.cname ∧ c.rclass = cls ∧ Dns.Name.Equiv c.name n

/-- The names that a CNAME of the answer goes from and to, in the case that names are compared in. -/
def Goes (answer : List Dns.RR) (cls : Fin (2 ^ 16)) (one next : Dns.Name) : Prop :=
  ∃ c ∈ answer, c.type.val = Dns.RRType.cname ∧ c.rclass = cls ∧ c.name.canon = one ∧ ∃ t, c.rdata = .cname t ∧ t.canon = next

theorem goes_to {answer : List Dns.RR} {cls : Fin (2 ^ 16)} (led : Dns.AnswerName qn answer cls n) :
    Relation.ReflTransGen (Goes answer cls) qn.qname.canon n.canon := by
  induction led with
  | question n same => exact same ▸ .refl
  | cname c t mem rclass type rdata _ _ _ way => exact way.tail ⟨c, mem, type, rclass, rfl, t, rdata, rfl⟩
  | equiv _ _ _ same way => exact same ▸ way

/-- The reply leads to one last name. -/
theorem ByZones.one_end (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (led' : Dns.AnswerName qn full.answer qn.qclass m) (last : NoAlias full.answer qn.qclass n) (last' : NoAlias full.answer qn.qclass m) :
    Dns.Name.Equiv n m := by
  have one_way : Relator.RightUnique (Goes full.answer qn.qclass) := by
    rintro _ _ _ ⟨c, mem, type, -, rfl, t, rdata, rfl⟩ ⟨c', mem', type', -, same, t', rdata', rfl⟩
    obtain ⟨_, isQuestion, _, v, _, z, speaks, said⟩ := by_.tells.answer c mem
    obtain rfl := List.mem_singleton.mp (by_.one ▸ isQuestion)
    have is : Alias _ z v t c := ⟨said, type, rdata⟩
    exact (by_.one_target speaks is mem' type' rdata' (Eq.trans same is.owner)).symm
  have stays {v w : Dns.Name} (last : NoAlias full.answer qn.qclass v) (way : Relation.ReflTransGen (Goes full.answer qn.qclass) v.canon w.canon) :
      Dns.Name.Equiv v w :=
    way.cases_head.resolve_right fun ⟨_, ⟨c, mem, type, rclass, same, _⟩, _⟩ => last ⟨c, mem, type, rclass, same⟩
  exact (Relation.ReflTransGen.total_of_right_unique one_way (goes_to led) (goes_to led')).elim (stays last) fun way => (stays last' way).symm

/-- A record that answers, and that the query asks for by its TYPE, answers for its own name. -/
theorem said_at_owner {zones : List HeldZone} (rules : ZoneRules z.1 z.2.1 z.2.2) (one : q.question = [qn]) (speaks : SpeaksFor zones q qn z n)
    (said : InAnswer qn z n x) (wanted : Wanted qn x) : SpeaksFor zones q qn z x.name ∧ InAnswer qn z x.name x := by
  have at_ (owner : Dns.Name.Equiv x.name n) : SpeaksFor zones q qn z x.name ∧ InAnswer qn z x.name x :=
    ⟨SpeaksFor.congr speaks owner.symm, InAnswer.congr said owner.symm⟩
  cases said with
  | own _ owner | wildcard _ _ _ owner | synthesized _ _ owner => exact at_ owner
  | dname mem type below other =>
    have inZone := SpeaksFor.inside rules speaks (redirected_absent rules.dname_rules mem type below other)
    refine ⟨⟨speaks.isZone, speaks.rclass, .inl ⟨contains_up inZone.1 below (rules.in_zone x mem).2, ?_⟩⟩, .own mem (eqv_refl _) wanted⟩
    rintro ⟨⟨⟨_, isQuestion, ds, -⟩, -⟩, -⟩
    obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
    simp [Wanted, Dns.QuestionSelectsType, type, ds, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila, Dns.RRType.cname] at wanted

/-- The reply has no record for a name when the zone has none. -/
theorem ByZones.unsaid (by_ : ByZones p q full qn minimalAny) (speaks : SpeaksFor p.zones q qn z n) (silent : Silent qn z n) (mem : x ∈ full.answer)
    (owner : Dns.Name.Equiv x.name n) : ¬ Wanted qn x := fun wanted => by
  obtain ⟨_, isQuestion, _, _, _, z', speaks', said⟩ := by_.tells.answer x mem
  obtain rfl := List.mem_singleton.mp (by_.one ▸ isQuestion)
  obtain ⟨speaks', said⟩ := said_at_owner (by_.kept.rules z' speaks'.isZone) by_.one speaks' said wanted
  obtain rfl := one_speaker by_.kept isQuestion (SpeaksFor.congr speaks' owner) speaks
  exact silent.nothing x (InAnswer.congr said owner) owner

/-- When the zone has nothing for a name, the answer does not end with a record that the query asks for. -/
theorem ByZones.not_terminal (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (speaks : SpeaksFor p.zones q qn z n) (silent : Silent qn z n) : ¬ Dns.TerminalAnswer q full qn.qclass := fun terminal => by
  obtain ⟨x, mem, _, led', selects, last⟩ := terminal qn by_.isQuestion (.inl rfl)
  have notCname (mem : x ∈ full.answer) (owner : Dns.Name.Equiv x.name n) := by_.unsaid speaks silent mem owner (.inl selects)
  rcases last with isCname | last
  · -- the query asks for the CNAME, so the reply leads nowhere
    have asked {v} (led : Dns.AnswerName qn full.answer qn.qclass v) : Dns.Name.Equiv v qn.qname := by
      cases answerName_cases led with
      | question same => exact same
      | cname notCname notAny => exact (not_selects_cname notCname notAny isCname selects).elim
    exact notCname mem ((asked led').trans (asked led).symm)
  · refine notCname mem (by_.one_end led' led (fun ⟨c, mem, type, rclass, owner⟩ => last ⟨c, mem, rclass, type, owner⟩) ?_)
    exact fun ⟨c, mem, type, _, owner⟩ => by_.unsaid speaks silent mem owner (.inr type)

/-- The reply has the SOA of a zone that has nothing for a name. -/
theorem ByZones.soa (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n) (speaks : SpeaksFor p.zones q qn z n)
    (silent : Silent qn z n) (mem : x ∈ z.2.2) (type : x.type.val = Dns.RRType.soa) (atOrigin : Dns.Name.Equiv x.name z.1.origin) :
    CopyIn full.authority x := by
  have data := by_.kept.rules z speaks.isZone
  have rclass := (data.in_zone x mem).1
  obtain ⟨-, wild, negative, cut, -⟩ := by_.zones z speaks.isZone
  rcases speaks.here with inZone | ⟨ds, c, isCut, atCut⟩
  · have denied : full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.noError ∧ ¬ Dns.TerminalAnswer q full x.rclass := by
      by_cases has : Has z n
      · obtain ⟨_, _, found⟩ := by_.found led speaks inZone (fun y is => silent.nothing y is.said (followed_owner is)) has
        exact .inr ⟨found.noError, rclass ▸ speaks.rclass ▸ by_.not_terminal led speaks silent⟩
      · obtain ⟨absent, noStar⟩ := not_or.mp has
        exact .inl (((wild qn by_.isQuestion speaks.rclass.symm n (speaks.rclass ▸ led) inZone).2.1 absent silent.noDname).2.2.2.2 noStar).1
    obtain ⟨_, _, _, _, _, _, _, -, sent, isThere, same, -⟩ := negative x mem type atOrigin denied
      ⟨qn, by_.isQuestion, .inl (speaks.rclass.symm.trans rclass.symm), n, rclass ▸ speaks.rclass ▸ led, inZone,
        fun ⟨c, mem, type, _, owner⟩ => by_.unsaid speaks silent mem owner (.inr type)⟩
    exact ⟨sent, isThere, DnsResponderLookupSets.sameRR_symm same⟩
  -- a cut without DS records
  · obtain ⟨_, _, _, _, _, _, _, -, sent, isThere, same, -⟩ :=
      (cut qn by_.isQuestion ds speaks.rclass.symm n (speaks.rclass ▸ led) c isCut atCut).2.2.2 (fun ⟨a, held, _, isDs, owner⟩ =>
        silent.nothing a (.own held (owner.trans atCut.symm) (.inl (.inl (ds.trans isDs.symm)))) (owner.trans atCut.symm)) x mem type rclass atOrigin
    exact ⟨sent, isThere, DnsResponderLookupSets.sameRR_symm same⟩

/-- The reply has what each name asks for that it leads to. For ANY, when one RRset may stand for all, it has what a lookup puts there that
chooses the TYPE of this RRset (`rows`). -/
theorem ByZones.asks (by_ : ByZones p q full qn minimalAny) (led : Dns.AnswerName qn full.answer qn.qclass n)
    (formed : Formed p.zones) {any : fictionet_engine_dns.responder.write.AnyAnswer}
    (rows : minimalAny = true → qn.qtype.val = Dns.RRType.any → HasRows p q full qn any n) {use : Dns.RR → Prop}
    (addresses : Dns.AdditionalAddresses use full) (tried : HasTried any p.zones q qn n) : Asks (demandOf full) p.zones use q qn any n where
  answer z speaks x asked := by
    cases asked with
    | «alias» is => exact by_.alias led speaks is
    | row said owner ends selects chosen =>
      by_cases apart : minimalAny = true ∧ qn.qtype.val = Dns.RRType.any
      · exact rows apart.1 apart.2 z speaks x said owner chosen
      · exact by_.row led speaks apart said owner ends selects
    | dname mem type below other =>
      obtain ⟨_, rdata⟩ := formed.dname z speaks.isZone x mem type
      exact (by_.redirected led speaks mem type below other rdata).1
    | synthesized mem made owner => exact by_.synthesized led speaks mem made owner
  soa _ speaks silent _ mem type atOrigin := by_.soa led speaks silent mem type atOrigin
  referral z cut left y mem type owner := by
    obtain ⟨-, -, -, -, referral⟩ := by_.zones z left.isZone
    exact referral by_.answers qn by_.isQuestion left.rclass.symm n (left.rclass ▸ led) cut left.isCut left.below left.notDs left.noZone y mem
      ((by_.kept.rules z left.isZone).in_zone y mem).1 type owner
  addresses := demandOf_addresses addresses
  tried _ := tried

end DnsLoaded
