import DnsEngine.Lemmas.Responder.Lookup.All.Message

/-! # The names that the reply leads to

The CNAMEs of the reply lead to the names that the query comes to, and to no others (`SaysAll.led`). When these are in no loop, there is none in the
reply (`SaysAll.no_loop`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n m : Dns.Name} {z : HeldZone} {x : Dns.RR}

theorem SaysAll.asked (all : SaysAll p q full qn) (reaches : Reaches p.zones q qn n) (speaks : SpeaksFor p.zones q qn z n)
    (asked : Asked .All qn z n x) : x ∈ full.answer := (all.answer x).mpr ⟨n, z, reaches, speaks, asked⟩

/-- A CNAME of the answer is the alias of its owner, and the query comes to the owner. -/
theorem SaysAll.followed (all : SaysAll p q full qn) (kept : WellKept p.zones) (mem : x ∈ full.answer) (type : x.type.val = Dns.RRType.cname)
    (notCname : qn.qtype.val ≠ Dns.RRType.cname) (notAny : qn.qtype.val ≠ Dns.RRType.any) :
    Reaches p.zones q qn x.name ∧ ∃ z, SpeaksFor p.zones q qn z x.name ∧ Followed qn z x.name x := by
  obtain ⟨_, z, reaches, speaks, asked⟩ := (all.answer x).mp mem
  have is := asked.followed (kept.rules z speaks.isZone) type notCname notAny
  have same := (followed_owner is).symm
  exact ⟨reaches.congr same, z, SpeaksFor.congr speaks same, is.congr same⟩

theorem SaysAll.led (all : SaysAll p q full qn) (kept : WellKept p.zones) :
    Dns.AnswerName qn full.answer qn.qclass n ↔ Reaches p.zones q qn n := by
  constructor
  · intro led
    induction led with
    | question _ same => exact .congr .start same.symm
    | cname x target mem _ type rdata _ notCname notAny =>
      obtain ⟨reaches, z, speaks, is⟩ := all.followed kept mem type notCname notAny
      exact reaches.next ⟨z, x, speaks, is, rdata⟩
    | equiv _ _ _ same ih => exact ih.congr same
  · rintro ⟨here, way, same⟩
    refine .equiv _ _ ?_ same
    clear same
    induction way with
    | refl => exact .question _ (eqv_refl _)
    | tail way leads ih =>
      obtain ⟨z, x, speaks, is, rdata⟩ := leads
      have rclass := (inAnswer_rclass (fun y mem => ((kept.rules z speaks.isZone).in_zone y mem).1) is.said).trans speaks.rclass
      exact .cname x _ (all.asked ⟨_, way, eqv_refl _⟩ speaks (.alias is)) rclass is.isCname rdata
        (.equiv _ _ ih (followed_owner is).symm) is.notCname is.notAny

/-- Each name of a chain in the answer leads to the end of the chain. -/
theorem SaysAll.chain (all : SaysAll p q full qn) (kept : WellKept p.zones) (notCname : qn.qtype.val ≠ Dns.RRType.cname)
    (notAny : qn.qtype.val ≠ Dns.RRType.any) {last : Dns.RR} {target : Dns.Name} (rdata : last.rdata = .cname target) :
    ∀ (chain : List Dns.RR) (n : Dns.Name), (∀ r ∈ chain ++ [last], r ∈ full.answer) → Dns.CnameChainFrom qn.qclass n (chain ++ [last]) →
      Relation.TransGen (LeadsTo p.zones q qn) n target ∧ ∀ r ∈ chain ++ [last], ∃ here,
        Relation.ReflTransGen (LeadsTo p.zones q qn) n here ∧ Dns.Name.Equiv here r.name ∧ Relation.TransGen (LeadsTo p.zones q qn) here target := by
  have first {r : Dns.RR} {n to_ : Dns.Name} (mem : r ∈ full.answer) (type : r.type.val = Dns.RRType.cname) (owner : Dns.Name.Equiv r.name n)
      (rdata : r.rdata = .cname to_) : LeadsTo p.zones q qn n to_ :=
    let ⟨_, z, speaks, is⟩ := all.followed kept mem type notCname notAny
    LeadsTo.congr ⟨z, r, speaks, is, rdata⟩ owner
  intro chain
  induction chain with
  | nil =>
    rintro n inside ⟨type, -, owner, -⟩
    have around := Relation.TransGen.single (first (inside last (by simp)) type owner rdata)
    exact ⟨around, fun r mem => List.mem_singleton.mp mem ▸ ⟨n, .refl, owner.symm, around⟩⟩
  | cons c rest ih =>
    rintro n inside ⟨type, -, owner, next, rdata', tail⟩
    have leads := first (inside c (by simp)) type owner rdata'
    obtain ⟨way, each⟩ := ih next (fun r mem => inside r (List.mem_cons_of_mem _ mem)) tail
    refine ⟨.head leads way, fun r mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨n, .refl, owner.symm, .head leads way⟩
    · obtain ⟨here, toHere, rest⟩ := each r mem
      exact ⟨here, .head leads toHere, rest⟩

theorem SaysAll.no_loop (all : SaysAll p q full qn) (kept : WellKept p.zones) (noLoop : ¬ Loops p.zones q qn)
    (notCname : qn.qtype.val ≠ Dns.RRType.cname) (notAny : qn.qtype.val ≠ Dns.RRType.any) : ¬ Dns.CnameLoopIn qn full.answer := by
  rintro ⟨chain, last, target, inside, isChain, rdata, r, mem, back⟩
  obtain ⟨here, way, isHere, around⟩ := (all.chain kept notCname notAny rdata chain qn.qname inside isChain).2 r mem
  exact noLoop ⟨here, target, way, around, back.symm.trans isHere.symm⟩

/-! ## The last name -/

/-- Where the way ends without an error, the RCODE is NOERROR. -/
theorem SaysAll.noError (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) (reaches : Reaches p.zones q qn n)
    (final : Final p.zones q qn n) (short : ¬ TooLong p.zones q qn n) (there : ¬ Gone p.zones q qn n) : full.rcode = Dns.Rcode.noError := by
  have same {m : Dns.Name} (reaches' : Reaches p.zones q qn m) (final' : Final p.zones q qn m) :=
    one_final kept isQuestion reaches' reaches final' final
  refine all.answers.resolve_right (not_or.mpr ⟨fun is => ?_, fun is => ?_⟩)
  · obtain ⟨_, reaches', gone⟩ := all.gone.mp is
    exact there (gone.congr (same reaches' (gone.final kept isQuestion)))
  · obtain ⟨_, reaches', long⟩ := all.tooLong.mp is
    exact short (long.congr (same reaches' (long.final kept isQuestion)))

/-- A name without an alias is the last one of the answer. -/
theorem SaysAll.last (all : SaysAll p q full qn) (kept : WellKept p.zones) (reaches : Reaches p.zones q qn n)
    (noAlias : ∀ {z x}, SpeaksFor p.zones q qn z n → InAnswer qn z n x → x.type.val ≠ Dns.RRType.cname) : Dns.Run.LastName qn full.answer n := by
  refine ⟨(all.led kept).mpr reaches, fun ⟨c, mem, type, _, owner⟩ => ?_⟩
  obtain ⟨_, z, -, speaks, asked⟩ := (all.answer c).mp mem
  have same := (cname_owner asked.said type).symm.trans owner
  exact noAlias (SpeaksFor.congr speaks same) (InAnswer.congr asked.said same) type

/-- A name that a zone speaks for makes the reply authoritative. -/
theorem SaysAll.authoritative (all : SaysAll p q full qn) (reaches : Reaches p.zones q qn n) (speaks : SpeaksFor p.zones q qn z n) :
    full.header.aa = true := by
  obtain ⟨_, way, same⟩ := reaches
  refine all.aa.mpr ?_
  rcases way.cases_head with rfl | ⟨_, ⟨z, _, speaks, _⟩, _⟩
  · exact ⟨z, SpeaksFor.congr speaks same.symm⟩
  · exact ⟨z, speaks⟩

/-- So does a zone that contains the name in the query. If it is not the one that speaks, the zone above it is (RFC 4035, section 3.1.4.1). -/
theorem SaysAll.aa_inside (all : SaysAll p q full qn) (one : q.question = [qn]) (isZone : z ∈ p.zones) (contains : z.1.Contains qn.qname)
    (rclass : z.2.1 = qn.qclass) : full.header.aa = true := by
  refine all.aa.mpr ?_
  by_cases child : Dns.Run.ParentDsAt p.zones q z ∧ Dns.Name.Equiv qn.qname z.1.origin
  · obtain ⟨⟨⟨_, isQuestion, ds, -⟩, above, isAbove, same, cut, isCut, atCut⟩, atOrigin⟩ := child
    obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
    exact ⟨above, isAbove, same.trans rclass, .inr ⟨ds, cut, isCut, atOrigin.trans atCut.symm⟩⟩
  · exact ⟨z, isZone, rclass, .inl ⟨contains, child⟩⟩

end DnsResponderFull
