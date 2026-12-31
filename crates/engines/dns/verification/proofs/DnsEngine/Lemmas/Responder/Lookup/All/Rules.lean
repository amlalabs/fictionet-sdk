import DnsEngine.Lemmas.Responder.Lookup.All.Node

/-! # The reply keeps the rules of each zone

For each name on the way, the zone that has it asks for its records (`SaysAll.name_rules`), and says what the reply is to be when it has none
(`SaysAll.absent_part`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupExact

set_option autoImplicit false

namespace DnsResponderFull

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n : Dns.Name} {z : HeldZone} {x : Dns.RR}

/-- What a DNAME above the name asks for (RFC 6672, sections 2.2 and 3.2). -/
theorem SaysAll.dname_part (all : SaysAll p q full qn) (kept : WellKept p.zones) (reaches : Reaches p.zones q qn n)
    (speaks : SpeaksFor p.zones q qn z n) : DnamePart z.1 z.2.1 z.2.2 full qn n := by
  intro _ d mem rclass type _ below other target rdata
  have aa := all.authoritative reaches speaks
  have dname_in : ∃ x ∈ full.answer, Dns.SameRR x d := ⟨d, all.asked reaches speaks (.dname mem type below other), DnsResponderStore.sameRR_refl d⟩
  refine ⟨fun long => ⟨all.tooLong.mpr ⟨n, reaches, z, speaks, d, mem, type, below, other, target, rdata, long⟩, aa, dname_in⟩,
    fun to_ moved => ⟨?_, aa, dname_in, ⟨n, 5, z.2.1, d.ttlRaw, .cname to_⟩, ?_⟩⟩
  · refine all.answers.imp id (Or.imp id fun denied => .inl ⟨denied, ?_⟩)
    -- the DNAME that makes the last name too long is in the answer
    obtain ⟨m, reaches', z', speaks', d', mem', type', below', other', target', rdata', long⟩ := all.tooLong.mp denied
    have sent := all.asked reaches' speaks' (.dname mem' type' below' other')
    have rclass' := ((kept.rules z' speaks'.isZone).in_zone d' mem').1.trans (speaks'.rclass.trans speaks.rclass.symm)
    exact ⟨d', sent, type', rclass', m, speaks.rclass ▸ (all.led kept).mpr reaches', below', other', target', rdata', long⟩
  · have made : Dns.CnameSynthesizable d ⟨n, 5, z.2.1, d.ttlRaw, .cname to_⟩ :=
      ⟨type, rfl, rclass.symm, target, to_, rdata, rfl, to_, moved, eqv_refl _⟩
    exact ⟨all.asked reaches speaks (.synthesized mem made (eqv_refl _) rfl), eqv_refl _, made, rfl⟩

theorem SaysAll.name_rules (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) (reaches : Reaches p.zones q qn n)
    (speaks : SpeaksFor p.zones q qn z n) : NameRules z.1 z.2.1 z.2.2 qn full n := by
  have rules := kept.rules z speaks.isZone
  have own {a : Dns.RR} (held : a ∈ z.2.2) (owner : Dns.Name.Equiv a.name n) := Source.own (qn := qn) rules (exists_of_owner rules held owner)
  refine
    { exists_not_denied := fun exists_ terminal => ?_
      cname_copied := fun _ _ _ c held _ owner type notBeside =>
        ⟨c, all.copied kept reaches speaks (own held owner) held owner (.inr type) fun _ => notBeside, DnsResponderStore.sameRR_refl c⟩
      noerror_selected := fun _ terminal => ?_
      beside_no_cname := fun _ beside x mem _ owner => ?_
      dname_part := all.dname_part kept reaches speaks }
  · simp [all.answered kept isQuestion reaches speaks (.inl exists_) (.own rules exists_) terminal, Dns.Rcode.noError, Dns.Rcode.nxDomain,
      Dns.Rcode.yxDomain]
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    intro a held _ owner selects
    exact ⟨a, all.asked reaches speaks (.row (.own held owner (.inl selects)) owner ((own held owner).not_followed rules terminal) selects nofun),
      DnsResponderStore.sameRR_refl a⟩
  · obtain ⟨-, a, held, -, atName, -⟩ := id beside
    exact all.no_cname kept isQuestion speaks (own held atName) beside mem owner

/-- What the reply is for a name that the zone does not have (RFC 1034, section 4.3.3). -/
theorem SaysAll.absent_part (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) (reaches : Reaches p.zones q qn n)
    (speaks : SpeaksFor p.zones q qn z n) (minimalAny : Bool) : AbsentPart z.1 z.2.1 z.2.2 full qn n minimalAny := by
  intro absent noDname
  have rules := kept.rules z speaks.isZone
  have star {source : Dns.Name} (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n source) := Source.star (qn := qn) rules covers
  have answered {source : Dns.Name} (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n source) :=
    all.answered kept isQuestion reaches speaks (.inr ⟨_, covers⟩) (star covers)
  have denied {rcode : Nat} (is : rcode = Dns.Rcode.noError) : rcode ≠ Dns.Rcode.nxDomain ∧ rcode ≠ Dns.Rcode.yxDomain := by
    rw [is]; decide
  have copied {source : Dns.Name} (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n source) {a : Dns.RR} (held : a ∈ z.2.2)
      (owner : Dns.Name.Equiv a.name source) (wanted : Wanted qn a)
      (notBeside : a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers z.2.1 z.2.2 qn.qtype.val source) :
      ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n } :=
    ⟨_, all.copied kept reaches speaks (star covers) held owner wanted notBeside, DnsResponderStore.sameRR_refl _⟩
  refine ⟨fun ⟨source, covers, terminal⟩ => denied (answered covers terminal), fun source covers _ => ?_, fun source covers _ beside x mem _ owner =>
    all.no_cname kept isQuestion speaks (star covers) beside mem owner, fun source covers other _ _ c held _ owner type =>
    copied covers held owner (.inr type) fun _ beside => ?_, fun noStar => ?_⟩
  · split_ifs with minimal
    · rintro ⟨a, held, rclass, owner, wanted, notBeside⟩
      refine ⟨a.type.val, ⟨a, held, rclass, owner, rfl⟩, fun b held' _ owner' type => ?_⟩
      rw [← type] at wanted notBeside
      exact copied covers held' owner' wanted notBeside
    · exact fun a held _ owner wanted notBeside => copied covers held owner wanted notBeside
  · have := denied (answered covers (.inr (.inr (.inr beside))))
    exact other.elim this.1 this.2
  · exact ⟨all.gone.mpr ⟨n, reaches, z, speaks, absent, noStar, noDname⟩, all.authoritative reaches speaks⟩

/-- A record of the reply whose owner is in a zone and exists there is a record of that zone, or the alias that its DNAME gives. -/
theorem SaysAll.from_zone (all : SaysAll p q full qn) (kept : WellKept p.zones) (one : q.question = [qn]) (mem : x ∈ full.answer) :
    ProvE p.zones q x := by
  intro z isZone rclass contains notChild exists_
  obtain ⟨n, z', -, speaks, asked⟩ := (all.answer x).mp mem
  have isQuestion : qn ∈ q.question := by simp [one]
  have rules := kept.rules z' speaks.isZone
  have cls : z.2.1 = z'.2.1 := rclass.trans (inAnswer_rclass (fun y mem => (rules.in_zone y mem).1) asked.said)
  have same (owner : Dns.Name.Equiv x.name n) : z = z' :=
    one_speaker kept isQuestion ⟨isZone, cls.trans speaks.rclass, .inl ⟨contains, notChild⟩⟩ (SpeaksFor.congr speaks owner.symm)
  cases asked.said with
  | own mem owner => exact .inl ⟨x, same owner ▸ mem, DnsResponderStore.sameRR_refl x⟩
  | wildcard _ covers _ owner => exact absurd (DnsResponderLookupNegative.nameExists_congr owner (same owner ▸ exists_)) covers.2.1
  | dname mem _ below other =>
    obtain rfl := kept.apart z isZone z' speaks.isZone cls x.name contains
      (SpeaksFor.contains_above rules speaks below other (rules.in_zone x mem).2)
    exact .inl ⟨x, mem, DnsResponderStore.sameRR_refl x⟩
  | synthesized mem made owner => exact .inr ⟨_, same owner ▸ mem, made⟩

end DnsResponderFull
