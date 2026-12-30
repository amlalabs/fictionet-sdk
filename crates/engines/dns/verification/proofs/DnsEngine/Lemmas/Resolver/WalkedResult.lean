import DnsEngine.Lemmas.Resolver.WalkedFault

/-! # What a walk through a reply gives to the program that asked -/

open Dns Dns.Resolver

set_option autoImplicit false

namespace DnsResolver

variable {q : Question} {m : Message} {k : Nat} {e : Name} {result : Result}

/-- The result that RFC 1034 asks for (5.2.1, 5.2.2 and 3.6.2). -/
def Right (q : Question) (m : Message) (result : Result) : Prop :=
  GeneralLookupResultRecommended q m result ∧ ResolverCnameLoopSignalledRecommended q m result

theorem right_nameError (code : m.rcode = Rcode.nxDomain) : Right q m .nameError :=
  ⟨⟨fun _ => rfl, fun _ other => absurd code other,
    fun fine => absurd (code.symm.trans fine) (by decide)⟩, fun _ _ => nofun⟩

private theorem EndsAt.none_matches (ends : EndsAt q m.answer k q.qname e)
    (bare : ∀ a ∈ m.answer, Name.Equiv a.name e → ¬ Selected q a) :
    ¬ ∃ a ∈ m.answer, QuestionMatchesRR q m.answer a := fun ⟨a, member, reached, selected⟩ =>
  bare a member (ends.holder member reached selected) selected

/-- The records at the end of the aliases are the data. -/
theorem EndsAt.right_data (code : m.rcode = Rcode.noError) (ends : EndsAt q m.answer k q.qname e)
    (reached : AnswerName q m.answer q.qclass e)
    (data : ∃ a ∈ m.answer, Name.Equiv a.name e ∧ Selected q a) {rs : List RR}
    (all : ∀ a, a ∈ rs ↔ a ∈ m.answer ∧ Name.Equiv a.name e ∧ Selected q a) :
    Right q m (.data rs) := by
  obtain ⟨a, member, at_, selected⟩ := data
  refine ⟨⟨fun other => absurd (code.symm.trans other) (by decide),
    fun other => absurd code other, fun _ => ⟨fun _ => ⟨fun loop => absurd loop ends.no_loop,
      fun _ => ⟨_, rfl, fun b => (all b).trans (and_congr_right fun member => ?_)⟩⟩,
      fun none_ => absurd ⟨a, member, .equiv _ _ reached at_.symm, selected⟩ none_⟩⟩,
    fun loop => absurd loop ends.no_loop⟩
  exact ⟨fun ⟨at_, selected⟩ => ⟨.equiv _ _ reached at_.symm, selected⟩,
    fun ⟨reached, selected⟩ => ⟨ends.holder member reached selected, selected⟩⟩

/-- With an SOA record, or without an NS record, the end of the aliases has no such data
(RFC 2308 2.2). -/
theorem EndsAt.right_noData (code : m.rcode = Rcode.noError) (ends : EndsAt q m.answer k q.qname e)
    (reached : AnswerName q m.answer q.qclass e)
    (bare : ∀ a ∈ m.answer, Name.Equiv a.name e → ¬ Selected q a) (last : Last q m.answer e)
    (signs : Has q.qclass RRType.soa m.authority ∨ ¬ Has q.qclass RRType.ns m.authority) :
    Right q m .dataNotFound := by
  have none_ := ends.none_matches bare
  have denied : Denies ⟨m.header, [q], [], [], []⟩ m e q.qclass (.noData q.qtype) := by
    refine ⟨code, fun terminal => ?_, signs, q, by simp, rfl, rfl, reached, ?_⟩
    · obtain ⟨a, member, cls, at_, selected, -⟩ := terminal q (by simp) (.inl rfl)
      exact none_ ⟨a, member, at_, .inr cls, selected⟩
    · rintro ⟨a, member, kind, cls, at_⟩
      exact (link_counts kind cls).elim (bare a member at_) (last a member at_)
  exact ⟨⟨fun other => absurd (code.symm.trans other) (by decide), fun other => absurd code other,
    fun _ => ⟨fun some_ => absurd some_ none_, fun _ => ⟨fun _ => rfl,
      fun other => absurd ⟨e, denied⟩ other⟩⟩⟩, fun _ _ => nofun⟩

/-- Aliases without an end are a loop, and a temporary failure. -/
theorem Way.right_loop (code : m.rcode = Rcode.noError)
    (way : Way q m.answer (m.answer.length + 1) q.qname e) : Right q m .temporaryFailure :=
  ⟨⟨fun other => absurd (code.symm.trans other) (by decide), fun _ _ => rfl,
    fun _ => ⟨fun _ => ⟨fun _ => rfl, fun other => absurd way.loop other⟩,
      fun _ => ⟨fun ⟨_, _, _, _, _, asked, _, _, reached, noAlias⟩ => by
        obtain rfl := List.mem_singleton.1 asked
        obtain ⟨_, ⟨a, member, at_, follow, -⟩, -⟩ := way.reached reached
        exact absurd ⟨a, member, follow.kind, follow.class, at_⟩ noAlias, fun _ => rfl⟩⟩⟩,
    fun _ _ => nofun⟩

/-- The end of at least one alias, for which the reply has neither data nor an SOA record, is
where the lookup goes on. -/
theorem Way.leadsTo (code : m.rcode = Rcode.noError)
    (way : Way q m.answer (k + 1) q.qname e)
    (bare : ∀ a ∈ m.answer, Name.Equiv a.name e → ¬ Selected q a) (last : Last q m.answer e)
    (noSoa : ¬ Has q.qclass RRType.soa m.authority) : LeadsTo q q.qname m e := by
  have ends : EndsAt q m.answer (k + 1) q.qname e := ⟨e, rfl, last, way⟩
  obtain ⟨chain, final, inside, chained, leads, -⟩ := way.chain
  cases way with
  | on alias_ _ =>
  obtain ⟨_, -, -, follow, -⟩ := alias_.link
  refine ⟨follow.notAlias, follow.notAny, code, ends.none_matches bare,
    fun loop => ends.no_loop ⟨follow.notAlias, follow.notAny, loop⟩, noSoa,
    ⟨chain, final, inside, chained, leads⟩, ?_⟩
  rintro ⟨a, member, kind, cls, at_⟩
  exact last a member at_ ⟨kind, cls, follow.notAlias, follow.notAny⟩

end DnsResolver
