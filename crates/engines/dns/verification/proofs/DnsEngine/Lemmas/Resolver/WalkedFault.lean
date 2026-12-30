import DnsEngine.Lemmas.Resolver.FlatName
import DnsEngine.Lemmas.Resolver.Walked
import DnsEngine.Lemmas.Resolver.WayEnds
import DnsEngine.Top.Resolver.LookupShows

/-! # Which walks through a reply show a fault of its server -/

open Dns Dns.Resolver

set_option autoImplicit false

namespace DnsResolver

variable {q : Question} {m : Message} {k : Nat} {v e t : Name}

/-- The reply holds nothing for the name asked, and names other servers. -/
def Referral (q : Question) (m : Message) : Prop :=
  (¬ ∃ a ∈ m.answer, QuestionMatchesRR q m.answer a ∨
    (a.type.val = RRType.cname ∧ a.rclass = q.qclass) ∧ Name.Equiv a.name q.qname) ∧
  ¬ Has q.qclass RRType.soa m.authority ∧ Has q.qclass RRType.ns m.authority

/-- A whole reply without an error is a fault if some name it leads to is odd, or if it is a
referral. -/
theorem fault_iff {s : Sent} (valid : q.qname.Valid) (asks : s.qname = Name.flat q.qname)
    (plain : s.payload = none) (whole : m.header.tc = false) (code : m.rcode = Rcode.noError) :
    Fault q s m ↔ (∃ v, AnswerName q m.answer q.qclass v ∧ Odd q m.answer v) ∨ Referral q m := by
  have notNx : m.rcode ≠ Rcode.nxDomain := by rw [code]; decide
  constructor
  · rintro ⟨n, asks', -, -, -, fault⟩
    obtain rfl := flat_valid valid (asks'.symm.trans asks)
    rcases fault with
      other | ⟨notAlias, notAny, two | ⟨a, isA, b, isB, holds, -, link, same⟩⟩ | silent
    · exact absurd code other
    · simp only [OneCanonical] at two
      push Not at two
      obtain ⟨a, isA, b, isB, kindA, kindB, clsA, clsB, reached, same, differ⟩ := two
      exact .inl ⟨a.name, reached, a, isA, b, isB, rfl, same.symm, ⟨kindA, clsA, notAlias, notAny⟩,
        .inr ⟨⟨kindB, clsB, notAlias, notAny⟩, fun ⟨t, u, isT, isU, equal⟩ =>
           differ t u isT isU equal⟩⟩
    · exact .inl ⟨a.name, holds.1, b, isB, a, isA, same, rfl, ⟨link.1, link.2, notAlias, notAny⟩,
        .inl holds.2⟩
    · exact .inr silent
  · intro fault
    refine ⟨q.qname, asks, whole, notNx, fun refuses => refuses.1 plain, .inr ?_⟩
    rcases fault with ⟨v, reached, a, isA, b, isB, atA, atB, follow, odd⟩ | silent
    · refine .inl ⟨follow.notAlias, follow.notAny, ?_⟩
      rcases odd with selected | ⟨follow', differ⟩
      · exact .inr ⟨b, isB, a, isA, ⟨.equiv _ _ reached atB.symm, selected⟩,
          fun link => selected.not_followed ⟨link.1, link.2, follow.notAlias, follow.notAny⟩,
          ⟨follow.kind, follow.class⟩, atA.trans atB.symm⟩
      · exact .inl fun one => differ (one a isA b isB follow.kind follow'.kind follow.class
          follow'.class (.equiv _ _ reached atA.symm) (atA.trans atB.symm))
    · exact .inr silent

/-- Nothing is odd at a name with one alias, or with none that counts. -/
private theorem not_odd (settled : Last q m.answer v ∨ ∃ t, Alias q m.answer v t) :
    ¬ Odd q m.answer v := by
  rintro ⟨a, isA, b, isB, atA, atB, follow, odd⟩
  rcases settled with last | ⟨t, alias_⟩
  · exact last a isA atA follow
  rcases odd with selected | ⟨follow', differ⟩
  · exact alias_.bare b isB atB selected
  · obtain ⟨t, isT, sameT⟩ := alias_.one a isA atA follow
    obtain ⟨u, isU, sameU⟩ := alias_.one b isB atB follow'
    exact differ ⟨t, u, isT, isU, sameT.trans sameU.symm⟩

private theorem EndsAt.settled (ends : EndsAt q m.answer k q.qname e)
    (reached : AnswerName q m.answer q.qclass v) :
    Last q m.answer v ∨ ∃ t, Alias q m.answer v t := by
  obtain ⟨_, _, _, last, way⟩ := ends.reached reached
  cases way with
  | here => exact .inl last
  | on alias_ _ => exact .inr ⟨_, alias_⟩

private theorem Alias.not_referral (alias_ : Alias q m.answer q.qname t) : ¬ Referral q m := by
  rintro ⟨nothing, -⟩
  obtain ⟨a, member, at_, follow, -⟩ := alias_.link
  exact nothing ⟨a, member, .inr ⟨⟨follow.kind, follow.class⟩, at_⟩⟩

/-- A CNAME of the class is asked for, or followed. -/
theorem link_counts {a : RR} (kind : a.type.val = RRType.cname) (cls : a.rclass = q.qclass) :
    Selected q a ∨ Followed q a := by
  by_cases notAlias : q.qtype.val = RRType.cname
  · exact .inl ⟨.inr cls, .inl (notAlias.trans kind.symm)⟩
  by_cases notAny : q.qtype.val = RRType.any
  · exact .inl ⟨.inr cls, .inr (.inl notAny)⟩
  · exact .inr ⟨kind, cls, notAlias, notAny⟩

/-- The walk answers `Bizarre` for a fault, and only then. -/
theorem Walked.fault {found : fictionet_engine_dns.message.Found} (walked : Walked q m found) :
    found = .Bizarre ↔
      (∃ v, AnswerName q m.answer q.qclass v ∧ Odd q m.answer v) ∨ Referral q m := by
  have fine {found : fictionet_engine_dns.message.Found} (other : found ≠ .Bizarre)
      (settled : ∀ v, AnswerName q m.answer q.qclass v →
        Last q m.answer v ∨ ∃ t, Alias q m.answer v t) (answers : ¬ Referral q m) :
      found = .Bizarre ↔
        (∃ v, AnswerName q m.answer q.qclass v ∧ Odd q m.answer v) ∨ Referral q m :=
    iff_of_false other fun
      | .inl ⟨v, reached, odd⟩ => not_odd (settled v reached) odd
      | .inr referral => answers referral
  cases found with
  | Data nm =>
    obtain ⟨k, e, way, -, ⟨a, member, at_, selected⟩, last⟩ := walked
    exact fine nofun (fun _ => EndsAt.settled ⟨e, rfl, last, way⟩) fun referral => referral.1
      ⟨a, member, .inl ⟨.equiv _ _ (way.answerName (.question _ rfl)) at_.symm, selected⟩⟩
  | NameError => exact walked.elim
  | NoData =>
    obtain ⟨k, e, way, ⟨-, last⟩, signs⟩ := walked
    exact fine nofun (fun _ => EndsAt.settled ⟨e, rfl, last, way⟩) fun referral =>
      signs.elim referral.2.1 fun none => none.2 referral.2.2
  | Loop =>
    obtain ⟨e, way⟩ := walked
    refine fine nofun (fun _ reached => .inr (way.reached reached)) ?_
    cases way with | on alias_ _ => exact alias_.not_referral
  | LeadsTo nm =>
    obtain ⟨k, e, way, -, ⟨-, last⟩, -⟩ := walked
    refine fine nofun (fun _ => EndsAt.settled ⟨e, rfl, last, way⟩) ?_
    cases way with | on alias_ _ => exact alias_.not_referral
  | Bizarre =>
    refine iff_of_true rfl ?_
    rcases walked with ⟨k, e, way, odd⟩ | ⟨⟨bare, last⟩, signs⟩
    · exact .inl ⟨e, way.answerName (.question _ rfl), odd⟩
    refine .inr ⟨?_, signs⟩
    have ends : EndsAt q m.answer 0 q.qname q.qname := ⟨_, rfl, last, .here _⟩
    rintro ⟨a, member, ⟨reached, selected⟩ | ⟨link, at_⟩⟩
    · exact bare a member (ends.holder member reached selected) selected
    · exact (link_counts link.1 link.2).elim (bare a member at_) (last a member at_)

end DnsResolver
