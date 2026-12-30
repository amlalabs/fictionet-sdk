import DnsEngine.Lemmas.Resolver.WalkedFault

/-! # Which walks go on at a new name -/

open Dns Dns.Resolver

set_option autoImplicit false

namespace DnsResolver

variable {q : Question} {m : Message} {t : Name}

/-- A reply that leads on has an alias for the name asked. -/
private theorem LeadsTo.starts (leads : LeadsTo q q.qname m t) :
    ∃ a ∈ m.answer, Name.Equiv a.name q.qname ∧ Followed q a := by
  obtain ⟨notAlias, notAny, -, -, -, -, ⟨chain, last, inside, chained, -⟩, -⟩ := leads
  cases chain with
  | nil => exact ⟨last, inside _ (by simp), chained.2.2.1, chained.1, chained.2.1, notAlias, notAny⟩
  | cons a chain =>
    exact ⟨a, inside _ (by simp), chained.2.2.1, chained.1, chained.2.1, notAlias, notAny⟩

/-- The walk goes on at a new name when the reply leads there and is no fault for an alias with
two targets. -/
theorem Walked.leads {found : fictionet_engine_dns.message.Found} (walked : Walked q m found)
    (leads : LeadsTo q q.qname m t) (one : found = .Bizarre → OneCanonical q q.qname m) :
    ∃ nm, found = .LeadsTo nm := by
  obtain ⟨a₀, member₀, at₀, follow₀⟩ := leads.starts
  obtain ⟨-, -, -, none_, noLoop, noSoa, -, -⟩ := leads
  cases found with
  | LeadsTo nm => exact ⟨nm, rfl⟩
  | NameError => exact walked.elim
  | Data nm =>
    obtain ⟨k, e, way, -, ⟨a, member, at_, selected⟩, -⟩ := walked
    exact absurd ⟨a, member, .equiv _ _ (way.answerName (.question _ rfl)) at_.symm, selected⟩ none_
  | NoData =>
    obtain ⟨k, e, way, ⟨-, last⟩, soa | ⟨rfl, -⟩⟩ := walked
    · exact absurd soa noSoa
    · cases way
      exact absurd follow₀ (last a₀ member₀ at₀)
  | Loop =>
    obtain ⟨e, way⟩ := walked
    exact absurd way.loop.2.2 noLoop
  | Bizarre =>
    rcases walked with ⟨k, e, way, a, isA, b, isB, atA, atB, follow, selected | ⟨follow', differ⟩⟩ |
      ⟨⟨-, last⟩, -⟩
    · exact absurd ⟨b, isB, .equiv _ _ (way.answerName (.question _ rfl)) atB.symm, selected⟩ none_
    · exact absurd (one rfl a isA b isB follow.kind follow'.kind follow.class follow'.class
        (.equiv _ _ (way.answerName (.question _ rfl)) atA.symm) (atA.trans atB.symm)) differ
    · exact absurd follow₀ (last a₀ member₀ at₀)

end DnsResolver
