import DnsEngine.Lemmas.Responder.Lookup.All.Finite
import DnsEngine.Lemmas.Responder.Lookup.Full.Final

/-! # The reply with all that a query leads to

`SaysAll` describes the reply that has every record that the query leads to. It may be longer than any message, and no server has to be able to send
it. There is always one (`exists_all`), as the records are finitely many. -/

open DnsResponderRun DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

/-- For the question `qn` of `q`, the message `full` has all that the server `p` has to say, and nothing else. -/
structure SaysAll (p : Dns.Run.Responder) (q full : Dns.Message) (qn : Dns.Question) : Prop where
  question : full.question = q.question
  cd : Dns.CdCopied q full
  ra : full.header.ra = false
  /-- The answer has the records of each name on the way, with no choice among those for ANY. -/
  answer : ∀ x, x ∈ full.answer ↔ (askedFor p.zones q qn .All).answer x
  /-- The authority section has the SOA of each zone on the way, and the NS records of each cut. The rules ask for the SOA only when there is nothing
  else to say, and do not mind it otherwise. -/
  authority : ∀ x, x ∈ full.authority ↔ ∃ n, Reaches p.zones q qn n ∧ InAuthority p.zones q qn n x
  additional : ∀ x, x ∈ full.additionalRRs ↔ Dns.UsableData p.zones p.held x ∧ InAdditional p.held (full.answer ++ full.authority) x
  noOpt : ∀ opt, .opt opt ∉ full.additional
  aa : full.header.aa = true ↔ ∃ z, SpeaksFor p.zones q qn z qn.qname
  answers : full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain
  tooLong : full.rcode = Dns.Rcode.yxDomain ↔ ∃ n, Reaches p.zones q qn n ∧ TooLong p.zones q qn n
  gone : full.rcode = Dns.Rcode.nxDomain ↔ ∃ n, Reaches p.zones q qn n ∧ Gone p.zones q qn n

/-- There is an RCODE for each way to end. -/
theorem one_rcode {long gone : Prop} (apart : long → ¬ gone) : ∃ rcode : Fin (2 ^ 4),
    (rcode.val = Dns.Rcode.noError ∨ rcode.val = Dns.Rcode.nxDomain ∨ rcode.val = Dns.Rcode.yxDomain) ∧
      (rcode.val = Dns.Rcode.yxDomain ↔ long) ∧ (rcode.val = Dns.Rcode.nxDomain ↔ gone) := by
  simp only [Dns.Rcode.noError, Dns.Rcode.nxDomain, Dns.Rcode.yxDomain]
  by_cases isLong : long
  · exact ⟨6, by simp, by simp [isLong], by simp [apart isLong]⟩
  · by_cases isGone : gone
    · exact ⟨3, by simp, by simp [isLong], by simp [isGone]⟩
    · exact ⟨0, by simp, by simp [isLong], by simp [isGone]⟩

theorem exists_all {p : Dns.Run.Responder} {q : Dns.Message} {qn : Dns.Question} (kept : WellKept p.zones) (formed : Formed p.zones)
    (isQuestion : qn ∈ q.question) (start : Short qn.qname) : ∃ full, SaysAll p q full qn := by
  classical
  have list {items : Set Dns.RR} (finite : items.Finite) : ∃ l : List Dns.RR, ∀ x, x ∈ l ↔ x ∈ items := ⟨finite.toFinset.toList, by simp⟩
  obtain ⟨answer, isAnswer⟩ := list (answer_finite (q := q) formed start .All)
  obtain ⟨authority, isAuthority⟩ := list (authority_finite (zones := p.zones) (q := q) (qn := qn))
  let additional := p.held.filter fun x => Dns.UsableData p.zones p.held x ∧ InAdditional p.held (answer ++ authority) x
  obtain ⟨rcode, answers, tooLong, gone⟩ := one_rcode (long := ∃ n, Reaches p.zones q qn n ∧ TooLong p.zones q qn n)
    (gone := ∃ n, Reaches p.zones q qn n ∧ Gone p.zones q qn n)
    fun ⟨_, reaches, long⟩ ⟨_, reaches', gone⟩ => one_error kept isQuestion reaches reaches' long gone
  let full : Dns.Message :=
    { header := { q.header with qr := true, aa := decide (∃ z, SpeaksFor p.zones q qn z qn.qname), ra := false, rcode }
      question := q.question, answer, authority, additional := additional.map .rr }
  have noOpt : ∀ opt, .opt opt ∉ full.additional := fun opt mem => by simp [full] at mem
  have code : full.rcode = rcode.val := by
    have : full.opt? = none := List.findSome?_eq_none_iff.mpr fun a mem => by
      cases a with
      | rr => rfl
      | opt opt => exact absurd mem (noOpt opt)
    rw [Dns.Message.rcode, this]
  refine ⟨full, rfl, rfl, rfl, isAnswer, isAuthority, fun x => ?_, noOpt, by simp [full], code ▸ answers, code ▸ tooLong, code ▸ gone⟩
  simp only [Dns.Message.additionalRRs, full, List.filterMap_map, additional]
  simpa [Function.comp_def] using fun usable _ => usable.1

end DnsResponderFull
