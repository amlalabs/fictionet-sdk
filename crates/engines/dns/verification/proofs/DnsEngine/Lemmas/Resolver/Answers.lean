import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Top.Resolver.LookupShows

/-! # When a reply answers a query, field by field -/

open Aeneas.Std

set_option autoImplicit false

namespace DnsResolver

/-- The most octets a reply to `s` on the way `way` may have. -/
def offered (s : Sent) : Route → Nat
  | .udp _ _ => max 512 ((s.payload.map (·.val)).getD 512)
  | .tcp _ => 65535

private theorem paired {R : Dns.Question → Dns.Question → Prop} {q : Dns.Question} :
    ∀ {asked : List Dns.Question}, Dns.Pairwise₂ R [q] asked → ∃ other, asked = [other] ∧ R q other
  | [other], ⟨fits, _⟩ => ⟨other, rfl, fits⟩

/-- `m` has the ID of `s`, and its question: the letters of the name in the same case. On a
connection it may leave the question out (RFC 7766 7). -/
theorem answers_iff {s : Sent} {way : Route} {m : Dns.Message} {octets : Nat} {n : Dns.Name}
    (named : s.qname = n.flat) : Answers s way m octets ↔
      m.header.qr = true ∧ m.header.opcode = 0 ∧ m.header.id = DnsQueryWire.u16Fin s.id ∧
      octets ≤ offered s way ∧
      ((m.question = [] ∧ ∃ key, way = .tcp key) ∨ ∃ q, m.question = [q] ∧ q.qname.flat = s.qname ∧
        q.qtype = DnsQueryWire.u16Fin s.qtype ∧ q.qclass = DnsQueryWire.u16Fin s.qclass) := by
  have header : ∀ n, (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).header.id =
      DnsQueryWire.u16Fin s.id := fun n => Fin.ext <| by
    have := s.id.hBounds
    simp only [UScalarTy.numBits] at this
    simp only [DnsQueryWire.queryMessage, Dns.decodeHeader, Dns.be16_beBytes_two this, Dns.bits,
      DnsQueryWire.u16Fin, Nat.mod_eq_of_lt this]
  have query := fun n => (DnsQueryWire.queryMessage_header s.id n s.qtype s.qclass s.payload).qr
  constructor
  · rintro ⟨⟨n, -, fits⟩, opcode, letters, size⟩
    have asks : Dns.Pairwise₂ Dns.QuestionMatches
        (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).question m.question →
        ∃ q, m.question = [q] ∧ q.qname.flat = s.qname ∧
          q.qtype = DnsQueryWire.u16Fin s.qtype ∧ q.qclass = DnsQueryWire.u16Fin s.qclass := fun same => by
      obtain ⟨q, one, -, type_, class_⟩ := paired same
      exact ⟨q, one, letters q (by simp [one]), type_.symm, class_.symm⟩
    cases way with
    | udp host server =>
      obtain ⟨-, qr, -, -, -, id, same⟩ := fits
      exact ⟨qr, opcode, id.trans (header n), size, .inr (asks same)⟩
    | tcp key =>
      obtain ⟨qr, id, same⟩ := fits
      refine ⟨qr, opcode, id.trans (header n), size, ?_⟩
      by_cases none_ : m.question = []
      · exact .inl ⟨none_, key, rfl⟩
      · exact .inr (asks (same none_))
  · rintro ⟨qr, opcode, id, size, ⟨none_, key, rfl⟩ | ⟨q, one, letters, type_, class_⟩⟩
    · exact ⟨⟨n, named, qr, id.trans (header n).symm, fun some_ => absurd none_ some_⟩, opcode,
        by simp [none_], size⟩
    · refine ⟨⟨q.qname, letters.symm, ?_⟩, opcode, by simpa [one] using letters, size⟩
      have id := id.trans (header q.qname).symm
      have same : Dns.Pairwise₂ Dns.QuestionMatches
          (DnsQueryWire.queryMessage s.id q.qname s.qtype s.qclass s.payload).question m.question := by
        rw [one]
        exact ⟨⟨rfl, type_.symm, class_.symm⟩, trivial⟩
      cases way with
      | udp host server => exact ⟨query _, qr, rfl, rfl, rfl, id, same⟩
      | tcp key => exact ⟨qr, id, fun _ => same⟩

end DnsResolver
