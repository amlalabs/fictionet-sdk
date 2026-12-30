import DnsEngine.Lemmas.Resolver.FullRcode
import DnsEngine.Lemmas.Resolver.Walked

/-! # What `Message::found` answers, by the walk through the reply -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

theorem found_walked {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) {q : Question} {n : Dns.Name} (valid : n.Valid)
    (named : DnsQueryWire.nameOf q = Dns.Name.flat n)
    (code : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain) :
    ∃ found, message.Message.found msg q = ok found ∧
      (m.rcode = Dns.Rcode.nxDomain → found = .NameError) ∧
      (m.rcode = Dns.Rcode.noError → Walked (askedAt q n) m found) := by
  obtain ⟨rfl, short, answers, authorities, additionals, left, table, isAnswers, isAuthorities,
    isAdditionals, answerRows, authorityRows, additionalRows⟩ := read_rows read
  have most := msg.records.property
  simp only [table, List.length_append] at most
  obtain ⟨rcode, isRcode, sameCode⟩ := full_rcode_eq
    (DnsResponderQuery.decoded_header _ _ _ read.2).2 (isAdditionals ▸ additionalRows.length_eq)
    (fun k a at_ => by
      simpa [isAnswers, isAuthorities] using row_at table additionalRows at_) (by omega)
  rcases code with fine | none_
  swap
  · refine ⟨.NameError, ?_, fun _ => rfl, fun fine => absurd (none_.symm.trans fine) (by decide)⟩
    simp only [message.Message.found, isRcode, bind_ok]
    exact ite_eq_left (UScalar.eq_of_val_eq (by rw [sameCode, none_]; rfl))
  obtain ⟨found, run, walked⟩ := follow_walked (q := q) (m := m) short
    ⟨valid, by rw [DnsEffect.Names.nameBytes_val]; exact named⟩
    (isAnswers ▸ answerRows.length_eq)
    (fun k a at_ => by
      simpa using row_at (front := []) (by simpa [List.append_assoc] using table) answerRows at_)
    (isAuthorities ▸ authorityRows.length_eq)
    (fun k a at_ => by
      rw [← isAnswers]
      exact row_at (by simpa [List.append_assoc] using table) authorityRows at_)
    (by omega)
  refine ⟨found, ?_, fun none_ => absurd (fine.symm.trans none_) (by decide), fun _ => walked⟩
  simp only [message.Message.found, isRcode, bind_ok]
  rwa [ite_eq_right fun three => ?_]
  rw [three, fine] at sameCode
  exact absurd sameCode (by decide)

end DnsResolver
