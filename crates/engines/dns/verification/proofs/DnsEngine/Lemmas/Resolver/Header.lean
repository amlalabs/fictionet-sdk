import DnsEngine.Lemmas.Resolver.FullRcode
import DnsEngine.Lemmas.Resolver.OverRows

/-! # What the header and the OPT record of a read message say -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- A read message has the header that the spec reads from its octets, and as many questions
as it says. -/
theorem ReadFrom.header {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) : m.header = Dns.decodeHeader wire(msg.octets.val) ∧
      m.question.length = Dns.be16 wire(msg.octets.val) 4 :=
  read.holds.same ▸ (DnsResponderOverflow.decode_header _ _ read.2).2

theorem truncated_ok {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) : message.Message.truncated msg = ok m.header.tc := by
  obtain ⟨second, reads, isSecond⟩ := octet_reads msg.octets 2#usize
  have shifted : second.val >>> 1 = second.val / 2 := Nat.shiftRight_eq_div_pow ..
  refine (ok_of_spec (Q := (· = m.header.tc)) ?_).elim fun _ ⟨run, is_⟩ => is_ ▸ run
  simp only [message.Message.truncated, reads, bind_ok, read.header.1, Dns.decodeHeader]
  step*

theorem response_ok {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) : message.Message.response msg = ok m.header.qr := by
  obtain ⟨second, reads, isSecond⟩ := octet_reads msg.octets 2#usize
  have most := second.hBounds
  simp only [UScalarTy.numBits] at most
  simp only [message.Message.response, reads, bind_ok, read.header.1, Dns.decodeHeader]
  refine congrArg ok (Bool.eq_iff_iff.2 ?_)
  rw [decide_eq_true_iff, beq_iff_eq, ge_iff_le, UScalar.le_equiv,
    ← show second.val = Dns.octet _ 2 from isSecond]
  change 128 ≤ second.val ↔ _
  omega

theorem opcode_ok {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) :
    ∃ code, message.Message.opcode msg = ok code ∧ code.val = m.header.opcode.val := by
  obtain ⟨second, reads, isSecond⟩ := octet_reads msg.octets 2#usize
  refine ok_of_spec ?_
  simp only [message.Message.opcode, reads, bind_ok, read.header.1, Dns.decodeHeader, Dns.bits]
  step*

/-- What `full_rcode_eq` and `opt_ttl_eq` ask of the rows. -/
private theorem additional_rows {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) : msg.additionals.val = m.additional.length ∧
      (∀ (k : Nat) a, m.additional[k]? = some a → ∃ row,
        msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row ∧
          IsAdditional row a) ∧
      msg.answers.val + msg.authorities.val + msg.additionals.val ≤ Usize.max := by
  obtain ⟨-, -, answers, authorities, additionals, left, table, isAnswers, isAuthorities,
    isAdditionals, -, -, rows⟩ := read_rows read
  have most := msg.records.property
  simp only [table, List.length_append] at most
  exact ⟨isAdditionals ▸ rows.length_eq, fun k a at_ => by
    simpa [isAnswers, isAuthorities] using row_at table rows at_, by omega⟩

theorem full_rcode_ok {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) :
    ∃ code, message.Message.full_rcode msg = ok code ∧ code.val = m.rcode :=
  have ⟨count, rows, fits⟩ := additional_rows read
  full_rcode_eq read.header.1 count rows fits

theorem has_opt_ok {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) : message.Message.has_opt msg = ok m.opt?.isSome := by
  have ⟨count, rows, fits⟩ := additional_rows read
  obtain ⟨ttl, run, value⟩ := opt_ttl_eq count rows fits
  have same := congrArg Option.isSome value
  simp only [Option.isSome_map] at same
  simp only [message.Message.has_opt, run, bind_ok, ← same]
  rfl

end DnsResolver
