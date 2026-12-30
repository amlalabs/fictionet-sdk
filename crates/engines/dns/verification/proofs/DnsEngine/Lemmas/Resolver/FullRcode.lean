import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Lemmas.Resolver.Octets
import DnsEngine.Lemmas.Resolver.ReadRows

/-! # The RCODE with its extension (RFC 6891 6.1.3) -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- `opt_ttl` gives the TTL field of the first OPT record. -/
private theorem opt_ttl_loop_eq {records : Slice message.RecordAt} {last : Usize}
    {additional : List Dns.AdditionalRecord} {i : Usize}
    (stop : last.val = i.val + additional.length)
    (rows : ∀ (k : Nat) a, additional[k]? = some a →
      ∃ row, records.val[i.val + k]? = some row ∧ IsAdditional row a) :
    ∃ ttl, message.Message.opt_ttl_loop records i last = ok ttl ∧
      ttl.map (·.val / 2 ^ 24) = (additional.findSome? fun
        | .opt o => some o
        | .rr _ => none).map (·.extendedRcode.val) := by
  induction additional generalizing i with
  | nil =>
    refine ⟨none, ?_, rfl⟩
    rw [message.Message.opt_ttl_loop.eq_def, ite_eq_right (by simp at stop; scalar_tac)]
  | cons a additional ih =>
    simp only [List.length_cons] at stop
    obtain ⟨row, isRow, is_⟩ := rows 0 a rfl
    rw [message.Message.opt_ttl_loop.eq_def, ite_eq_left (by scalar_tac),
      (slice_index_iff _ _ _).2 isRow]
    simp only [bind_ok]
    cases a with
    | opt o =>
      exact ⟨some row.ttl_s, ite_eq_left (UScalar.eq_of_val_eq is_.1), by simpa using is_.2⟩
    | rr a =>
      obtain ⟨next, step, isNext⟩ := Loop.loopIndex_next i last (by omega)
      rw [ite_eq_right fun same => is_ (by rw [same]; rfl), step, bind_ok]
      exact ih (by omega) fun k a at_ => by
        simpa only [isNext, Nat.add_assoc, Nat.add_comm 1] using rows (k + 1) a at_

/-- `opt_ttl` gives the TTL field of the OPT record of the spec. -/
theorem opt_ttl_eq {msg : message.Message} {m : Dns.Message}
    (count : msg.additionals.val = m.additional.length)
    (rows : ∀ (k : Nat) a, m.additional[k]? = some a → ∃ row,
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row ∧ IsAdditional row a)
    (fits : msg.answers.val + msg.authorities.val + msg.additionals.val ≤ Usize.max) :
    ∃ ttl, message.Message.opt_ttl msg = ok ttl ∧
      ttl.map (·.val / 2 ^ 24) = m.opt?.map (·.extendedRcode.val) := by
  obtain ⟨first, isFirst, atFirst⟩ := ok_of_spec
    (UScalar.add_spec (x := msg.answers) (y := msg.authorities) (by scalar_tac))
  obtain ⟨last, isLast, atLast⟩ := ok_of_spec
    (UScalar.add_spec (x := first) (y := msg.additionals) (by scalar_tac))
  obtain ⟨ttl, run, value⟩ := opt_ttl_loop_eq (records := msg.records) (i := first)
    (additional := m.additional) (last := last) (by omega) (by simpa only [atFirst] using rows)
  exact ⟨ttl, by simp only [message.Message.opt_ttl, isFirst, isLast, run, bind_ok], value⟩

/-- `full_rcode` is the RCODE of the spec. -/
theorem full_rcode_eq {msg : message.Message} {m : Dns.Message}
    (header : m.header = Dns.decodeHeader wire(msg.octets.val))
    (count : msg.additionals.val = m.additional.length)
    (rows : ∀ (k : Nat) a, m.additional[k]? = some a → ∃ row,
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row ∧ IsAdditional row a)
    (fits : msg.answers.val + msg.authorities.val + msg.additionals.val ≤ Usize.max) :
    ∃ rcode, message.Message.full_rcode msg = ok rcode ∧ rcode.val = m.rcode := by
  obtain ⟨ttl, run, value⟩ := opt_ttl_eq count rows fits
  obtain ⟨third, reads, isThird⟩ := octet_reads msg.octets 3#usize
  have code : m.header.rcode.val = (third &&& 15#u8).val := by
    rw [UScalar.val_and, header, isThird]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 4).symm
  refine ok_of_spec ?_
  unfold message.Message.full_rcode
  simp only [reads, bind_ok, run]
  cases ttl with
  | none =>
    have none_ : m.opt? = none := by simpa using value.symm
    simp only [Dns.Message.rcode, none_, code]
    step*
  | some ttl =>
    obtain ⟨o, some_, extended⟩ : ∃ o, m.opt? = some o ∧
        o.extendedRcode.val = ttl.val / 2 ^ 24 := by
      simpa using value.symm
    simp only [Dns.Message.rcode, some_, code]
    step*

end DnsResolver
