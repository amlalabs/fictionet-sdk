import FictionetEngineDns
import DnsProtoSpec

/-! # A standard query with more than one question, against `rfc/dns`

RFC 9619 4: "A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as
an incorrectly formatted message. The value of the RCODE parameter in the
response message MUST be set to 1 (FORMERR)."

* `decode_header`: what `Dns.decode` keeps of the header: the header the
  spec reads from octets 2 and 3, and QDCOUNT questions.
* `answer_overflow_finish`: `responder::resolve::Server::answer` hands such a
  query, read whole or not, to `finish` with a header-only FORMERR reply, before
  it looks at the EDNS version or the question. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderOverflow

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem except_bind_ok {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem decodeQuestions_length (msg : Dns.Bytes) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (qs : List Dns.Question) (p : Nat) (t : Dns.Table),
      Dns.decodeQuestions msg k tbl pos = .ok (qs, p, t) → qs.length = k := by
  intro k
  induction k with
  | zero =>
    intro tbl pos qs p t h
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | succ k ih =>
    intro tbl pos qs p t h
    simp only [Dns.decodeQuestions] at h
    obtain ⟨⟨q, pos1, tbl1⟩, -, h⟩ := except_bind_ok h
    obtain ⟨⟨qs1, pos2, tbl2⟩, h1, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, ih _ _ _ _ _ h1]

/-- A message `Dns.decode` accepts has at least the 12 octets of a header, the
header the spec reads from its octets, and QDCOUNT questions. -/
theorem decode_header (msg : Dns.Bytes) (m : Dns.Message) (h : Dns.decode msg = .ok m) :
    12 ≤ msg.length ∧ m.header = Dns.decodeHeader msg ∧ m.question.length = Dns.be16 msg 4 := by
  unfold Dns.decode Dns.decodeWith at h
  by_cases hl : msg.length < 12
  · rw [ite_eq_left hl] at h; cases h
  rw [ite_eq_right hl] at h
  refine ⟨by omega, ?_⟩
  obtain ⟨⟨qs, p1, t1⟩, hq, h⟩ := except_bind_ok h
  obtain ⟨⟨an, p2, t2⟩, -, h⟩ := except_bind_ok h
  obtain ⟨an', -, h⟩ := except_bind_ok h
  obtain ⟨⟨ns, p3, t3⟩, -, h⟩ := except_bind_ok h
  obtain ⟨ns', -, h⟩ := except_bind_ok h
  obtain ⟨⟨ar, p4, t4⟩, -, h⟩ := except_bind_ok h
  by_cases ho : Dns.optCount ar > 1
  · simp [ho] at h; cases h
  simp only [ho, ↓reduceIte] at h
  by_cases hp : p4 ≠ msg.length
  · simp [hp] at h
  simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨rfl, decodeQuestions_length msg _ _ _ _ _ _ hq⟩

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem opcode_spec (q : responder.read.Query) :
    ∃ o, responder.read.Query.opcode q = ok o ∧ o.val = q.flags.val / 2048 % 16 := by
  unfold responder.read.Query.opcode
  obtain ⟨sh, hshr, hshv0, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := q.flags) (y := 11#i32) (by decide) (by decide))
  have hv : sh.val = q.flags.val / 2048 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv0
  refine ⟨sh &&& 15#u16, by simp [hshr], ?_⟩
  rw [UScalar.val_and, show (15#u16).val = 15 from rfl, hv,
    show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem version_ok (o : responder.read.Opt) : ∃ v, responder.read.Opt.version o = ok v := by
  unfold responder.read.Opt.version
  obtain ⟨sh, hshr, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := o.ttl) (y := 16#i32) (by decide) (by decide))
  exact ⟨sh &&& 255#u32, by simp [hshr]⟩

/-- RFC 9619 4: a query of at least a header's octets with QR clear, read as
`Q`, with OPCODE 0 and QDCOUNT above 1, is answered by `finish` with a FORMERR
reply that has no question and no records (OPT when the query had one), whether
the reader took the whole query or refused it, and before the EDNS version or
the question is looked at. -/
theorem answer_overflow_finish {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (Q : responder.read.Query)
    (hlen : 12 ≤ query.val.length) (hqr : (query.val[2]'(by omega)).val < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hqd : 1 < Q.qdcount.val) :
    ∃ b r0, responder.write.Reply.empty b = ok r0 ∧
      responder.resolve.Server.answer MI self on query out ask =
        responder.write.Server.finish MI self Q { r0 with rcode := responder.write.FORMERR } on out := by
  have hlt2 : 2 < query.val.length := by omega
  have hoct : responder.names.octet query 2#usize = ok (query.val[2]'hlt2) := by
    unfold responder.names.octet
    have hl : 2#usize < Slice.len query := by scalar_tac
    simp [hl, Slice.index_usize, List.getElem?_eq_getElem hlt2]
  have hc : ¬ (query.val.length < 12 ∨ 128 ≤ (query.val[2]'hlt2).val) := by omega
  obtain ⟨o, ho, hov⟩ := opcode_spec Q
  have ho0 : o = 0#u16 := by apply UScalar.eq_of_val_eq; rw [hov, hop]; rfl
  subst ho0
  have hq1 : Q.qdcount.val ≠ 1 := by omega
  obtain ⟨whole, id, flags, qdcount, questions, first, opts, opt, opt_present⟩ := Q
  have ho' : ∀ w f os op, responder.read.Query.opcode
      ⟨w, id, flags, qdcount, questions, f, os, op, opt_present⟩ = ok 0#u16 := by
    intro w f os op; rw [← ho]; rfl
  cases whole with
  | true =>
    refine ⟨opt.isSome, _, rfl, ?_⟩
    unfold responder.resolve.Server.answer
    cases opt with
    | none =>
      simp [hoct, hc, hread, ho', hq1, responder.write.Reply.empty]
    | some op =>
      obtain ⟨v, hv⟩ := version_ok op
      simp [hoct, hc, hread, ho', hq1, hv, responder.write.Reply.empty]
  | false =>
    refine ⟨opt_present, _, rfl, ?_⟩
    unfold responder.resolve.Server.answer responder.resolve.Server.malformed
    simp [hoct, hc, hread, ho', hq1, lift, bind_ok, responder.write.Reply.empty]

end DnsResponderOverflow
