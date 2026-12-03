import DnsResponderLift
import DnsResponderError
import DnsResponderErrorTruncated

/-! # `Server::answer` against `AnswerServes`, branch by branch

* `answer_short_or_response`: octets shorter than a header, or with QR set
  (a response, RFC 1035 4.1.1), are dropped, and a served query with no
  reply meets `Dns.Run.ServedOk` for them on any transport: the RFCs ask
  for a reply only to a query of a header's octets with QR clear (RFC 8906
  1, RFC 6891 6.1.1 and 7 through `MustReplyFormErr`), and octets that
  decode with QR set are never a query to answer.

A non-QUERY opcode reaches a header-only answer. A complete query with an
unsupported EDNS version selects BADVERS. The remaining requests select NOTIMP.
-/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderAnswer

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The spec's octet 2 of translated octets. -/
theorem octet_two (query : Slice U8) :
    Dns.octet (wireOf query.val) 2 =
      if h : 2 < query.val.length then (query.val[2]'h).val else 0 := by
  unfold Dns.octet wireOf
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]
    rfl

/-- What `names::octet` reads at 2. -/
theorem names_octet_two (query : Slice U8) :
    responder.names.octet query 2#usize =
      ok (if h : 2 < query.val.length then query.val[2]'h else 0#u8) := by
  unfold responder.names.octet
  split
  · rename_i h
    have h' : 2 < query.val.length := by scalar_tac
    simp [Slice.index_usize, List.getElem?_eq_getElem h', h']
  · rename_i h
    have h' : ¬ 2 < query.val.length := by scalar_tac
    simp [h']

/-- What `Dns.decodeWith` keeps of the header, in either receiver profile:
at least the 12 octets of a header, and the header the spec reads from its
octets. -/
theorem decodeWith_header (opq : Bool) (msg : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decodeWith opq msg = .ok m) :
    12 ≤ msg.length ∧ m.header = Dns.decodeHeader msg ∧ m.question.length = Dns.be16 msg 4 := by
  unfold Dns.decodeWith at h
  by_cases hl : msg.length < 12
  · rw [ite_eq_left hl] at h; cases h
  rw [ite_eq_right hl] at h
  refine ⟨by omega, ?_⟩
  obtain ⟨⟨qs, p1, t1⟩, hq, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨⟨an, p2, t2⟩, -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨an', -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨⟨ns, p3, t3⟩, -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨ns', -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨⟨ar, p4, t4⟩, -, h⟩ := DnsResponderOverflow.except_bind_ok h
  by_cases ho : Dns.optCount ar > 1
  · simp [ho] at h; cases h
  simp only [ho, ↓reduceIte] at h
  by_cases hp : p4 ≠ msg.length
  · simp [hp] at h
  simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨rfl, DnsResponderOverflow.decodeQuestions_length msg _ _ _ _ _ _ hq⟩

/-- RFC 1035 4.1.1, RFC 8906 1: octets shorter than a header, or a message
with QR set, are dropped by `Server::answer`, which leaves the server and
`out` as they were; with no reply the served octets meet `ServedOk` for any
responder, in either receiver profile, on any transport and between any
endpoints. -/
theorem answer_short_or_response {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask)
    (h : query.val.length < 12 ∨ 128 ≤ Dns.octet (wireOf query.val) 2) :
    responder.resolve.Server.answer MI self on query out ask = ok (.Dropped, self, out) ∧
      ∀ (p : Dns.Run.Responder) t src dst,
        Dns.Run.ServedOk p ⟨t, src, dst, wireOf query.val, none, false⟩ := by
  have hlenw : (wireOf query.val).length = query.val.length := by simp [wireOf]
  constructor
  · unfold responder.resolve.Server.answer
    rw [names_octet_two]
    have hc : (decide (Slice.len query < 12#usize) || decide ((if h : 2 < query.val.length then
        query.val[2]'h else 0#u8) ≥ 128#u8)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rw [octet_two] at h
      rcases h with h | h
      · left; scalar_tac
      · right
        by_cases h2 : 2 < query.val.length
        · simp only [h2, ↓reduceDIte] at h ⊢
          simp only [ge_iff_le, UScalar.le_equiv]
          exact h
        · simp only [h2, ↓reduceDIte] at h; omega
    simp only [bind_tc_ok, bind_ok, hc, ↓reduceIte]
  · intro p t src dst
    have hno : ∀ q, Dns.decodeWith p.opq (wireOf query.val) = .ok q → q.header.qr = false → False := by
      intro q hq hqr
      obtain ⟨h12, hh, -⟩ := decodeWith_header p.opq _ q hq
      rw [hh] at hqr
      simp only [Dns.decodeHeader] at hqr
      rcases h with h | h
      · omega
      · have : Dns.octet (wireOf query.val) 2 < 256 := by
          unfold Dns.octet; exact UInt8.toNat_lt _
        have h1 : Dns.octet (wireOf query.val) 2 / 128 % 2 = 1 := by omega
        simp [h1] at hqr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ hreq
      dsimp only at hreq
      exfalso
      rcases hreq with ⟨h12, h0, -⟩ | ⟨h12, h0⟩ <;> rcases h with h | h <;> omega
    · intro _ q hq hqr _
      exact absurd (hno q hq hqr) id
    · intro _ q hq hqr _
      exact absurd (hno q hq hqr) id
    · intro rs rd rb hr
      cases hr

theorem answer_unsupported_finish {M Z R B O S X : Type}
    (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (Q : responder.read.Query) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 ≠ 0) :
    ∃ r0, responder.write.Reply.empty Q.opt_present = ok r0 ∧
      ∃ rcode, responder.resolve.Server.answer MI self on query out ask =
        responder.write.Server.finish MI self Q { r0 with rcode } on out ∧
      (rcode = responder.write.BADVERS ↔ Q.whole = true ∧
        ∃ opt version, Q.opt = some opt ∧ responder.read.Opt.version opt = ok version ∧
          version ≠ 0#u32) ∧
      (rcode = responder.write.NOTIMP ∨ rcode = responder.write.BADVERS) := by
  have h2 : 2 < query.val.length := by omega
  have hbyte : (query.val[2]'h2).val < 128 := by simpa [octet_two, h2] using hqr
  have hs : ¬ Slice.len query < 12#usize := by scalar_tac
  obtain ⟨opcode, rop, opval⟩ := DnsResponderOverflow.opcode_spec Q
  have route : responder.resolve.Server.answer MI self on query out ask =
      responder.resolve.Server.unsupported MI self Q on out := by
    unfold responder.resolve.Server.answer
    simp [names_octet_two, h2, hs, Nat.not_le.mpr hbyte, hread, rop, opval, hop]
  have setOpt (o : Option responder.read.Opt) (same : Q.opt = o) : { Q with opt := o } = Q := by
    subst o
    cases Q
    rfl
  refine ⟨_, rfl, ?_⟩
  rw [route]
  unfold responder.resolve.Server.unsupported
  cases opt : Q.opt with
  | none =>
    refine ⟨responder.write.NOTIMP, ?_, ?_, Or.inl rfl⟩
    · simp [opt, setOpt none opt, responder.write.Reply.empty]
    · simp [opt, responder.write.NOTIMP, responder.write.BADVERS]
  | some o =>
    obtain ⟨v, version⟩ := DnsResponderOverflow.version_ok o
    by_cases bad : Q.whole = true ∧ v.val ≠ 0
    · refine ⟨responder.write.BADVERS, ?_, ?_, Or.inr rfl⟩
      · simp [opt, version, bad.1, bad.2, responder.write.Reply.empty]
        rw [← bad.1, setOpt _ opt]
      · simp [opt, version, bad.1, bad.2]
    · refine ⟨responder.write.NOTIMP, ?_, ?_, Or.inl rfl⟩
      · simp [opt, version, bad, setOpt _ opt, responder.write.Reply.empty]
      · simpa [opt, version, responder.write.NOTIMP, responder.write.BADVERS] using bad

/-- An unsupported opcode uses a header-only reply when the output arena has
room. Its decoded ID and opcode come from the query header. The response
always carries NOTIMP or the requested EDNS version error. -/
theorem answer_unsupported_rfc {M Z R B O S X : Type}
    (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (Q : responder.read.Query) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 ≠ 0)
    (optSeen : Q.opt.isSome = true → Q.opt_present = true)
    (lawful : DnsResponderArena.MemoryLawful MI)
    (stage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (sections : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (room : 512 ≤ out.length) (limit : out.length + 65600 ≤ Usize.max) :
    ∃ length self' out' r,
      responder.resolve.Server.answer MI self on query out ask = ok (.Reply length, self', out') ∧
      Dns.decode ((wireOf out'.val).take length.val) = .ok r ∧
      (r.rcode = Dns.Rcode.badVers ↔ Q.whole = true ∧
        ∃ opt version, Q.opt = some opt ∧ responder.read.Opt.version opt = ok version ∧
          version ≠ 0#u32) ∧
      (r.rcode = Dns.Rcode.notImp ∨ r.rcode = Dns.Rcode.badVers) ∧
      r.header.qr = true ∧ r.header.id.val = Q.id.val ∧ r.header.opcode.val = Q.flags.val / 2048 % 16 ∧
      r.question = [] ∧ r.answer = [] ∧ r.authority = [] ∧
      r.opt?.isSome = Q.opt_present ∧ Dns.SenderRules r := by
  obtain ⟨r0, empty, rcode, route, version, allowed⟩ :=
    answer_unsupported_finish MI self on query out ask Q hlen hqr hread hop
  have hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ Q.opt_present = true) := by
    rcases allowed with rfl | bad
    · left
      simp [responder.write.NOTIMP, Dns.Rcode.yxDomain]
    · obtain ⟨_, opt, _, has, _, _⟩ := version.mp bad
      exact Or.inr (Or.inr ⟨by rw [bad, responder.write.BADVERS]; rfl,
        optSeen (by simp [has])⟩)
  -- The same header-only reply whether the server truncates as needed or,
  -- inside `Server::answer_truncated`, always (then with TC set).
  obtain ⟨length, self', out', run, r, decoded, value, qr, id, opcode, question, answer,
      authority, opt, sender⟩ : ∃ length self' out',
      responder.write.Server.finish MI self Q { r0 with rcode := rcode } on out =
        ok (.Reply length, self', out') ∧
      ∃ r, Dns.decode ((wireOf out'.val).take length.val) = .ok r ∧
        r.rcode = rcode.val ∧ r.header.qr = true ∧ r.header.id.val = Q.id.val ∧
        r.header.opcode.val = Q.flags.val / 2048 % 16 ∧
        r.question = [] ∧ r.answer = [] ∧ r.authority = [] ∧ r.opt?.isSome = Q.opt_present ∧
        Dns.SenderRules r := by
    cases htr : self.truncate with
    | AsNeeded =>
      obtain ⟨length, self', out', run, r, decoded, value, qr, id, opcode,
          _, _, _, _, question, answer, authority, opt, sender, -, -, -⟩ :=
        DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 rcode on out
          empty lawful stage sections hrc room limit htr
      exact ⟨length, self', out', run, r, decoded, value, qr, id, opcode, question, answer,
        authority, opt, sender⟩
    | Always =>
      obtain ⟨length, self', out', run, r, decoded, value, qr, id, opcode,
          _, _, _, _, question, answer, authority, opt, sender, -⟩ :=
        DnsResponderErrorTruncated.finish_header_only_truncated_rfc MI self Q Q.opt_present r0
          rcode on out empty lawful stage sections hrc room limit htr
      exact ⟨length, self', out', run, r, decoded, value, qr, id, opcode, question, answer,
        authority, opt, sender⟩
  have notImpVal : responder.write.NOTIMP.val = Dns.Rcode.notImp := by
    unfold responder.write.NOTIMP Dns.Rcode.notImp; rfl
  have badVersVal : responder.write.BADVERS.val = Dns.Rcode.badVers := by
    unfold responder.write.BADVERS Dns.Rcode.badVers; rfl
  have choice : r.rcode = Dns.Rcode.notImp ∨ r.rcode = Dns.Rcode.badVers := by
    rcases allowed with h | h
    · exact Or.inl (value.trans (congrArg UScalar.val h) |>.trans notImpVal)
    · exact Or.inr (value.trans (congrArg UScalar.val h) |>.trans badVersVal)
  have badVers_iff : r.rcode = Dns.Rcode.badVers ↔ rcode = responder.write.BADVERS := by
    rw [value, ← badVersVal]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  exact ⟨length, self', out', r, route.trans run, decoded, badVers_iff.trans version, choice,
    qr, id, opcode, question, answer, authority, opt, sender⟩

end DnsResponderAnswer
