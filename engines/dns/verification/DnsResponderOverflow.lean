import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsResponderRead
import DnsResponderError
import DnsResponderErrorTruncated

/-! # A standard query with more than one question, against `rfc/dns`

RFC 9619 4: "A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as
an incorrectly formatted message. The value of the RCODE parameter in the
response message MUST be set to 1 (FORMERR)."

* `decode_header`: what `Dns.decode` keeps of the header: the header the
  spec reads from octets 2 and 3, and QDCOUNT questions.
* `answer_overflow_finish`: `responder::resolve::Server::answer` hands such a
  query, read whole or not, to `finish` with a header-only FORMERR reply, before
  it looks at the EDNS version or the question.
* `answer_overflow_rfc`: every query that decodes as a standard query with more
  than one question gets a reply, and the reply decodes to a message with RCODE
  FORMERR (`Dns.StandardQuestionError`), QR set, the query's ID, no question,
  and the sender rules met. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderOverflow

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

-- An arena whose `as_mut` hands out what `as_ref` reads and whose write-back
-- stores the slice written (`DnsResponderArena.Lawful`), spelled out so the
-- accepted statement names only the spec and the translation.
local macro "lawful(" r:term "," m:term ")" : term =>
  `(∀ x, ∃ s back, ($m).as_mut x = ok (s, back) ∧ ($r).as_ref x = ok s ∧
    ∀ s', Slice.length s' = Slice.length s → ($r).as_ref (back s') = ok s')

local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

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
  have hq0 : Q.qdcount.val ≠ 0 := by omega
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
      simp [hoct, hc, hread, ho', hq0, hq1, responder.write.Reply.empty]
    | some op =>
      obtain ⟨v, hv⟩ := version_ok op
      simp [hoct, hc, hread, ho', hq0, hq1, hv, responder.write.Reply.empty]
  | false =>
    refine ⟨opt_present, _, rfl, ?_⟩
    unfold responder.resolve.Server.answer responder.resolve.Server.malformed
    simp [hoct, hc, hread, ho', hq1, lift, bind_ok, responder.write.Reply.empty]

theorem be16_octets (x : List U8) (i : Nat) (h : i + 2 ≤ x.length) :
    Dns.be16 (x.map (fun b : U8 => UInt8.ofBitVec b.bv)) i =
      (x[i]'(by omega)).val * 256 + (x[i + 1]'(by omega)).val := by
  have hi : i < x.length := by omega
  have hi1 : i + 1 < x.length := by omega
  have hslice : Dns.slice (x.map (fun b : U8 => UInt8.ofBitVec b.bv)) i 2 =
      [UInt8.ofBitVec (x[i]'hi).bv, UInt8.ofBitVec (x[i + 1]'hi1).bv] := by
    simp only [Dns.slice]
    rw [← List.map_drop, ← List.map_take, List.drop_eq_getElem_cons hi, List.take_succ_cons,
      List.drop_eq_getElem_cons hi1, List.take_succ_cons, List.take_zero]
    rfl
  rw [Dns.be16, hslice, Dns.beNat]
  simp [List.foldl]

theorem octet_of (x : List U8) (i : Nat) (h : i < x.length) :
    Dns.octet (x.map (fun b : U8 => UInt8.ofBitVec b.bv)) i = (x[i]'h).val := by
  simp [Dns.octet, List.getD, List.getElem?_map, List.getElem?_eq_getElem h]

/-- What the responder reads of a query that decodes as a standard query (QR
clear) with more than one question: a whole header, QR clear in octet 2,
OPCODE 0 and QDCOUNT above 1 in the flag word and count it keeps, and the
query's ID. -/
theorem overflow_query_reads (query : Slice U8) (hmax : query.val.length + 65600 ≤ Usize.max)
    (qm : Dns.Message)
    (hdec : Dns.decode (query.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) = .ok qm)
    (hqr : qm.header.qr = false) (hov : Dns.StandardQuestionOverflow qm) :
    ∃ (h12 : 12 ≤ query.val.length), (query.val[2]'(by omega)).val < 128 ∧
      ∃ Q, responder.read.read query = ok Q ∧ Q.flags.val / 2048 % 16 = 0 ∧
        1 < Q.qdcount.val ∧ Q.id.val = qm.header.id.val := by
  obtain ⟨h12, hhdr, hqlen⟩ := decode_header _ qm hdec
  rw [List.length_map] at h12
  obtain ⟨Q, hread, hid, hflags, hqd, -, -⟩ := DnsResponderRead.read_rfc query hmax h12
  have hb2 : (query.val[2]'(by omega)).val < 256 := by scalar_tac
  have hb3 : (query.val[2 + 1]'(by omega)).val < 256 := by scalar_tac
  have ho2 := octet_of query.val 2 (by omega)
  have hqr' : (query.val[2]'(by omega)).val < 128 := by
    have h := congrArg Dns.Header.qr hhdr
    rw [hqr] at h
    simp only [Dns.decodeHeader, ho2] at h
    have : ¬ ((query.val[2]'(by omega)).val / 128 % 2 = 1) := by
      intro h1; simp [h1] at h
    omega
  refine ⟨h12, hqr', Q, hread, ?_, ?_, ?_⟩
  · have h : qm.header.opcode.val = (query.val[2]'(by omega)).val / 8 % 16 := by
      rw [hhdr]; simp [Dns.decodeHeader, Dns.bits, ho2]
    have hop : qm.header.opcode.val = 0 := hov.1
    rw [hflags, be16_octets query.val 2 (by omega)]
    omega
  · rw [hqd, ← hqlen]; exact hov.2
  · have h := congrArg (fun hd => hd.id.val) hhdr
    simp only [Dns.decodeHeader, Dns.bits] at h
    rw [hid, h]
    have hlt : Dns.be16 (query.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) 0 < 2 ^ 16 := by
      rw [be16_octets query.val 0 (by omega)]
      have hb0 : (query.val[0]'(by omega)).val < 256 := by scalar_tac
      have hb1 : (query.val[0 + 1]'(by omega)).val < 256 := by scalar_tac
      omega
    exact (Nat.mod_eq_of_lt hlt).symm

/-- RFC 9619 4: "A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated
as an incorrectly formatted message. The value of the RCODE parameter in the
response message MUST be set to 1 (FORMERR)." For every query that decodes as
a standard query (QR clear) with more than one question, on either transport,
`Server::answer` replies, and its reply decodes to a message `r` with
`Dns.StandardQuestionError`: RCODE FORMERR. The reply is a response (QR set)
with the query's ID and no question (RFC 9619 4 forbids copying the questions),
and it meets the sender rules. The server's arenas are lawful, as arrays, `Vec`
and slices are, hold what `Server::new` gives them (a stage of at least one
octet, at least one section row), and the output buffer holds at least 512
octets. -/
theorem answer_overflow_rfc {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (qm : Dns.Message)
    (hlaw :
      lawful(MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst,
        MI.coreconvertAsMutSelf_ZonesSliceZoneRowInst) ∧
      lawful(MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst,
        MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst) ∧
      lawful(MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst,
        MI.coreconvertAsMutSelf_BlockedSliceBlockedRowInst) ∧
      lawful(MI.coreconvertAsRefSelf_OctetsSliceU8Inst, MI.coreconvertAsMutSelf_OctetsSliceU8Inst) ∧
      lawful(MI.coreconvertAsRefSelf_StageSliceU8Inst, MI.coreconvertAsMutSelf_StageSliceU8Inst) ∧
      lawful(MI.coreconvertAsRefSelf_SectionsSliceRecordInst,
        MI.coreconvertAsMutSelf_SectionsSliceRecordInst))
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections =
      ok s ∧ 1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (hdec : Dns.decode wire(query.val) = .ok qm) (hqr : qm.header.qr = false)
    (hov : Dns.StandardQuestionOverflow qm) :
    ∃ length self' out', responder.resolve.Server.answer MI self on query out ask =
        ok (.Reply length, self', out') ∧
      ∃ r, Dns.decode (wire(out'.val).take length.val) = .ok r ∧
        Dns.StandardQuestionError qm r ∧ r.header.qr = true ∧ r.header.id = qm.header.id ∧
        r.question = [] ∧ Dns.SenderRules r := by
  obtain ⟨h12, hb2, Q, hread, hop, hqd, hid⟩ := overflow_query_reads query hmax qm hdec hqr hov
  obtain ⟨b, r0, hr0, hans⟩ := answer_overflow_finish MI self on query out ask Q h12 hb2 hread hop hqd
  have hform : responder.write.FORMERR.val = 1 := by unfold responder.write.FORMERR; rfl
  have hfrc : responder.write.FORMERR.val ≤ Dns.Rcode.yxDomain ∨ responder.write.FORMERR.val = 9 ∨
      (responder.write.FORMERR.val = Dns.Rcode.badVers ∧ b = true) :=
    Or.inl (by rw [hform]; unfold Dns.Rcode.yxDomain; omega)
  -- The reply is the same header-only FORMERR whether the server truncates as
  -- needed or, inside `Server::answer_truncated`, always (then with TC set).
  cases htr : self.truncate with
  | AsNeeded =>
    obtain ⟨length, self', out', hfin, r, hr, hrc, hqr', hid', -, -, -, -, -, hq, -, -, -, hsr, -, -, -⟩ :=
      DnsResponderError.finish_header_only_rfc MI self Q b r0 responder.write.FORMERR on out hr0
        hlaw hstage hsect hfrc hout hout' htr
    refine ⟨length, self', out', by rw [hans]; exact hfin, r, hr, ?_, hqr', ?_, hq, hsr⟩
    · intro _
      rw [hrc, hform]; rfl
    · apply Fin.ext
      rw [hid', hid]
  | Always =>
    obtain ⟨length, self', out', hfin, r, hr, hrc, hqr', hid', -, -, -, -, -, hq, -, -, -, hsr, -⟩ :=
      DnsResponderErrorTruncated.finish_header_only_truncated_rfc MI self Q b r0 responder.write.FORMERR
        on out hr0 hlaw hstage hsect hfrc hout hout' htr
    refine ⟨length, self', out', by rw [hans]; exact hfin, r, hr, ?_, hqr', ?_, hq, hsr⟩
    · intro _
      rw [hrc, hform]; rfl
    · apply Fin.ext
      rw [hid', hid]

end DnsResponderOverflow
