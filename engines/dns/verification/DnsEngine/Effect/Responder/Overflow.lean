import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Responder.Read
import DnsEngine.Effect.Responder.Error
import DnsEngine.Effect.Responder.Read.Opcode
import DnsEngine.Effect.Responder.Read.Version
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Resolve.Answer
import DnsEngine.Effect.Responder.Resolve.Malformed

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

variable {M Z R B O S X : Type}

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

/-- A bound decoding step that returns three values, read by name: the step
gave `(x1, x2, x3)` and the rest ran from there. -/
structure ExceptBound3 {ε α β γ δ : Type} (a : Except ε (α × β × γ)) (f : α × β × γ → Except ε δ) (y : δ)
    (x1 : α) (x2 : β) (x3 : γ) : Prop where
  run : a = .ok (x1, x2, x3)
  rest : f (x1, x2, x3) = .ok y

theorem except_bind_ok3 {ε α β γ δ : Type} {a : Except ε (α × β × γ)} {f : α × β × γ → Except ε δ} {y : δ}
    (h : (a >>= f) = .ok y) : ∃ x1 x2 x3, ExceptBound3 a f y x1 x2 x3 := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x.1, x.2.1, x.2.2, { run := rfl, rest := h }⟩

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
    obtain ⟨q, pos1, tbl1, hxb⟩ := except_bind_ok3 h
    have h := hxb.rest
    obtain ⟨qs1, pos2, tbl2, hxb⟩ := except_bind_ok3 h
    have h1 := hxb.run; have h := hxb.rest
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
  obtain ⟨qs, p1, t1, hxb⟩ := except_bind_ok3 h
  have hq := hxb.run; have h := hxb.rest
  obtain ⟨an, p2, t2, hxb⟩ := except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨an', -, h⟩ := except_bind_ok h
  obtain ⟨ns, p3, t3, hxb⟩ := except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨ns', -, h⟩ := except_bind_ok h
  obtain ⟨ar, p4, t4, hxb⟩ := except_bind_ok3 h
  have h := hxb.rest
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
    ∃ o, responder.read.Query.opcode q = ok o ∧ o.val = q.flags.val / 2048 % 16 :=
  ok_of_spec (DnsEffect.Responder.Read.opcode_spec q)

theorem version_ok (o : responder.read.Opt) : ∃ v, responder.read.Opt.version o = ok v := by
  obtain ⟨v, hv, -⟩ := ok_of_spec (DnsEffect.Responder.Read.version_spec o)
  exact ⟨v, hv⟩

/-- RFC 9619 4: a query of at least a header's octets with QR clear, read as
`Q`, with OPCODE 0 and QDCOUNT above 1, is answered by `finish` with a FORMERR
reply that has no question and no records (OPT when the query had one), whether
the reader took the whole query or refused it, and before the EDNS version or
the question is looked at (`Resolve.Answer.Run.count`, `Resolve.Answer.Run.malformed`). -/
theorem answer_overflow_finish (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (Q : responder.read.Query)
    (hlen : 12 ≤ query.val.length) (hqr : (query.val[2]'(by omega)).val < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hqd : 1 < Q.qdcount.val) :
    ∃ b r0, responder.write.Reply.empty b = ok r0 ∧
      ∀ res, responder.write.Server.finish MI self Q
          { r0 with rcode := responder.write.FORMERR } on out = ok res →
        responder.resolve.Server.answer MI self on query out ask = ok res := by
  have hlt2 : 2 < query.length := by change 2 < query.val.length; omega
  have hoct : responder.names.octet query 2#usize = ok (query.val[2]'hlt2) :=
    DnsEffect.Responder.Names.octet_of_lt (x := query) (at_ := 2#usize) hlt2
  have hkept : DnsEffect.Responder.Resolve.shortB query (query.val[2]'hlt2) = false := by
    have h1 : ¬ (Slice.len query < 12#usize) := by scalar_tac
    have hqr2 : (query.val[2]'hlt2).val < 128 := hqr
    have h2 : ¬ ((query.val[2]'hlt2) >= 128#u8) := by scalar_tac
    unfold DnsEffect.Responder.Resolve.shortB
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false h1, decide_eq_false h2⟩
  have head : DnsEffect.Responder.Resolve.Answer.Head query (query.val[2]'hlt2) Q :=
    { octet := hoct, kept := hkept, read := hread }
  have hopc : responder.read.Query.opcode Q = ok 0#u16 :=
    (DnsEffect.Responder.Read.opcode_effect Q 0#u16).mpr (by rw [hop]; rfl)
  have hq0 : Q.qdcount ≠ 0#u16 := by intro h; rw [h] at hqd; scalar_tac
  have hq1 : Q.qdcount ≠ 1#u16 := by intro h; rw [h] at hqd; scalar_tac
  cases hQ : Q.whole with
  | true =>
    obtain ⟨r0, hr0, -⟩ := ok_of_spec
      (DnsEffect.Responder.Write.empty_spec (core.option.Option.is_some Q.opt))
    refine ⟨_, r0, hr0, fun res hfin => ?_⟩
    have hcount : ∀ vok, DnsEffect.Responder.Resolve.countRcode Q.qdcount vok =
        responder.write.FORMERR := fun vok => by
      unfold DnsEffect.Responder.Resolve.countRcode
      split
      · contradiction
      · rfl
    apply DnsEffect.Responder.Resolve.Answer.of_run
    cases hopt : Q.opt with
    | none =>
      have hQo : { Q with opt := none } = Q := by cases Q; simp_all
      exact .count { head, opcode := hopc, isQuery := rfl, whole := hQ, version := .none hopt }
        hq1 hr0 (by rw [hQo, hcount]; exact hfin)
    | some op =>
      obtain ⟨v, hv⟩ := version_ok op
      have hQo : { Q with opt := Q.opt } = Q := rfl
      exact .count { head, opcode := hopc, isQuery := rfl, whole := hQ, version := .some hopt hv }
        hq1 hr0 (by rw [hQo, hcount]; exact hfin)
  | false =>
    obtain ⟨r0, hr0, -⟩ := ok_of_spec (DnsEffect.Responder.Write.empty_spec Q.opt_present)
    refine ⟨_, r0, hr0, fun res hfin => ?_⟩
    have hecho : DnsEffect.Responder.Resolve.echoB Q 0#u16 = false := by
      unfold DnsEffect.Responder.Resolve.echoB; simp [hq1]
    exact DnsEffect.Responder.Resolve.Answer.of_run (.malformed head hopc rfl hQ
      (DnsEffect.Responder.Resolve.Malformed.of_run (.plain hr0 hopc hecho hfin)))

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
  obtain ⟨Q, _hrr⟩ := DnsResponderRead.read_rfc query hmax h12
  have hread := _hrr.ok_eq; have hid := _hrr.id_val; have hflags := _hrr.flags_val; have hqd := _hrr.qdcount_val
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
  refine ⟨h12, hqr', Q, ?_⟩
  refine ⟨hread, ?_, ?_, ?_⟩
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
theorem answer_overflow_rfc (MI : responder.Memory M Z R B O S X)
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
  obtain ⟨h12, hb2, Q, _hr7⟩ := overflow_query_reads query hmax qm hdec hqr hov
  obtain ⟨hread, hop, hqd, hid⟩ := _hr7
  obtain ⟨b, r0, hr0, hans⟩ := answer_overflow_finish MI self on query out ask Q h12 hb2 hread hop hqd
  have hform := DnsEffect.Responder.Write.FORMERR_val
  obtain ⟨hz, hr', hb, hrest⟩ := hlaw
  obtain ⟨ho, hs, hx⟩ := hrest
  have hml : DnsResponderArena.MemoryLawful MI :=
    { zones := DnsResponderArena.lawful_iff_spelled.mpr hz, records := DnsResponderArena.lawful_iff_spelled.mpr hr',
      blocked := DnsResponderArena.lawful_iff_spelled.mpr hb, octets := DnsResponderArena.lawful_iff_spelled.mpr ho,
      stage := DnsResponderArena.lawful_iff_spelled.mpr hs, sections := DnsResponderArena.lawful_iff_spelled.mpr hx }
  obtain ⟨length, self', out', HO11⟩ := DnsResponderError.finish_header_only_rfc MI self Q b r0 responder.write.FORMERR on out hr0
      hml hstage hsect (Or.inl (by rw [hform]; unfold Dns.Rcode.yxDomain; omega)) hout hout'
  have hfin := HO11.finish; obtain ⟨r, HR11⟩ := HO11.reply; have hr := HR11.decode; have hrc := HR11.rcode_val
  have hqr' := HR11.qr; have hid' := HR11.id_val; have hq := HR11.question; have hsr := HR11.sender
  refine ⟨length, self', out', ?_⟩
  refine ⟨hans _ hfin, r, hr, ?_⟩
  refine ⟨?_, hqr', ?_, ?_⟩
  · intro _
    rw [hrc, hform]; rfl
  · apply Fin.ext
    rw [hid', hid]
  · exact ⟨hq, hsr⟩

end DnsResponderOverflow
