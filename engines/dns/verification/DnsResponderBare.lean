import DnsResponderServed
import DnsResponderQuery
import DnsResponderAnswer

/-! # The header-only answers to queries that decode, against `AnswerServes`

Three branches of `Server::answer` reply to a query that decodes with a header
(and OPT when the query had one) and nothing else:

* an OPCODE other than QUERY: NOTIMP, or BADVERS when the query's OPT asks for
  a VERSION other than 0 (RFC 8906 3.1.4, RFC 6891 6.1.3);
* a standard query with more than one question: FORMERR (RFC 9619 4);
* a standard query with no question: BADVERS for a VERSION other than 0,
  else FORMERR.

`served_header_only` gives `AnswerServes` for such a reply from what
`DnsResponderError.finish_header_only_rfc` writes; the branch theorems
supply each branch's RCODE, question and OPT rules. Each also gives the
frame: only the stage and sections arenas' contents and the scratch change. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError

namespace DnsResponderBare

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

/-- What an answer may change of the server: the contents of the stage and
sections arenas (not their lengths) and the encoder's scratch. -/
def Frame (MI : responder.Memory M Z R B O S X) (s s' : responder.Server M Z R B O S X) : Prop :=
  ∃ t t2 sc, s' = { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc } ∧
    (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length) ∧
    (∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length)

/-- An answer that changes only the frame serves the same data. -/
theorem Frame.data {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    (h : Frame MI s s') : dataOf MI s' = dataOf MI s := by
  obtain ⟨t, t2, sc, rfl, -, -⟩ := h
  rfl

/-! ## The header of a header-only reply -/

/-- The header a reply's ID and flag word stand for, against the query's
decoded header: QR set, the query's ID, OPCODE, RD and CD (RFC 1035 4.1.1,
RFC 4035 3.2.2), AA, TC, RA and AD clear. -/
theorem bare_header (x : List U8) (h12 : 12 ≤ x.length) (id flags rc : Nat)
    (hid : id = Dns.be16 (wireOf x) 0) (hfl : flags = Dns.be16 (wireOf x) 2) :
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).qr = true ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).id =
      (Dns.decodeHeader (wireOf x)).id ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).opcode =
      (Dns.decodeHeader (wireOf x)).opcode ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).rd =
      (Dns.decodeHeader (wireOf x)).rd ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).cd =
      (Dns.decodeHeader (wireOf x)).cd ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).ad = false ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).aa = false ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).tc = false ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).ra = false := by
  unfold wireOf at hid hfl ⊢
  have h0 := DnsResponderOverflow.be16_octets x 0 (by omega)
  have h2 := DnsResponderOverflow.be16_octets x 2 (by omega)
  simp only [Nat.reduceAdd] at h0 h2
  have o2 := DnsResponderOverflow.octet_of x 2 (by omega)
  have o3 := DnsResponderOverflow.octet_of x 3 (by omega)
  have b0 : (x[0]'(by omega)).val < 256 := by scalar_tac
  have b1 : (x[1]'(by omega)).val < 256 := by scalar_tac
  have b2 : (x[2]'(by omega)).val < 256 := by scalar_tac
  have b3 : (x[3]'(by omega)).val < 256 := by scalar_tac
  have hid' : id < 2 ^ 16 := by rw [hid, h0]; omega
  obtain ⟨e_id, e_qr, e_op, e_aa, e_tc, e_rd, e_ra, e_z, -⟩ :=
    header_of id (flagWord flags rc) hid' (flagWord_lt _ _)
  have fqr := flag_qr flags rc
  have fop := flag_opcode flags rc
  have faa := flag_aa flags rc
  have ftc := flag_tc flags rc
  have frd := flag_rd flags rc
  have fra := flag_ra flags rc
  have fz := flag_z flags rc
  have hf : flags = (x[2]'(by omega)).val * 256 + (x[3]'(by omega)).val := by rw [hfl, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e_qr, fqr]; rfl
  · apply Fin.ext
    rw [e_id]
    simp only [Dns.decodeHeader, Dns.bits]
    rw [hid]
    exact (Nat.mod_eq_of_lt (by rw [h0]; omega)).symm
  · apply Fin.ext
    rw [e_op, fop]
    simp only [Dns.decodeHeader, Dns.bits, o2]
    rw [hf]; omega
  · rw [e_rd, frd]
    simp only [Dns.decodeHeader, o2]
    rw [hf]
    have : ((x[2]'(by omega)).val * 256 + (x[3]'(by omega)).val) / 2 ^ 8 % 2 ^ 1 =
        (x[2]'(by omega)).val % 2 := by omega
    rw [this]
  · unfold Dns.Header.cd
    rw [e_z, fz]
    simp only [Dns.decodeHeader, Dns.bits, o3]
    rw [hf]
    have : ((x[2]'(by omega)).val * 256 + (x[3]'(by omega)).val) / 2 ^ 4 % 2 ^ 1 % 2 =
        (x[3]'(by omega)).val / 16 % 2 ^ 3 % 2 := by omega
    rw [this]
  · unfold Dns.Header.ad
    rw [e_z, fz]
    have : flags / 2 ^ 4 % 2 ^ 1 / 2 % 2 = 0 := by omega
    rw [this]; rfl
  · rw [e_aa, faa]; rfl
  · rw [e_tc, ftc]; rfl
  · rw [e_ra, fra]; rfl

/-- A header-only reply is at most 23 octets: the header, and OPT with no
option. -/
theorem headerOnly_length (id F : Nat) (oo : Option Dns.Opt)
    (ho : ∀ o, oo = some o → o.options = []) :
    (Dns.Encode.message (headerOnly id F (addsOf oo))).length ≤ 23 := by
  cases oo with
  | none =>
    simp [Dns.Encode.message, Dns.Encode.header, headerOnly, addsOf, Dns.Wire.length_beBytes]
  | some o =>
    have hop := ho o rfl
    simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.additional, Dns.Encode.opt, headerOnly,
      addsOf, Dns.Wire.length_beBytes, hop]

theorem headerOnly_opt (id F : Nat) (oo : Option Dns.Opt) :
    (headerOnly id F (addsOf oo)).opt? = oo := by
  cases oo <;> simp [headerOnly, addsOf, Dns.Message.opt?]

/-! ## A header-only reply serves its query -/

/-- `AnswerServes` of a header-only reply that `finish` wrote, to a query that
decodes with QR clear: from the reply's RCODE (an error), its question and
OPT rules, the NOTIMP rule and the zone rules where they apply. -/
theorem served_header_only (p : Dns.Run.Responder) (hopq : p.opq = true)
    (hra : p.recursionAvailable = false) (on : Dns.Transport)
    (query : Slice U8) (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (Q : responder.read.Query)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (rcode : Nat) (oo : Option Dns.Opt)
    (hfits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)))
    (hsend : Dns.SenderRules (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)))
    (hopts : ∀ o, oo = some o → o.options = [])
    (len : Usize) (out' : Slice U8)
    (hlen : len.val = (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo))).length)
    (htake : (wireOf out'.val).take len.val =
      Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)))
    (hrc : (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode ≠ Dns.Rcode.noError)
    (hques : Dns.ResponseQuestions m.header.opcode
      (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode m.question [])
    (hover : Dns.StandardQuestionOverflow m →
      (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode = Dns.Rcode.formErr)
    (hnone : m.opt? = none → oo = none)
    (hsome : ∀ o, m.opt? = some o →
      (∃ o', oo = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk) ∧
      (¬ Dns.StandardQuestionOverflow m → (o.version.val ≠ 0 ↔
        (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode = Dns.Rcode.badVers)))
    (hni : p.supportedOpcode m.header.opcode = false → ¬ Dns.StandardQuestionOverflow m →
      ((∃ o, m.opt? = some o ∧ o.version.val ≠ 0) →
        (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode = Dns.Rcode.badVers) ∧
      ((¬ ∃ o, m.opt? = some o ∧ o.version.val ≠ 0) →
        (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode = Dns.Rcode.notImp))
    (hzone : m.header.opcode.val = Dns.Opcode.query → ¬ Dns.StandardQuestionOverflow m →
      (∀ o, m.opt? = some o → o.version.val = 0) →
      ∀ z ∈ p.zones,
        Dns.ZoneAnswerComplete z.1 z.2.1 z.2.2 m (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)) ∧
        Dns.ZoneWildcardRules z.1 z.2.1 z.2.2 m (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)) ∧
        Dns.NegativeSoaTtl z.1 z.2.2 m (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo))) :
    AnswerServes p on (wireOf query.val) (.Reply len) out' := by
  have hdw : Dns.decodeWith p.opq (wireOf query.val) = .ok m := by rw [hopq]; exact hd
  obtain ⟨h12w, hhdr⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  obtain ⟨eqr, eid, eop, erd, ecd, ead, eaa, etc, era⟩ :=
    bare_header query.val h12 Q.id.val Q.flags.val rcode hid hfl
  have hwt : wireOf (out'.val.take len.val) = (wireOf out'.val).take len.val := by
    simp [wireOf, List.map_take]
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length htake
    rw [List.length_take, ← hlen] at hl
    have : (wireOf out'.val).length = out'.length := by simp [wireOf, Slice.length]
    omega
  · intro src dst rs rd haddr htcp
    rw [hwt, htake]
    refine DnsResponderServed.servedOk_bare p on src dst rs rd (wireOf query.val) _ m _ hdw hqr
      haddr htcp (Dns.Spelling.encodes_message hfits hsend)
      (le_trans (headerOnly_length _ _ oo hopts) (by norm_num)) hra
      eqr ?_ ?_ ?_ ?_ ead eaa etc era rfl rfl ?_ hrc ?_ hover ?_ ?_ hsend hni hzone
    · rw [hhdr]; exact eid
    · rw [hhdr]; exact eop
    · rw [hhdr]; exact erd
    · rw [hhdr]; exact ecd
    · cases oo <;> simp [headerOnly, addsOf, Dns.Message.additionalRRs]
    · exact hques
    · intro h; rw [headerOnly_opt]; exact hnone h
    · intro o ho
      obtain ⟨⟨o', ho', hv, hdo⟩, hiff⟩ := hsome o ho
      exact ⟨⟨o', by rw [headerOnly_opt]; exact ho', hv, hdo⟩, hiff⟩

/-! ## The reader's view of a query that decodes -/

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- RFC 6891 6.1.3: `Opt::version` reads VERSION, the TTL's second octet. -/
theorem version_val (o : responder.read.Opt) :
    ∃ v, responder.read.Opt.version o = ok v ∧ v.val = o.ttl.val / 2 ^ 16 % 256 := by
  unfold responder.read.Opt.version
  obtain ⟨sh, hshr, hshv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := o.ttl) (y := 16#i32) (by decide) (by decide))
  have hv : sh.val = o.ttl.val / 2 ^ 16 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv
  refine ⟨sh &&& 255#u32, by simp [hshr], ?_⟩
  rw [UScalar.val_and, show (255#u32).val = 255 from rfl, hv,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- What the responder reads of a query that decodes with QR clear: a whole
header, QR clear in octet 2, the reader's `Query` with the header's ID and
flag word and QDCOUNT, taken whole, its OPT as the decoded message's
(`DnsResponderQuery.whole_opt`), and the OPCODE the decoded header has. -/
theorem decoded_reads (query : Slice U8) (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) :
    12 ≤ query.val.length ∧ Dns.octet (wireOf query.val) 2 < 128 ∧
      ∃ Q evs, responder.read.read query = ok Q ∧
        Q.id.val = Dns.be16 (wireOf query.val) 0 ∧ Q.flags.val = Dns.be16 (wireOf query.val) 2 ∧
        Q.qdcount.val = m.question.length ∧ Q.whole = true ∧
        Q.flags.val / 2048 % 16 = m.header.opcode.val ∧
        DnsResponderRead.Kept Q evs ∧
        (m.opt? = none → Q.opt_present = false ∧ Q.opt = none) ∧
        (∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
          op.payload.val = o.udpPayloadSize.val ∧
          op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk) ∧
        (∃ h evsQ evsAn evsNs evsAr,
          evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
          DnsMessage.QuestionsMatch query evsQ m.question ∧
          DnsMessage.RecordsMatch query .Answer evsAn (m.answer.map .rr) ∧
          DnsMessage.RecordsMatch query .Authority evsNs (m.authority.map .rr) ∧
          DnsMessage.RecordsMatch query .Additional evsAr m.additional) := by
  unfold wireOf at hd ⊢
  obtain ⟨h12w, hhdr, hqlen⟩ := DnsResponderAnswer.decodeWith_header true _ m hd
  have h12 : 12 ≤ query.val.length := by simpa using h12w
  obtain ⟨Q, evs, hread, hid, hfl, hqd, hopp, hwhole, hk, hdecev, -, -⟩ :=
    DnsResponderRead.read_events query hmax h12
  have hev : ∃ h evsQ evsAn evsNs evsAr,
      evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
      DnsMessage.QuestionsMatch query evsQ m.question ∧
      DnsMessage.RecordsMatch query .Answer evsAn (m.answer.map .rr) ∧
      DnsMessage.RecordsMatch query .Authority evsNs (m.authority.map .rr) ∧
      DnsMessage.RecordsMatch query .Additional evsAr m.additional := by
    have h := hdecev
    simp only [show Dns.decodeLenient (List.map (fun b : U8 => UInt8.ofBitVec b.bv) query.val) =
      .ok m from hd] at h
    exact h
  obtain ⟨hn, hs⟩ := DnsResponderQuery.whole_opt query Q evs m hd hopp hk hev
  have o2 := DnsResponderOverflow.octet_of query.val 2 (by omega)
  have b2 : (query.val[2]'(by omega)).val < 256 := by scalar_tac
  have b3 : (query.val[2 + 1]'(by omega)).val < 256 := by scalar_tac
  have h2 := DnsResponderOverflow.be16_octets query.val 2 (by omega)
  have hqr8 : Dns.octet (List.map (fun b : U8 => UInt8.ofBitVec b.bv) query.val) 2 < 128 := by
    have h := congrArg Dns.Header.qr hhdr
    rw [hqr] at h
    simp only [Dns.decodeHeader] at h
    rw [o2] at h ⊢
    have : ¬ ((query.val[2]'(by omega)).val / 128 % 2 = 1) := by
      intro h1; simp [h1] at h
    omega
  refine ⟨h12, hqr8, Q, evs, hread, hid, hfl, by rw [hqd, hqlen], hwhole.mpr ⟨m, hd⟩, ?_, hk, hn, hs,
    hev⟩
  have h := congrArg (fun hd => hd.opcode.val) hhdr
  simp only [Dns.decodeHeader, Dns.bits] at h
  rw [o2] at h
  rw [hfl, h2, h]
  omega

/-! ## OPCODE other than QUERY -/

/-- RFC 8906 3.1.4, RFC 6891 6.1.3: to a query that decodes, with QR clear and
an OPCODE other than QUERY, `Server::answer` replies NOTIMP, or BADVERS when
its OPT asks for a VERSION other than 0, with no question and no record (OPT
when the query had one), changing only the frame; the reply serves the query
(`AnswerServes`) for every responder reading as `Dns.decodeLenient` does,
offering no recursion, on any transport. -/
theorem answer_unsupported_whole (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val ≠ 0) :
    ∃ o self' out', responder.resolve.Server.answer MI self on query out ask = ok (o, self', out') ∧
      Frame MI self self' ∧
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true → p.recursionAvailable = false →
        AnswerServes p t (wireOf query.val) o out' := by
  obtain ⟨h12, hqr8, Q, evs, hread, hid, hfl, -, hW, hopQ, -, hn, hs, -⟩ :=
    decoded_reads query hmax m hd hqr
  obtain ⟨r0, empty, rcode, route, version, allowed⟩ :=
    DnsResponderAnswer.answer_unsupported_finish MI self on query out ask Q h12 hqr8 hread
      (by rw [hopQ]; exact hop)
  have optSeen : Q.opt.isSome = true → Q.opt_present = true := by
    intro h
    cases ho : m.opt? with
    | none => rw [(hn ho).2] at h; cases h
    | some o => exact (hs o ho).1
  have hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ Q.opt_present = true) := by
    rcases allowed with rfl | bad
    · left
      simp [responder.write.NOTIMP, Dns.Rcode.yxDomain]
    · obtain ⟨_, opt, _, has, _, _⟩ := version.mp bad
      exact Or.inr (Or.inr ⟨by rw [bad, responder.write.BADVERS]; rfl,
        optSeen (by simp [has])⟩)
  obtain ⟨length, self', out', run, r, -, value, -, -, -, -, -, -, -, -, -, -, ropt, sender,
      ⟨oo, hr, hlen, htake, hfits, hoo⟩, fr⟩ :=
    DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 rcode on out
      empty hlaw hstage hsect hrc hout hout'
  refine ⟨.Reply length, self', out', route.trans run, fr, fun p t hopq hra => ?_⟩
  subst hr
  have notImpVal : responder.write.NOTIMP.val = Dns.Rcode.notImp := by
    unfold responder.write.NOTIMP Dns.Rcode.notImp; rfl
  have badVersVal : responder.write.BADVERS.val = Dns.Rcode.badVers := by
    unfold responder.write.BADVERS Dns.Rcode.badVers; rfl
  have badIff : rcode.val = Dns.Rcode.badVers ↔ rcode = responder.write.BADVERS := by
    rw [← badVersVal]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt? = oo :=
    headerOnly_opt _ _ _
  rw [hopt] at ropt
  -- The VERSION test the code makes is the decoded OPT's.
  have hverIff : (∃ o, m.opt? = some o ∧ o.version.val ≠ 0) ↔ rcode = responder.write.BADVERS := by
    rw [version]
    constructor
    · rintro ⟨o, ho, hv⟩
      obtain ⟨-, op, hQo, -, hver, -⟩ := hs o ho
      obtain ⟨v, hvok, hvv⟩ := version_val op
      refine ⟨hW, op, v, hQo, hvok, ?_⟩
      intro h0
      apply hv
      rw [← hver, ← hvv, h0]; rfl
    · rintro ⟨-, op, v, hQo, hvok, hv0⟩
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨-, op', hQo', -, hver, -⟩ := hs o ho
        rw [hQo] at hQo'
        cases hQo'
        obtain ⟨v', hvok', hvv⟩ := version_val op
        rw [hvok, ok.injEq] at hvok'
        subst hvok'
        refine ⟨o, rfl, ?_⟩
        intro h0
        apply hv0
        apply UScalar.eq_of_val_eq
        rw [hvv, hver, h0]; rfl
  refine served_header_only p hopq hra t query m hd hqr Q hid hfl rcode.val oo hfits sender
    (fun o h => (hoo o h).2.2.2.2.1) length out' hlen htake ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [value]
    rcases allowed with rfl | rfl
    · rw [notImpVal]; decide
    · rw [badVersVal]; decide
  · rw [value]
    refine Or.inr (Or.inr ⟨⟨hop, ?_⟩, rfl⟩)
    rcases allowed with rfl | rfl
    · exact Or.inr (Or.inl notImpVal)
    · exact Or.inr (Or.inr badVersVal)
  · intro h; exact absurd h.1 hop
  · intro h
    have h1 := (hn h).1
    rw [h1] at ropt
    cases oo with
    | none => rfl
    | some _ => cases ropt
  · intro o ho
    obtain ⟨hpres, op, hQo, -, hver, hdo⟩ := hs o ho
    rw [hpres] at ropt
    cases oo with
    | none => cases ropt
    | some o' =>
      obtain ⟨-, -, hv0, -, -, hdo'⟩ := hoo o' rfl
      refine ⟨⟨o', rfl, hv0, ?_⟩, ?_⟩
      · rw [hdo', hQo]; exact hdo
      · intro _
        rw [value, badIff, ← hverIff]
        exact ⟨fun h => ⟨o, ho, h⟩, fun ⟨o2, ho2, h2⟩ => by
          rw [ho] at ho2; cases ho2; exact h2⟩
  · intro _ _
    rw [value]
    refine ⟨fun h => badIff.mpr (hverIff.mp h), fun h => ?_⟩
    rcases allowed with rfl | hb
    · exact notImpVal
    · exact absurd (hverIff.mpr hb) h
  · intro h0; exact absurd h0 hop

end DnsResponderBare
