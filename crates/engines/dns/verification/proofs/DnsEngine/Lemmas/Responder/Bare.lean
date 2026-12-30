import DnsEngine.Lemmas.Responder.FrameDef
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Answered
import DnsEngine.Lemmas.Responder.Served
import DnsEngine.Lemmas.Responder.Query
import DnsEngine.Lemmas.Responder.Answer
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Read.Version
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Lemmas.Responder.Error.Finish
import DnsEngine.Lemmas.Responder.Error.Flags
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Read.Events
import DnsEngine.Lemmas.Responder.Read.Kept
import DnsEngine.Effect.Responder.Read.Opcode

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


variable {M Z R B O S X : Type}

/-! ## The header of a header-only reply -/

/-- The header a reply's ID and flag word stand for, against the query's
decoded header: QR set, the query's ID, OPCODE, RD and CD (RFC 1035 4.1.1,
RFC 4035 3.2.2), AA, TC, RA and AD clear. -/
structure BareHeader (x : List U8) (id flags rc : Nat) : Prop where
  qr : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).qr = true
  id_eq : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).id =
    (Dns.decodeHeader (wireOf x)).id
  opcode_eq : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).opcode =
    (Dns.decodeHeader (wireOf x)).opcode
  rd_eq : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).rd =
    (Dns.decodeHeader (wireOf x)).rd
  cd_eq : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).cd =
    (Dns.decodeHeader (wireOf x)).cd
  ad : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).ad = false
  aa : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).aa = false
  tc : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).tc = false
  ra : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).ra = false

theorem bare_header (x : List U8) (h12 : 12 ≤ x.length) (id flags rc : Nat)
    (hid : id = Dns.be16 (wireOf x) 0) (hfl : flags = Dns.be16 (wireOf x) 2) :
    BareHeader x id flags rc := by
  unfold wireOf at hid hfl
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
  have _hho := header_of id (flagWord flags rc) hid' (flagWord_lt _ _)
  have e_id := _hho.id_val; have e_qr := _hho.qr; have e_op := _hho.opcode_val
  have e_aa := _hho.aa; have e_tc := _hho.tc; have e_rd := _hho.rd; have e_ra := _hho.ra; have e_z := _hho.z_val
  have fqr := flag_qr flags rc
  have fop := flag_opcode flags rc
  have faa := flag_aa flags rc
  have ftc := flag_tc flags rc
  have frd := flag_rd flags rc
  have fra := flag_ra flags rc
  have fz := flag_z flags rc
  have hf : flags = (x[2]'(by omega)).val * 256 + (x[3]'(by omega)).val := by rw [hfl, h2]
  refine {
    qr := ?_, id_eq := ?_, opcode_eq := ?_, rd_eq := ?_, cd_eq := ?_,
    ad := ?_, aa := ?_, tc := ?_, ra := ?_ }
  · rw [e_qr, fqr]; rfl
  · apply Fin.ext
    rw [e_id]
    unfold wireOf; simp only [Dns.decodeHeader, Dns.bits]
    rw [hid]
    exact (Nat.mod_eq_of_lt (by rw [h0]; omega)).symm
  · apply Fin.ext
    rw [e_op, fop]
    unfold wireOf; simp only [Dns.decodeHeader, Dns.bits, o2]
    rw [hf]; omega
  · rw [e_rd, frd]
    unfold wireOf; simp only [Dns.decodeHeader, o2]
    rw [hf]
    have : ((x[2]'(by omega)).val * 256 + (x[3]'(by omega)).val) / 2 ^ 8 % 2 ^ 1 =
        (x[2]'(by omega)).val % 2 := by omega
    rw [this]
  · unfold Dns.Header.cd
    rw [e_z, fz]
    unfold wireOf; simp only [Dns.decodeHeader, Dns.bits, o3]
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
    simp [Dns.Encode.message, Dns.Encode.header, headerOnly, addsOf]
  | some o =>
    have hop := ho o rfl
    simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.additional, Dns.Encode.opt, headerOnly,
      addsOf, hop]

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
    (hrc : (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode ≠ Dns.Rcode.noError ∧
      (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode ≠ Dns.Rcode.nxDomain ∧
      (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)).rcode ≠ Dns.Rcode.yxDomain)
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
      ¬ Dns.Run.TransferRefusal m (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)) →
      ¬ Dns.Run.ServerFailure (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)) →
      ∀ z ∈ p.zones,
        Dns.Run.ServedZoneRules p.zones m (headerOnly Q.id.val (flagWord Q.flags.val rcode) (addsOf oo)) z) :
    AnswerServes p on (wireOf query.val) (.Reply len) out' := by
  have hdw : Dns.decodeWith p.opq (wireOf query.val) = .ok m := by rw [hopq]; exact hd
  obtain ⟨h12w, hhdr⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have _hbh := bare_header query.val h12 Q.id.val Q.flags.val rcode hid hfl
  have eqr := _hbh.qr; have eid := _hbh.id_eq; have eop := _hbh.opcode_eq; have erd := _hbh.rd_eq
  have ecd := _hbh.cd_eq; have ead := _hbh.ad; have eaa := _hbh.aa; have etc := _hbh.tc; have era := _hbh.ra
  have hwt : wireOf (out'.val.take len.val) = (wireOf out'.val).take len.val := by
    simp [wireOf, List.map_take]
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length htake
    rw [List.length_take, ← hlen] at hl
    have : (wireOf out'.val).length = out'.length := by simp [wireOf, Slice.length]
    omega
  · rw [hwt, htake]
    refine DnsResponderServed.replies_bare p on (wireOf query.val) m _ hdw hqr hfits
      (le_trans (headerOnly_length _ _ oo hopts) (by norm_num)) hra
      eqr ?_ ?_ ?_ ?_ ead eaa etc era rfl rfl rfl hopts hrc ?_ hover ?_ ?_ hsend hni hzone
    · rw [hhdr]; exact eid
    · rw [hhdr]; exact eop
    · rw [hhdr]; exact erd
    · rw [hhdr]; exact ecd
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
  obtain ⟨v, h, -⟩ := DnsEffect.Responder.Read.version_answers o
  exact ⟨v, h, (DnsEffect.Responder.Read.version_effect o v).mp h⟩

/-- What `read` gives on octets that decode, with QR clear, to `m`: the
query `Q` and its events `evs`, field by field. -/
structure DecodedReadsAt (query : Slice U8) (m : Dns.Message) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) : Prop where
  len12 : 12 ≤ query.val.length
  qr_octet : Dns.octet (wireOf query.val) 2 < 128
  ok_eq : responder.read.read query = ok Q
  id_val : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_val : Q.flags.val = Dns.be16 (wireOf query.val) 2
  qdcount_val : Q.qdcount.val = m.question.length
  whole_true : Q.whole = true
  opcode_val : Q.flags.val / 2048 % 16 = m.header.opcode.val
  kept : DnsResponderRead.Kept Q evs
  opt_none : m.opt? = none → Q.opt_present = false ∧ Q.opt = none
  opt_some : ∀ o, m.opt? = some o → Q.opt_present = true ∧ ∃ op, Q.opt = some op ∧
    op.payload.val = o.udpPayloadSize.val ∧
    op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  events : ∃ h evsQ evsAn evsNs evsAr,
    evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
    DnsMessage.QuestionsMatch query evsQ m.question ∧
    (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
    DnsMessage.RecordsMatch query .Answer evsAn (m.answer.map .rr) ∧
    DnsMessage.RecordsMatch query .Authority evsNs (m.authority.map .rr) ∧
    DnsMessage.RecordsMatch query .Additional evsAr m.additional

theorem decoded_reads (query : Slice U8) (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) : ∃ Q evs, DecodedReadsAt query m Q evs := by
  unfold wireOf at hd
  obtain ⟨h12w, hhdr, hqlen⟩ := DnsResponderAnswer.decodeWith_header true _ m hd
  have h12 : 12 ≤ query.val.length := by simpa using h12w
  obtain ⟨Q, evs, _hre⟩ := DnsResponderRead.read_events query hmax h12
  have hread := _hre.ok_eq; have hid := _hre.id_val; have hfl := _hre.flags_val; have hqd := _hre.qdcount_val
  have hopp := _hre.opt_present; have hwhole := _hre.whole_iff; have hk := _hre.kept; have hdecev := _hre.decoded_events
  have hev : ∃ h evsQ evsAn evsNs evsAr,
      evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
      DnsMessage.QuestionsMatch query evsQ m.question ∧
      (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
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
  refine ⟨Q, evs, {
    len12 := h12, qr_octet := hqr8, ok_eq := hread, id_val := hid, flags_val := hfl,
    qdcount_val := by rw [hqd, hqlen], whole_true := hwhole.mpr ⟨m, hd⟩, opcode_val := ?_, kept := hk,
    opt_none := hn, opt_some := hs, events := hev }⟩
  have h := congrArg (fun hd => hd.opcode.val) hhdr
  simp only [Dns.decodeHeader, Dns.bits] at h
  rw [o2] at h
  rw [hfl]
  rw [h2, h]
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
    Nonempty (Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true → p.recursionAvailable = false →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨Q, evs, _hdr⟩ := decoded_reads query hmax m hd hqr
  have h12 := _hdr.len12; have hqr8 := _hdr.qr_octet; have hread := _hdr.ok_eq; have hid := _hdr.id_val
  have hfl := _hdr.flags_val; have hW := _hdr.whole_true; have hopQ := _hdr.opcode_val; have hn := _hdr.opt_none
  have hs := _hdr.opt_some
  obtain ⟨r0, empty, rcode, _hr29⟩ := DnsResponderAnswer.answer_unsupported_finish MI self on query out ask Q h12 hqr8 hread
      (by rw [hopQ]; exact hop)
  obtain ⟨route, version, allowed⟩ := _hr29
  have optSeen : Q.opt.isSome = true → Q.opt_present = true := by
    intro h
    cases ho : m.opt? with
    | none => rw [(hn ho).2] at h; cases h
    | some o => exact (hs o ho).1
  have hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ Q.opt_present = true) := by
    rcases allowed with rfl | bad
    · left
      simp [DnsEffect.Responder.Write.NOTIMP_val, Dns.Rcode.yxDomain]
    · obtain ⟨_, opt, _, _hr28⟩ := version.mp bad; obtain ⟨has, _, _⟩ := _hr28
      exact Or.inr (Or.inr ⟨by rw [bad, DnsEffect.Responder.Write.BADVERS_val]; rfl,
        optSeen (by simp [has])⟩)
  obtain ⟨length, self', out', HO21⟩ := DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 rcode on .AsNeeded out
      empty hlaw hstage hsect hrc hout hout'
  have run := HO21.finish; obtain ⟨r, HR21⟩ := HO21.reply; have value := HR21.rcode_val; have ropt := HR21.opt
  have sender := HR21.sender; have hol := HO21.out_len; obtain ⟨oo, HF21⟩ := HR21.form; have hr := HF21.msg
  have hlen := HF21.size; have htake := HF21.bytes; have hfits := HF21.fits; have hoo := HF21.opt
  have fr := HO21.frame
  refine ⟨{
    outcome := .Reply length, server := self', out' := out', run := route.trans run,
    frame := fr, out_len := hol, serves := fun p t hopq hra => ?_ }⟩
  subst hr
  have notImpVal : responder.write.NOTIMP.val = Dns.Rcode.notImp := by
    rw [DnsEffect.Responder.Write.NOTIMP_val]; rfl
  have badVersVal : responder.write.BADVERS.val = Dns.Rcode.badVers := by
    rw [DnsEffect.Responder.Write.BADVERS_val]; rfl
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
      obtain ⟨_, op, hQo, _hr21⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr21
      obtain ⟨v, hvok, hvv⟩ := version_val op
      refine ⟨hW, op, v, ⟨hQo, hvok, ?_⟩⟩
      intro h0
      apply hv
      rw [← hver, ← hvv, h0]; rfl
    · rintro ⟨-, op, v, ⟨hQo, hvok, hv0⟩⟩
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨_, op', hQo', _hr20⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr20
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
    (fun o h => (hoo o h).options) length out' hlen htake ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [value]
    rcases allowed with rfl | rfl
    · rw [notImpVal]; decide
    · rw [badVersVal]; decide
  · rw [value]
    refine DnsResponderSpec.responseQuestions_iff.mpr (.dropped ⟨hop, ?_⟩ rfl)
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
    obtain ⟨hpres, op, hQo, _hr19⟩ := hs o ho; obtain ⟨-, hver, hdo⟩ := _hr19
    rw [hpres] at ropt
    cases oo with
    | none => cases ropt
    | some o' =>
      have hv0 := (hoo o' rfl).version; have hdo' := (hoo o' rfl).dnssec_ok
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

/-! ## QDCOUNT other than one -/

/-- A query read whole with OPCODE 0 and a QDCOUNT other than one goes to
`finish` with a header-only reply: BADVERS when there is no question and the
OPT asks for a VERSION other than 0, FORMERR otherwise (RFC 9619 4). -/
theorem answer_count_finish (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (Q : responder.read.Query) (hlen : 12 ≤ query.val.length)
    (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hW : Q.whole = true) (hqd : Q.qdcount.val ≠ 1) :
    ∃ rcode r0, responder.write.Reply.empty Q.opt.isSome = ok r0 ∧
      responder.resolve.Server.answer MI self on query out ask =
        responder.write.Server.finish MI self Q { r0 with rcode } on .AsNeeded out ∧
      (rcode = responder.write.BADVERS ↔ Q.qdcount.val = 0 ∧
        ∃ opt version, Q.opt = some opt ∧ responder.read.Opt.version opt = ok version ∧
          version ≠ 0#u32) ∧
      (rcode = responder.write.FORMERR ∨ rcode = responder.write.BADVERS) := by
  obtain ⟨opcode, rop, opval⟩ := DnsEffect.Responder.Read.opcode_answers Q
  have hq1 : Q.qdcount ≠ 1#u16 := fun h => hqd (by rw [h]; rfl)
  have hfb : responder.write.FORMERR ≠ responder.write.BADVERS := by
    rw [DnsEffect.Responder.Write.FORMERR_eq, DnsEffect.Responder.Write.BADVERS_eq]; decide
  obtain ⟨r0, empty⟩ := DnsEffect.Responder.Write.empty_ok Q.opt.isSome
  have whole (o : Option responder.read.Opt) (vok : Bool)
      (ver : DnsEffect.Responder.Resolve.Version Q o vok) :
      DnsEffect.Responder.Resolve.ReplyTo.Whole query _ Q opcode o vok :=
    { head := DnsResponderAnswer.head_of_read query Q hlen hqr hread, opcode := rop,
      isQuery := DnsResponderAnswer.opcode_eq opval hop, whole := hW, version := ver }
  have route (o : Option responder.read.Opt) (vok : Bool)
      (ver : DnsEffect.Responder.Resolve.Version Q o vok) :
      responder.resolve.Server.reply_to MI self on .AsNeeded query out ask =
        responder.write.Server.finish MI self Q
          { r0 with rcode := DnsEffect.Responder.Resolve.countRcode Q.qdcount vok } on .AsNeeded out := by
    rw [DnsEffect.Responder.Resolve.ReplyTo.eq_count (whole o vok ver) hq1 empty,
      DnsResponderAnswer.with_opt_of_version ver]
  rcases Option.eq_none_or_eq_some Q.opt with opt | ⟨o, opt⟩
  · refine ⟨DnsEffect.Responder.Resolve.countRcode Q.qdcount true, r0, empty, ?_⟩
    refine ⟨route none true (.none opt), ?_, ?_⟩
    · simp [DnsEffect.Responder.Resolve.countRcode, hfb, opt]
    · left; simp [DnsEffect.Responder.Resolve.countRcode]
  · obtain ⟨v, version, -⟩ := DnsEffect.Responder.Read.version_answers o
    refine ⟨DnsEffect.Responder.Resolve.countRcode Q.qdcount (v = 0#u32), r0, empty, ?_⟩
    refine ⟨route Q.opt (v = 0#u32) (.some opt version), ?_, ?_⟩
    · constructor
      · intro h
        unfold DnsEffect.Responder.Resolve.countRcode at h
        split at h
        · rename_i h0
          split at h
          · exact absurd h hfb
          · rename_i hv
            have facts : Q.opt = some o ∧ responder.read.Opt.version o = ok v ∧ v ≠ 0#u32 :=
              ⟨opt, version, by simpa using hv⟩
            exact ⟨by rw [h0]; rfl, o, v, facts⟩
        · exact absurd h hfb
      · rintro ⟨h0, o', v', hrest⟩
        obtain ⟨ho', hv', hne⟩ := hrest
        rw [opt] at ho'
        cases ho'
        rw [version, ok.injEq] at hv'
        subst hv'
        have h0' : Q.qdcount = 0#u16 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
        simp [DnsEffect.Responder.Resolve.countRcode, h0', hne]
    · unfold DnsEffect.Responder.Resolve.countRcode
      split
      · split <;> simp
      · simp

/-- The zone rules hold for any error reply with no answer whose RCODE is
none of NOERROR, NXDOMAIN, YXDOMAIN, to a query none of whose questions is in
the zone's class, when the zone itself is structured (`ZoneStructure`). -/
theorem zone_rules_error {zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    (z : Dns.Zone) (cls : Fin (2 ^ 16)) (conf : List Dns.RR) (q r : Dns.Message)
    (hzs : Dns.ZoneStructure z cls conf)
    (h0 : r.rcode ≠ Dns.Rcode.noError) (h3 : r.rcode ≠ Dns.Rcode.nxDomain)
    (h6 : r.rcode ≠ Dns.Rcode.yxDomain)
    (hcls : ∀ qn ∈ q.question, qn.qclass ≠ cls) :
    Dns.Run.ServedZoneRules zones q r (z, cls, conf) := by
  refine Dns.Run.servedZoneRules_of
    ⟨DnsResponderSpec.zoneAnswerComplete_iff.mpr
      { structure_ := hzs, aa := ?_, not_denied := ?_, cname := ?_, complete := ?_, beside := ?_ }, ?_, ?_⟩
    (Dns.Run.dsAtCutRules_of_class fun qn hqn _ => hcls qn hqn) fun _ qn hqn hc => absurd hc (hcls qn hqn)
  · rintro (h | h | h) <;> contradiction
  · intro qn hqn hc; exact absurd hc (hcls qn hqn)
  · rintro (h | h | h) <;> contradiction
  · intro h; contradiction
  · rintro (h | h) <;> contradiction
  · intro qn hqn hc; exact absurd hc (hcls qn hqn)
  · intro _ _ _ _ h
    rcases h with h | ⟨h, -⟩ <;> contradiction

/-- RFC 9619 4, RFC 6891 6.1.3: to a query that decodes with QR clear, OPCODE 0
and a question count other than one, `Server::answer` replies FORMERR, or
BADVERS when it has no question and its OPT asks for a VERSION other than 0,
with no question and no record (OPT when the query had one), changing only
the frame; the reply serves the query for every responder reading as
`Dns.decodeLenient` does, offering no recursion, implementing QUERY, whose
zones are structured, on any transport. -/
theorem answer_count_whole (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (m : Dns.Message) (hd : Dns.decodeLenient (wireOf query.val) = .ok m)
    (hqr : m.header.qr = false) (hop : m.header.opcode.val = 0) (hqd : m.question.length ≠ 1) :
    Nonempty (Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true → p.recursionAvailable = false →
        p.supportedOpcode m.header.opcode = true →
        (∀ z ∈ p.zones, Dns.ZoneStructure z.1 z.2.1 z.2.2) →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨Q, evs, _hdr⟩ := decoded_reads query hmax m hd hqr
  have h12 := _hdr.len12; have hqr8 := _hdr.qr_octet; have hread := _hdr.ok_eq; have hid := _hdr.id_val
  have hfl := _hdr.flags_val; have hqdQ := _hdr.qdcount_val; have hW := _hdr.whole_true; have hopQ := _hdr.opcode_val
  have hn := _hdr.opt_none; have hs := _hdr.opt_some
  obtain ⟨rcode, r0, empty, _hr12⟩ := answer_count_finish MI self on query out ask Q h12 hqr8 hread (by rw [hopQ]; exact hop) hW
      (by rw [hqdQ]; exact hqd)
  obtain ⟨route, version, allowed⟩ := _hr12
  have hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ Q.opt.isSome = true) := by
    rcases allowed with rfl | bad
    · left
      simp [DnsEffect.Responder.Write.FORMERR_val, Dns.Rcode.yxDomain]
    · obtain ⟨_, opt, _, _hr11⟩ := version.mp bad; obtain ⟨has, _, _⟩ := _hr11
      exact Or.inr (Or.inr ⟨by rw [bad, DnsEffect.Responder.Write.BADVERS_val]; rfl, by simp [has]⟩)
  obtain ⟨length, self', out', HO22⟩ := DnsResponderError.finish_header_only_rfc MI self Q Q.opt.isSome r0 rcode on .AsNeeded out
      empty hlaw hstage hsect hrc hout hout'
  have run := HO22.finish; obtain ⟨r, HR22⟩ := HO22.reply; have value := HR22.rcode_val; have ropt := HR22.opt
  have sender := HR22.sender; have hol := HO22.out_len; obtain ⟨oo, HF22⟩ := HR22.form; have hr := HF22.msg
  have hlen := HF22.size; have htake := HF22.bytes; have hfits := HF22.fits; have hoo := HF22.opt
  have fr := HO22.frame
  refine ⟨{
    outcome := .Reply length, server := self', out' := out', run := route.trans run,
    frame := fr, out_len := hol, serves := fun p t hopq hra hsup hzs => ?_ }⟩
  subst hr
  have formErrVal : responder.write.FORMERR.val = Dns.Rcode.formErr := by
    rw [DnsEffect.Responder.Write.FORMERR_val]; rfl
  have badVersVal : responder.write.BADVERS.val = Dns.Rcode.badVers := by
    rw [DnsEffect.Responder.Write.BADVERS_val]; rfl
  have badIff : rcode.val = Dns.Rcode.badVers ↔ rcode = responder.write.BADVERS := by
    rw [← badVersVal]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt? = oo :=
    headerOnly_opt _ _ _
  rw [hopt] at ropt
  have hverIff : (m.question.length = 0 ∧ ∃ o, m.opt? = some o ∧ o.version.val ≠ 0) ↔
      rcode = responder.write.BADVERS := by
    rw [version, hqdQ]
    constructor
    · rintro ⟨hq0, o, ho, hv⟩
      obtain ⟨_, op, hQo, _hr4⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr4
      obtain ⟨v, hvok, hvv⟩ := version_val op
      refine ⟨hq0, op, v, ⟨hQo, hvok, ?_⟩⟩
      intro h0
      apply hv
      rw [← hver, ← hvv, h0]; rfl
    · rintro ⟨hq0, op, v, ⟨hQo, hvok, hv0⟩⟩
      cases ho : m.opt? with
      | none => rw [(hn ho).2] at hQo; cases hQo
      | some o =>
        obtain ⟨_, op', hQo', _hr3⟩ := hs o ho; obtain ⟨-, hver, -⟩ := _hr3
        rw [hQo] at hQo'
        cases hQo'
        obtain ⟨v', hvok', hvv⟩ := version_val op
        rw [hvok, ok.injEq] at hvok'
        subst hvok'
        refine ⟨hq0, o, rfl, ?_⟩
        intro h0
        apply hv0
        apply UScalar.eq_of_val_eq
        rw [hvv, hver, h0]; rfl
  have hrc0 : rcode.val ≠ Dns.Rcode.noError ∧ rcode.val ≠ Dns.Rcode.nxDomain ∧
      rcode.val ≠ Dns.Rcode.yxDomain := by
    rcases allowed with rfl | rfl
    · rw [formErrVal]; decide
    · rw [badVersVal]; decide
  refine served_header_only p hopq hra t query m hd hqr Q hid hfl rcode.val oo hfits sender
    (fun o h => (hoo o h).options) length out' hlen htake (by rw [value]; exact hrc0) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [value]
    by_cases h2 : 1 < m.question.length
    · exact DnsResponderSpec.responseQuestions_iff.mpr (.sublist hop h2 (List.nil_sublist _))
    · have h0 : m.question = [] := by
        apply List.eq_nil_of_length_eq_zero; omega
      rw [h0]; exact DnsResponderSpec.responseQuestions_iff.mpr (.echoed rfl)
  · rintro ⟨-, h2⟩
    rw [value]
    rcases allowed with rfl | hb
    · exact formErrVal
    · obtain ⟨h0, -⟩ := hverIff.mpr hb; omega
  · intro h
    have h1 : Q.opt = none := (hn h).2
    rw [h1] at ropt
    cases oo with
    | none => rfl
    | some _ => cases ropt
  · intro o ho
    obtain ⟨_, op, hQo, _hr2⟩ := hs o ho; obtain ⟨-, hver, hdo⟩ := _hr2
    rw [hQo] at ropt
    cases oo with
    | none => cases ropt
    | some o' =>
      have hv0 := (hoo o' rfl).version; have hdo' := (hoo o' rfl).dnssec_ok
      refine ⟨⟨o', rfl, hv0, ?_⟩, ?_⟩
      · rw [hdo', hQo]; exact hdo
      · intro hov
        have hq01 : m.question.length = 0 := by
          by_contra hne
          exact hov ⟨hop, by omega⟩
        rw [value, badIff, ← hverIff]
        exact ⟨fun h => ⟨hq01, o, ho, h⟩, fun ⟨_, o2, ho2, h2⟩ => by
          rw [ho] at ho2; cases ho2; exact h2⟩
  · intro hns; rw [hsup] at hns; cases hns
  · intro _ hov hv0 _ _ z hz
    have hq0 : m.question = [] := by
      apply List.eq_nil_of_length_eq_zero
      by_contra hne
      exact hov ⟨hop, by omega⟩
    refine zone_rules_error z.1 z.2.1 z.2.2 m _ (hzs z hz) (by rw [value]; exact hrc0.1)
      (by rw [value]; exact hrc0.2.1) (by rw [value]; exact hrc0.2.2) ?_
    rw [hq0]; intro qn hqn; cases hqn

end DnsResponderBare
