import DnsEngine.Lemmas.Responder.UndecodedBase
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Effect.Responder.Resolve.ErrorReply
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Lemmas.Responder.Error.Finish
import DnsEngine.Lemmas.Responder.Error.Flags
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Read.Kept
import DnsEngine.Effect.Responder.Read.Opcode

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsResponderRun DnsResponderLift DnsResponderError DnsResponderFinish DnsResponderEchoed

namespace DnsResponderUndecoded


variable {M Z R B O S X : Type}

/-! ## Routes through `Server::answer` -/

/-- A query read with OPCODE 0 that the reader refused goes to `error`. -/
theorem malformed_route (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) (Q : responder.read.Query)
    (hlen : 12 ≤ query.val.length) (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hW : Q.whole = false) :
    responder.resolve.Server.answer MI self on query out ask =
      responder.resolve.Server.error MI self Q query responder.write.FORMERR on out := by
  obtain ⟨opcode, rop, opval⟩ := DnsEffect.Responder.Read.opcode_answers Q
  exact DnsEffect.Responder.Resolve.Answer.eq_malformed
    (DnsResponderAnswer.head_of_read query Q hlen hqr hread) rop
    (DnsResponderAnswer.opcode_eq opval hop) hW

/-- `error` without the echo: FORMERR with no question when the query
does not have exactly one question read in full. -/
theorem malformed_plain (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (query : Slice U8) (on : responder.Transport) (out : Slice U8)
    (hop : Q.flags.val / 2048 % 16 = 0)
    (hcond : ¬ (Q.qdcount.val = 1 ∧ Q.questions.val = 1)) :
    ∃ r0, responder.write.Reply.empty Q.opt_present = ok r0 ∧
      responder.resolve.Server.error MI self Q query responder.write.FORMERR on out =
        responder.write.Server.finish MI self Q { r0 with rcode := responder.write.FORMERR } on out := by
  obtain ⟨opcode, rop, opval⟩ := DnsEffect.Responder.Read.opcode_answers Q
  have ho0 := DnsResponderAnswer.opcode_eq opval hop
  subst ho0
  obtain ⟨r0, empty⟩ := DnsEffect.Responder.Write.empty_ok Q.opt_present
  refine ⟨r0, empty, DnsEffect.Responder.Resolve.ErrorReply.eq_plain empty rop ?_⟩
  cases he : DnsEffect.Responder.Resolve.echoB Q 0#u16
  · rfl
  · exfalso
    apply hcond
    simp only [DnsEffect.Responder.Resolve.echoB, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨-, h1⟩, hq⟩ := he
    refine ⟨by rw [h1]; rfl, ?_⟩
    rw [hq, h1]; simp

/-- `error` with the echo: the one question read in full, its name
staged by `expand`, echoed in the FORMERR reply. -/
theorem malformed_echo (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (query : Slice U8) (on : responder.Transport) (out : Slice U8)
    (hop : Q.flags.val / 2048 % 16 = 0) (hq1 : Q.qdcount.val = 1) (hqs : Q.questions.val = 1)
    (asked : responder.read.Asked) (hfirst : Q.first = some asked)
    (s : Slice U8) (back : Slice U8 → S)
    (hm : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut self.arenas.stage = ok (s, back))
    (len : Std.Usize) (s1 : Slice U8)
    (hexp : responder.read.expand query asked.name.start s 0#usize = ok (some len, s1)) :
    responder.resolve.Server.error MI self Q query responder.write.FORMERR on out =
      responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
        (echoReply Q.opt_present responder.write.FORMERR len asked) on out := by
  obtain ⟨opcode, rop, opval⟩ := DnsEffect.Responder.Read.opcode_answers Q
  have ho0 := DnsResponderAnswer.opcode_eq opval hop
  subst ho0
  have h1 : Q.qdcount = 1#u16 := UScalar.eq_of_val_eq (by rw [hq1]; rfl)
  have hq : Q.questions = UScalar.cast .Usize Q.qdcount := by
    apply UScalar.eq_of_val_eq; rw [hqs, h1]; simp
  have echo : DnsEffect.Responder.Resolve.echoB Q 0#u16 = true := by
    simp [DnsEffect.Responder.Resolve.echoB, h1, hq]
  obtain ⟨r0, empty⟩ := DnsEffect.Responder.Write.empty_ok Q.opt_present
  rw [DnsEffect.Responder.Resolve.ErrorReply.eq_echoed empty rop echo hfirst hm hexp,
    echoReply_of_empty empty, ((DnsEffect.Responder.Write.empty_effect Q.opt_present r0).mp empty).any]

/-! ## A reply written whole serves the octets -/

/-- `UndecodedReply` from what FORMERR and NOTIMP replies share: the copied
header fields, the question and OPT rules, the sender rules, and FORMERR for
an OPCODE the responder implements, NOTIMP for one it does not. -/
theorem undecoded_reply_of (p : Dns.Run.Responder) (b : Dns.Bytes) (r : Dns.Message)
    (h12 : 12 ≤ b.length) (h128 : Dns.octet b 2 / 128 = 0) (err : Dns.DecodeError)
    (hd : Dns.decodeWith p.opq b = .error err)
    (hqr : r.header.qr = true) (hid : r.header.id.val = Dns.be16 b 0)
    (hop : r.header.opcode.val = Dns.octet b 2 / 8 % 16) (hrd : r.header.rd = (Dns.octet b 2 % 2 == 1))
    (hques : ∀ qs, Dns.receivedQuestions b = some qs →
      Dns.ResponseQuestions r.header.opcode r.rcode qs r.question)
    (ho1 : 1 ≤ (Dns.optScan p.opq b).count → ∃ o, r.opt? = some o ∧ o.version.val = 0)
    (ho2 : ∀ qo, Dns.recoveredOpt p.opq b = some qo → ∃ ro, r.opt? = some ro ∧ ro.dnssecOk = qo.dnssecOk)
    (ho3 : (Dns.optScan p.opq b).count = 0 → (Dns.optScan p.opq b).complete = true → r.opt? = none)
    (hsend : Dns.SenderRules r)
    (hrc : (p.supportedOpcode (Dns.Run.receivedOpcode b) = true → r.rcode = Dns.Rcode.formErr) ∧
      (p.supportedOpcode (Dns.Run.receivedOpcode b) = false → r.rcode = Dns.Rcode.notImp)) :
    Dns.Run.UndecodedReply p b r :=
  ⟨fun h => ⟨h12, h128, ⟨err, hd⟩, ⟨hqr, hid, hop, ⟨hrd, hrc.1 h, hques, ⟨ho1, ho2, ho3, hsend⟩⟩⟩⟩,
    fun h => ⟨h12, h128, ⟨err, hd⟩, ⟨hqr, hid, hop, ⟨hrd, hrc.2 h, hques, ⟨ho1, ho2, ho3, hsend⟩⟩⟩⟩⟩

/-- A reply `finish` wrote whole, of at most 512 octets, that is an
`UndecodedReply` with AD clear meeting the RRSet rules, serves octets that do
not decode (`AnswerServes`). -/
theorem served_undecoded (p : Dns.Run.Responder) (hopq : p.opq = true) (t : Dns.Transport)
    (query : Slice U8) (err : Dns.DecodeError) (hd : Dns.decodeLenient (wireOf query.val) = .error err)
    (r : Dns.Message) (len : Std.Usize) (out' : Slice U8) (hw : Wrote len out' r)
    (hfits : Dns.Wire.MessageFits r) (hsend : Dns.SenderRules r)
    (hund : Dns.Run.UndecodedReply p (wireOf query.val) r) (hrules : Dns.ResponseRRSetRules r)
    (had : r.header.ad = false) (hle : (Dns.Encode.message r).length ≤ 512) :
    AnswerServes p t (wireOf query.val) (.Reply len) out' := by
  obtain ⟨hlen, htake⟩ := hw
  have hdw : Dns.decodeWith p.opq (wireOf query.val) = .error err := by rw [hopq]; exact hd
  have hwt : wireOf (out'.val.take len.val) =
      (out'.val.map (fun x : U8 => UInt8.ofBitVec x.bv)).take len.val := by
    simp [wireOf, List.map_take]
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length htake
    rw [List.length_take, ← hlen] at hl
    have : (out'.val.map (fun x : U8 => UInt8.ofBitVec x.bv)).length = out'.length := by
      simp [Slice.length]
    omega
  · intro src dst rs rd haddr htcp
    rw [hwt, htake]
    exact servedOk_undecoded p t src dst rs rd _ _ err hdw haddr htcp r
      (Dns.Spelling.encodes_message hfits hsend) hund hrules had hle

/-- The responder of a run reads as `Dns.decodeLenient` does and implements
QUERY only. -/
theorem resp_supported (config : responder.Config) (addresses : Slice Address)
    (d : Dns.Run.ServedData) (op : Fin 16) :
    ((respOf config addresses).withData d).supportedOpcode op = (op.val == 0) := by
  simp [respOf, Dns.Run.Responder.withData, Dns.Opcode.query]

/-- The OPCODE the spec reads from the octets is the one the reader's flag word holds. -/
theorem opcode_octets (query : Slice U8) (h12 : 12 ≤ query.val.length) (Q : responder.read.Query)
    (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2) :
    Q.flags.val / 2048 % 16 = Dns.octet (wireOf query.val) 2 / 8 % 16 ∧
      (Q.flags.val / 256 % 2 == 1) = (Dns.octet (wireOf query.val) 2 % 2 == 1) := by
  have h2 := DnsResponderOverflow.be16_octets query.val 2 (by omega)
  have o2 := DnsResponderOverflow.octet_of query.val 2 (by omega)
  have b3 : (query.val[2 + 1]'(by omega)).val < 256 := by scalar_tac
  unfold wireOf at hfl o2 ⊢
  rw [hfl, h2, o2]
  constructor
  · omega
  · have : ((query.val[2]'(by omega)).val * 256 + (query.val[2 + 1]'(by omega)).val) / 256 % 2 =
        (query.val[2]'(by omega)).val % 2 := by omega
    rw [this]

/-! ## OPCODE other than QUERY: NOTIMP -/

/-- RFC 8906 3.1.4, RFC 6891 6.1.1 and 7, RFC 3225 3: to octets of a header
with QR clear that do not decode, whose OPCODE is not QUERY, `Server::answer`
replies NOTIMP with the header fields copied, no question, and OPT exactly
when the octets carry one (VERSION 0, the recovered OPT's DO bit), changing
only the frame; the reply serves the octets (`AnswerServes`) for every
responder reading as `Dns.decodeLenient` does and implementing QUERY only,
on any transport. -/
theorem answer_notimp_undecoded (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (h128 : Dns.octet (wireOf query.val) 2 < 128)
    (err : Dns.DecodeError) (hd : Dns.decodeLenient (wireOf query.val) = .error err)
    (hop : Dns.octet (wireOf query.val) 2 / 8 % 16 ≠ 0) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨Q, evs, _hur⟩ := undecoded_reads query hmax h12 err hd
  have hread := _hur.ok_eq; have hid := _hur.id_val; have hfl := _hur.flags_val
  have hopp := _hur.opt_present; have hW := _hur.whole_false; have hk := _hur.kept; have hrec := _hur.recovered_opt
  obtain ⟨hopv, hrdv⟩ := opcode_octets query h12 Q hfl
  obtain ⟨r0, empty, rcode, _hr22⟩ := DnsResponderAnswer.answer_unsupported_finish MI self on query out ask Q h12 h128 hread
      (by rw [hopv]; exact hop)
  obtain ⟨route, version, allowed⟩ := _hr22
  have hrcN : rcode = responder.write.NOTIMP := by
    rcases allowed with h | h
    · exact h
    · obtain ⟨hw, -⟩ := version.mp h
      rw [hW] at hw; cases hw
  subst hrcN
  obtain ⟨length, self', out', HO41⟩ := DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 responder.write.NOTIMP on out
      empty hlaw htr hstage hsect (Or.inl (by simp [DnsEffect.Responder.Write.NOTIMP_val, Dns.Rcode.yxDomain])) hout hout'
  have run := HO41.finish; obtain ⟨r, HR41⟩ := HO41.reply; have value := HR41.rcode_val; have ropt := HR41.opt
  have sender := HR41.sender; have hol := HO41.out_len; obtain ⟨oo, HF41⟩ := HR41.form; have hr := HF41.msg
  have hlen := HF41.size; have htake := HF41.bytes; have hfits := HF41.fits; have hoo := HF41.opt
  have fr := HO41.frame
  refine ⟨{
    outcome := .Reply length, server := self', out' := out', run := route.trans run,
    frame := fr, out_len := hol, serves := fun p t hopq hsup => ?_ }⟩
  subst hr
  have notImpVal : responder.write.NOTIMP.val = Dns.Rcode.notImp := by
    rw [DnsEffect.Responder.Write.NOTIMP_val]; rfl
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val responder.write.NOTIMP.val) (addsOf oo)).opt? = oo :=
    DnsResponderBare.headerOnly_opt _ _ _
  rw [hopt] at ropt
  have _hho := header_octets query.val h12 Q.id.val Q.flags.val
    responder.write.NOTIMP.val hid hfl
  have eqr := _hho.qr; have eid := _hho.id_val; have eop := _hho.opcode_val; have erd := _hho.rd
  have ead := _hho.ad
  obtain ⟨o1, o2, o3⟩ := opt_rules query Q evs hk hopp hrec oo ropt
    (fun o h => ⟨(hoo o h).version, (hoo o h).dnssec_ok⟩)
  have hsupB : p.supportedOpcode (Dns.Run.receivedOpcode (wireOf query.val)) = false := by
    rw [hsup]; simp [Dns.Run.receivedOpcode, hop]
  refine served_undecoded p hopq t query err hd _ length out' ⟨hlen, htake⟩ hfits sender ?_
    (DnsResponderServed.rules_no_records _ rfl rfl (by cases oo <;> simp [headerOnly, addsOf, Dns.Message.additionalRRs]))
    ead (le_trans (DnsResponderBare.headerOnly_length _ _ oo (fun o h => (hoo o h).options))
      (by norm_num))
  refine undecoded_reply_of p (wireOf query.val) _ (by simpa [wireOf] using h12) (by omega) err
    (by rw [hopq]; exact hd) eqr eid eop erd ?_ (by rw [hopt, hopq]; exact o1)
    (by rw [hopt, hopq]; exact o2) (by rw [hopt, hopq]; exact o3) sender
    ⟨(fun h => by rw [hsupB] at h; cases h), (fun _ => by rw [value, notImpVal])⟩
  intro qs _
  refine DnsResponderSpec.responseQuestions_iff.mpr
    (.dropped ⟨?_, Or.inr (Or.inl (by rw [value, notImpVal]))⟩ rfl)
  show (Dns.decodeHeader _).opcode.val ≠ 0
  rw [eop]; exact hop

/-! ## OPCODE QUERY: FORMERR -/

/-- A question section that decodes has QDCOUNT questions. -/
theorem received_length (b : Dns.Bytes) (qs : List Dns.Question)
    (h : Dns.receivedQuestions b = some qs) : qs.length = Dns.be16 b 4 := by
  unfold Dns.receivedQuestions at h
  split at h
  · rename_i qs1 p1 t1 hdq
    simp only [Option.some.injEq] at h
    subst h
    exact DnsResponderOverflow.decodeQuestions_length b _ _ _ _ _ _ hdq
  · cases h

/-- RFC 1035 4.1.1, RFC 9619 4: FORMERR with no question, to octets with OPCODE
QUERY that do not decode and whose question section is not one question read
in full. -/
theorem formerr_plain (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (h128 : Dns.octet (wireOf query.val) 2 < 128)
    (err : Dns.DecodeError) (hd : Dns.decodeLenient (wireOf query.val) = .error err)
    (hop : Dns.octet (wireOf query.val) 2 / 8 % 16 = 0)
    (Q : responder.read.Query) (evs : List fictionet_proto_dns.dns_message.Event)
    (hread : responder.read.read query = ok Q)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (hopp : Q.opt_present = decide ((Dns.optScan true (wireOf query.val)).count > 0))
    (hW : Q.whole = false) (hk : DnsResponderRead.Kept Q evs)
    (hrec : ∀ o, Dns.recoveredOpt true (wireOf query.val) = some o → DnsMessage.FirstOptRec query evs o)
    (hcond : ¬ (Q.qdcount.val = 1 ∧ Q.questions.val = 1))
    (hques : ∀ qs, Dns.receivedQuestions (wireOf query.val) = some qs → qs.length ≠ 1) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨hopv, hrdv⟩ := opcode_octets query h12 Q hfl
  have route := malformed_route MI self on query out ask Q h12 h128 hread (by rw [hopv]; exact hop) hW
  obtain ⟨r0, empty, hmal⟩ := malformed_plain MI self Q query on out (by rw [hopv]; exact hop) hcond
  obtain ⟨length, self', out', HO42⟩ := DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 responder.write.FORMERR on out
      empty hlaw htr hstage hsect (Or.inl (by simp [DnsEffect.Responder.Write.FORMERR_val, Dns.Rcode.yxDomain])) hout hout'
  have run := HO42.finish; obtain ⟨r, HR42⟩ := HO42.reply; have value := HR42.rcode_val; have ropt := HR42.opt
  have sender := HR42.sender; have hol := HO42.out_len; obtain ⟨oo, HF42⟩ := HR42.form; have hr := HF42.msg
  have hlen := HF42.size; have htake := HF42.bytes; have hfits := HF42.fits; have hoo := HF42.opt
  have fr := HO42.frame
  refine ⟨{
    outcome := .Reply length, server := self', out' := out', run := by rw [route, hmal]; exact run,
    frame := fr, out_len := hol, serves := fun p t hopq hsup => ?_ }⟩
  subst hr
  have formErrVal : responder.write.FORMERR.val = Dns.Rcode.formErr := by
    rw [DnsEffect.Responder.Write.FORMERR_val]; rfl
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val responder.write.FORMERR.val) (addsOf oo)).opt? = oo :=
    DnsResponderBare.headerOnly_opt _ _ _
  rw [hopt] at ropt
  have _hho := header_octets query.val h12 Q.id.val Q.flags.val
    responder.write.FORMERR.val hid hfl
  have eqr := _hho.qr; have eid := _hho.id_val; have eop := _hho.opcode_val; have erd := _hho.rd
  have ead := _hho.ad
  obtain ⟨o1, o2, o3⟩ := opt_rules query Q evs hk hopp hrec oo ropt
    (fun o h => ⟨(hoo o h).version, (hoo o h).dnssec_ok⟩)
  have hsupB : p.supportedOpcode (Dns.Run.receivedOpcode (wireOf query.val)) = true := by
    rw [hsup]; simp [Dns.Run.receivedOpcode, hop]
  refine served_undecoded p hopq t query err hd _ length out' ⟨hlen, htake⟩ hfits sender ?_
    (DnsResponderServed.rules_no_records _ rfl rfl (by cases oo <;> simp [headerOnly, addsOf, Dns.Message.additionalRRs]))
    ead (le_trans (DnsResponderBare.headerOnly_length _ _ oo (fun o h => (hoo o h).options))
      (by norm_num))
  refine undecoded_reply_of p (wireOf query.val) _ (by simpa [wireOf] using h12) (by omega) err
    (by rw [hopq]; exact hd) eqr eid eop erd ?_ (by rw [hopt, hopq]; exact o1)
    (by rw [hopt, hopq]; exact o2) (by rw [hopt, hopq]; exact o3) sender
    ⟨(fun _ => by rw [value, formErrVal]), (fun h => by rw [hsupB] at h; cases h)⟩
  intro qs hqs
  have hne := hques qs hqs
  show Dns.ResponseQuestions (Dns.decodeHeader _).opcode _ qs []
  cases qs with
  | nil => exact DnsResponderSpec.responseQuestions_iff.mpr (.echoed rfl)
  | cons q0 rest =>
    refine DnsResponderSpec.responseQuestions_iff.mpr (.sublist (by rw [eop]; exact hop) ?_ (List.nil_sublist _))
    cases rest with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

/-- RFC 1035 4.1.1, RFC 1034 6.2.1: FORMERR with the question, to octets with
OPCODE QUERY that do not decode and whose question section is one question,
read in full. -/
theorem formerr_echo (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (h128 : Dns.octet (wireOf query.val) 2 < 128)
    (err : Dns.DecodeError) (hd : Dns.decodeLenient (wireOf query.val) = .error err)
    (hop : Dns.octet (wireOf query.val) 2 / 8 % 16 = 0)
    (Q : responder.read.Query) (evs : List fictionet_proto_dns.dns_message.Event)
    (hread : responder.read.read query = ok Q)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (hqd : Q.qdcount.val = Dns.be16 (wireOf query.val) 4)
    (hopp : Q.opt_present = decide ((Dns.optScan true (wireOf query.val)).count > 0))
    (hW : Q.whole = false) (hk : DnsResponderRead.Kept Q evs)
    (hrec : ∀ o, Dns.recoveredOpt true (wireOf query.val) = some o → DnsMessage.FirstOptRec query evs o)
    (q0 : Dns.Question) (hrq : Dns.receivedQuestions (wireOf query.val) = some [q0])
    (h : fictionet_proto_dns.dns_message.Header) (evsQ rest : List fictionet_proto_dns.dns_message.Event)
    (hevs : evs = .Header h :: (evsQ ++ rest)) (hqm : DnsMessage.QuestionsMatch query evsQ [q0])
    (hhead : ∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12)
    (hrest : ∀ e ∈ rest, match e with | .Record _ _ => True | _ => False) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨hopv, hrdv⟩ := opcode_octets query h12 Q hfl
  have route := malformed_route MI self on query out ask Q h12 h128 hread (by rw [hopv]; exact hop) hW
  have hqs1 : Q.questions.val = 1 := by
    rw [hk.2.1, hevs, count_received query [q0] h evsQ rest hqm hrest]; rfl
  have hqd1 : Q.qdcount.val = 1 := by
    rw [hqd, ← received_length _ _ hrq]; rfl
  obtain ⟨asked, _hfa⟩ :=
    first_asked_received query [q0] hrq Q evs hk h evsQ rest hevs hqm hhead q0 [] rfl
  have hfirst := _hfa.first_eq; have hstart := _hfa.start_12; have hkind := _hfa.kind_eq; have hclass := _hfa.class_eq
  have hat := _hfa.name_at; have hle := _hfa.name_fits; have hv := _hfa.name_valid
  obtain ⟨s, back, hm, _hr5⟩ := echo_finish_b MI self Q Q.opt_present on query out asked q0 responder.write.FORMERR hlaw htr st0 hst0 hstl
      hmax0 hrows1 hsec hmax hat hle hv hstart hkind.symm hclass.symm
      (Or.inl (by simp [DnsEffect.Responder.Write.FORMERR_val, Dns.Rcode.yxDomain])) hout hout'
  obtain ⟨len1, s1, hexp, _hr6⟩ := _hr5; obtain ⟨len, self', out', _hr7⟩ := _hr6
  obtain ⟨hfin, hfr, hol, _hr8⟩ := _hr7; obtain ⟨hw, hfits, hsend, _hr9⟩ := _hr8
  obtain ⟨hrcv, hlenE⟩ := _hr9
  have hmal := malformed_echo MI self Q query on out (by rw [hopv]; exact hop) hqd1 hqs1 asked hfirst
    s back hm len1 s1 hexp
  refine ⟨{
    outcome := .Reply len, server := self', out' := out', run := by rw [route, hmal]; exact hfin,
    frame := hfr, out_len := hol, serves := fun p t hopq hsup => ?_ }⟩
  have formErrVal : responder.write.FORMERR.val = Dns.Rcode.formErr := by
    rw [DnsEffect.Responder.Write.FORMERR_val]; rfl
  have hH : (echoMsgB self.config.udp_payload Q responder.write.FORMERR q0 Q.opt_present).header =
      Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagWord Q.flags.val responder.write.FORMERR.val)) := by
    simp [echoMsgB, hdrOf, DnsResponderTrunc.reply, flagsAT_ff]
  have hopt : (echoMsgB self.config.udp_payload Q responder.write.FORMERR q0 Q.opt_present).opt? =
      (if Q.opt_present then some (optOf self.config.udp_payload responder.write.FORMERR.val (doOf Q) false)
        else none) := by
    unfold echoMsgB; rw [DnsResponderTrunc.reply_opt]
  have _hho := header_octets query.val h12 Q.id.val Q.flags.val
    responder.write.FORMERR.val hid hfl
  have eqr := _hho.qr; have eid := _hho.id_val; have eop := _hho.opcode_val; have erd := _hho.rd
  have ead := _hho.ad
  obtain ⟨o1, o2, o3⟩ := opt_rules query Q evs hk hopp hrec
    (if Q.opt_present then some (optOf self.config.udp_payload responder.write.FORMERR.val (doOf Q) false)
      else none)
    (by cases Q.opt_present <;> rfl)
    (fun o ho => by
      cases hb : Q.opt_present
      · rw [hb] at ho; cases ho
      · rw [hb] at ho; simp only [↓reduceIte, Option.some.injEq] at ho; subst ho; exact ⟨rfl, rfl⟩)
  have hsupB : p.supportedOpcode (Dns.Run.receivedOpcode (wireOf query.val)) = true := by
    rw [hsup]; simp [Dns.Run.receivedOpcode, hop]
  refine served_undecoded p hopq t query err hd _ len out' hw hfits hsend ?_
    (DnsResponderServed.rules_no_records _ (by simp [echoMsgB, DnsResponderTrunc.reply])
      (by simp [echoMsgB, DnsResponderTrunc.reply]) (by unfold echoMsgB; rw [DnsResponderTrunc.reply_additionalRRs]))
    (by rw [hH]; exact ead) (le_trans hlenE (by norm_num))
  refine undecoded_reply_of p (wireOf query.val) _ (by simpa [wireOf] using h12) (by omega) err
    (by rw [hopq]; exact hd) (by rw [hH]; exact eqr) (by rw [hH]; exact eid) (by rw [hH]; exact eop)
    (by rw [hH]; exact erd) ?_ (by rw [hopt, hopq]; exact o1)
    (by rw [hopt, hopq]; exact o2) (by rw [hopt, hopq]; exact o3) hsend
    ⟨(fun _ => by rw [hrcv, formErrVal]), (fun h => by rw [hsupB] at h; cases h)⟩
  intro qs hqs
  rw [hrq, Option.some.injEq] at hqs
  subst hqs
  exact Or.inl (by simp [echoMsgB, DnsResponderTrunc.reply])

/-- RFC 1035 4.1.1, RFC 1034 6.2.1, RFC 9619 4, RFC 6891 6.1.1 and 7, RFC 3225
3: to octets of a header with QR clear that do not decode, with OPCODE QUERY,
`Server::answer` replies FORMERR with the header fields copied, the question
echoed when the question section is one question read in full (none
otherwise), and OPT exactly when the octets carry one (VERSION 0, the
recovered OPT's DO bit), changing only the frame; the reply serves the octets
(`AnswerServes`) for every responder reading as `Dns.decodeLenient` does and
implementing QUERY only, on any transport. -/
theorem answer_formerr_undecoded (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (h128 : Dns.octet (wireOf query.val) 2 < 128)
    (err : Dns.DecodeError) (hd : Dns.decodeLenient (wireOf query.val) = .error err)
    (hop : Dns.octet (wireOf query.val) 2 / 8 % 16 = 0) :
    Nonempty (DnsResponderBare.Answered MI self on query out ask fun o out' =>
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out') := by
  obtain ⟨Q, evs, _hur⟩ := undecoded_reads query hmax h12 err hd
  have hread := _hur.ok_eq; have hid := _hur.id_val; have hfl := _hur.flags_val; have hqd := _hur.qdcount_val
  have hopp := _hur.opt_present; have hW := _hur.whole_false; have hk := _hur.kept
  have hqs := _hur.received_questions; have hrec := _hur.recovered_opt
  have hstage : ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st ∧
      1 ≤ st.length ∧ st.length + 65600 ≤ Usize.max := ⟨st0, hst0, by omega, hmax0⟩
  have hsect : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows ∧
      1 ≤ rows.length := by
    obtain ⟨rows, h⟩ := hsec; exact ⟨rows, h, hrows1 rows h⟩
  cases hr : Dns.receivedQuestions (wireOf query.val) with
  | none =>
    rw [hr] at hqs
    refine formerr_plain MI self on query out ask hlaw htr hstage hsect (by omega) hout' h12 h128 err hd hop
      Q evs hread hid hfl hopp hW hk hrec ?_ (fun qs h => by rw [hr] at h; cases h)
    rintro ⟨h1, hq1⟩
    rw [hk.2.1] at hq1
    rw [hqd] at h1
    omega
  | some qs =>
    rw [hr] at hqs
    obtain ⟨h, evsQ, rest, _hr4⟩ := hqs; obtain ⟨hevs, hqm, hhead, hrest⟩ := _hr4
    have hlq := received_length _ _ hr
    by_cases h1 : qs.length = 1
    · obtain ⟨q0, rfl⟩ : ∃ q0, qs = [q0] := by
        cases qs with
        | nil => simp at h1
        | cons q0 rest0 =>
          cases rest0 with
          | nil => exact ⟨q0, rfl⟩
          | cons _ _ => simp at h1
      exact formerr_echo MI self on query out ask hlaw htr st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax
        h12 h128 err hd hop Q evs hread hid hfl hqd hopp hW hk hrec q0 hr h evsQ rest hevs hqm hhead hrest
    · refine formerr_plain MI self on query out ask hlaw htr hstage hsect (by omega) hout' h12 h128 err hd hop
        Q evs hread hid hfl hopp hW hk hrec ?_ (fun qs' h' => by
          rw [hr, Option.some.injEq] at h'; subst h'; exact h1)
      rintro ⟨hq1, -⟩
      rw [hqd, ← hlq] at hq1
      exact h1 hq1

/-! ## The branch put together -/

/-- `DnsResponderAnswerAll.UndecodedServes` for any invariant `Good` that
gives `Ready` and survives the frame, on lawful arenas. -/
theorem undecoded_serves (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hready : ∀ config s, Good config s → DnsResponderAnswerAll.Ready MI s)
    (hframe : ∀ config s s1, Good config s → DnsResponderBare.Frame MI s s1 → Good config s1) :
    DnsResponderAnswerAll.UndecodedServes MI Good := by
  intro config s on query out ask o s' out' err hg hout hout' hq h12 h128 hd hrun
  have hrd := hready config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  have hsec := hrd.sections
  have hrows1 := hrd.rows_pos
  have hmax : query.val.length + 65600 ≤ Usize.max := by simpa [Slice.length] using hq
  have hfr : ∀ s1, DnsResponderBare.Frame MI s s1 → Good config s1 := fun s1 h => hframe config s s1 hg h
  have hstage : ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      1 ≤ st.length ∧ st.length + 65600 ≤ Usize.max := ⟨st0, hst0, by omega, hmax0⟩
  have hsect : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
      1 ≤ rows.length := by
    obtain ⟨rows, h⟩ := hsec; exact ⟨rows, h, hrows1 rows h⟩
  by_cases hop : Dns.octet (wireOf query.val) 2 / 8 % 16 = 0
  · exact DnsResponderAnswerAll.of_branch MI Good config s on query out ask o s' out' hfr hrun (by
      obtain ⟨w⟩ := answer_formerr_undecoded MI s on query out ask hlaw hrd.truncate_as_needed
        st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax h12 h128 err hd hop
      exact ⟨{ w with
        serves := fun addresses conn =>
          w.serves _ _ (DnsResponderAnswerAll.resp_facts config addresses _).1
            (resp_supported config addresses _) }⟩)
  · exact DnsResponderAnswerAll.of_branch MI Good config s on query out ask o s' out' hfr hrun (by
      obtain ⟨w⟩ := answer_notimp_undecoded MI s on query out ask hlaw hrd.truncate_as_needed
        hstage hsect (by omega) hout' hmax h12 h128 err hd hop
      exact ⟨{ w with
        serves := fun addresses conn =>
          w.serves _ _ (DnsResponderAnswerAll.resp_facts config addresses _).1
            (resp_supported config addresses _) }⟩)

/-- `AnswerContracts.answer`'s statement from the branches proved, with only
the lookup branch (`LookupServes`) left as a premise, for any invariant `Good`
that gives `Ready` and survives the frame. -/
theorem answer_of_lookup (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop)
    (hready : ∀ config s, Good config s → DnsResponderAnswerAll.Ready MI s)
    (hframe : ∀ config s s1, Good config s → DnsResponderBare.Frame MI s s1 → Good config s1)
    (hL : DnsResponderAnswerAll.LookupServes MI Good) :
    DnsResponderArena.MemoryLawful MI → ∀ config s on query out ask o s' out',
      Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
      query.length + 65600 ≤ Usize.max →
      responder.resolve.Server.answer MI s on query out ask = ok (o, s', out') →
      Good config s' ∧ dataOf MI s' = dataOf MI s ∧ out'.length = out.length ∧
      ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
        (tOf on conn) (wireOf query.val) o out' := fun hlaw =>
  DnsResponderAnswerAll.answer_of_branches MI Good hready hframe hL
    (undecoded_serves MI Good hlaw hready hframe) hlaw

/-- The store invariant supplies the sizes and well-formed zones read by
the answer branches. -/
theorem store_ready (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (s : responder.Server M Z R B O S X)
    (good : DnsResponderStore.StoreGood MI config s) :
    DnsResponderAnswerAll.Ready MI s := by
  obtain ⟨rows, stage, _har⟩ := good.sizes.arenas
  have readRows := _har.sections_ref; have readStage := _har.stage_ref
  have enoughRows := _har.sections_ge; have stageSize := _har.stage_room; have headroom := _har.stage_max
  refine
    { stage := ⟨stage, readStage, (by omega), headroom⟩, sections := ⟨rows, readRows⟩, rows_pos := ?_,
      zones := ?_, truncate_as_needed := good.sizes.truncate_as_needed }
  · intro rs read
    rw [readRows, Result.ok.injEq] at read
    subst rs
    omega
  · intro zone member
    have rules := good.zones zone member
    refine ⟨rules.zone_structure, ?_⟩
    simp only [dataOf, List.mem_map] at member
    obtain ⟨⟨row, i⟩, present, rfl⟩ := member
    obtain ⟨bound, equal⟩ := List.mem_zipIdx' present
    have cls := (good.zoneRowsOk i bound).cls
    change 1 ≤ row.class.val ∧ row.class.val ≤ 253
    rw [equal]
    omega

/-- The responder call contracts from the store and answer proofs, once
the ordinary lookup branch is available. -/
def contracts_of_lookup (MI : responder.Memory M Z R B O S X)
    (lookup : DnsResponderAnswerAll.LookupServes MI (DnsResponderStore.StoreGood MI)) :
    AnswerContracts MI where
  Good := DnsResponderStore.StoreGood MI
  new := fun _ => DnsResponderStore.new_good MI
  store := DnsResponderStore.store_good
  answer := answer_of_lookup MI _ (store_ready MI) (by
    intro config s s' good frame
    obtain ⟨stage, sections, scratch, _hr1⟩ := frame; obtain ⟨rfl, stageLength, sectionsLength⟩ := _hr1
    exact good.frame MI stage sections scratch stageLength sectionsLength) lookup

end DnsResponderUndecoded
