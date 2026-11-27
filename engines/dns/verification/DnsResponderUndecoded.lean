import DnsResponderAnswerAll
import DnsResponderStore

/-! # The replies to octets that do not decode, against `AnswerServes`

A query of a header's octets with QR clear that does not decode is answered
NOTIMP when its OPCODE is not QUERY (RFC 8906 3.1.4) and FORMERR otherwise
(RFC 1035 4.1.1), with the header fields copied, OPT exactly when the octets
carry one (RFC 6891 6.1.1, 7) with the recovered OPT's DO bit (RFC 3225 3),
and, for FORMERR, the one question of the query echoed when the question
section decodes (RFC 1034 6.2.1).

* `servedOk_undecoded`: a reply that is an `UndecodedReply` serves the octets.
* `answer_notimp_undecoded`, `answer_formerr_undecoded`: the two branches.
* `undecoded_serves`: `DnsResponderAnswerAll.UndecodedServes` for any
  invariant that gives `Ready` and survives the frame.
* `answer_of_lookup`: `AnswerContracts.answer`'s statement with only the
  lookup branch left as a premise. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError DnsResponderFinish DnsResponderEchoed

namespace DnsResponderUndecoded

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## The spec side -/

/-- `Dns.recoveredOpt` recovers an OPT only when `Dns.optScan` counts exactly one. -/
theorem recovered_count (opq : Bool) (b : Dns.Bytes) (o : Dns.Opt)
    (h : Dns.recoveredOpt opq b = some o) : (Dns.optScan opq b).count = 1 := by
  unfold Dns.recoveredOpt at h
  by_cases hl : b.length < 12
  · simp [hl] at h
  simp only [hl, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  by_cases hc : (Dns.optScan opq b).count = 1
  · exact hc
  · simp [hc] at h

/-- A reply with no RR outside OPT meets the RRSet rules. -/
theorem rules_no_records (r : Dns.Message) (han : r.answer = []) (hns : r.authority = [])
    (har : r.additionalRRs = []) : Dns.ResponseRRSetRules r := by
  have hrecs : r.records = [] := by
    simp [Dns.Message.records, han, hns, har]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rw [hrecs] at ha; cases ha
  · rw [hrecs]; exact List.Pairwise.nil
  · intro a ha; rw [han] at ha; cases ha
  · intro a ha; rw [hns] at ha; cases ha
  · intro a ha; rw [har] at ha; cases ha

/-- RFC 1035 4.1.1, RFC 8906 3.1.4, RFC 6891 6.1.1 and 7: a reply to octets that
do not decode serves them when it is an `UndecodedReply` meeting the RRSet
rules with AD clear, at most 512 octets (so within every channel's limit), and
addressed as the transport asks. -/
theorem servedOk_undecoded (p : Dns.Run.Responder) (on : Dns.Transport)
    (src dst rs rd : Dns.Endpoint) (b rb : Dns.Bytes) (err : Dns.DecodeError)
    (hq : Dns.decodeWith p.opq b = .error err)
    (haddr : on = .udp → Dns.UdpReplyAddressing p.permitted p.addresses src dst rs rd)
    (htcp : ∀ c, on = .tcp c → rs = dst ∧ rd = src)
    (r : Dns.Message) (henc : Dns.Encodes r rb) (hund : Dns.Run.UndecodedReply p b r)
    (hrules : Dns.ResponseRRSetRules r) (had : r.header.ad = false) (hlen : rb.length ≤ 512) :
    Dns.Run.ServedOk p ⟨on, src, dst, b, some (rs, rd, rb), false⟩ := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs' rd' rb' hr
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  refine ⟨⟨rfl, fun _ _ => rfl⟩, haddr, htcp, ?_, ?_⟩
  · intro err' _
    refine ⟨r, henc, hund, hrules, (fun _ h => by rw [had] at h; cases h), ?_, ?_⟩
    · cases on with
      | udp =>
        dsimp only
        cases Dns.recoveredOpt p.opq b with
        | none => exact hlen
        | some o => exact le_trans hlen (le_max_left _ _)
      | tcp c =>
        dsimp only
        have : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
        omega
    · intro _; exact le_trans hlen (le_max_left _ _)
  · intro q' hq'; rw [hq] at hq'; cases hq'

/-- The header a reply's ID and flag word stand for, read against the octets
`x` it answers: QR set, the octets' ID, OPCODE and RD (RFC 1035 4.1.1), AD,
AA, TC and RA clear. -/
theorem header_octets (x : List U8) (h12 : 12 ≤ x.length) (id flags rc : Nat)
    (hid : id = Dns.be16 (wireOf x) 0) (hfl : flags = Dns.be16 (wireOf x) 2) :
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).qr = true ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).id.val =
      Dns.be16 (wireOf x) 0 ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).opcode.val =
      Dns.octet (wireOf x) 2 / 8 % 16 ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).rd =
      (Dns.octet (wireOf x) 2 % 2 == 1) ∧
    (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).ad = false := by
  obtain ⟨eqr, eid, eop, erd, -, ead, -, -, -⟩ :=
    DnsResponderBare.bare_header x h12 id flags rc hid hfl
  refine ⟨eqr, ?_, ?_, ?_, ead⟩
  · rw [eid]
    simp only [Dns.decodeHeader, Dns.bits]
    exact Nat.mod_eq_of_lt (DnsMessage.be16_lt _ _)
  · rw [eop]
    simp only [Dns.decodeHeader, Dns.bits]
  · rw [erd]; rfl

/-- The OPT rules an undecoded reply must meet (RFC 6891 6.1.1 and 7, RFC
3225 3), for a reply whose OPT `oo` is present exactly when the reader saw one,
at VERSION 0, with the DO bit of the OPT the query keeps. -/
theorem opt_rules (query : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) (hk : DnsResponderRead.Kept Q evs)
    (hopp : Q.opt_present = decide ((Dns.optScan true (wireOf query.val)).count > 0))
    (hrec : ∀ o, Dns.recoveredOpt true (wireOf query.val) = some o → DnsMessage.FirstOptRec query evs o)
    (oo : Option Dns.Opt) (hiso : oo.isSome = Q.opt_present)
    (hoo : ∀ o, oo = some o → o.version.val = 0 ∧ o.dnssecOk = doOf Q) :
    (1 ≤ (Dns.optScan true (wireOf query.val)).count → ∃ o, oo = some o ∧ o.version.val = 0) ∧
    (∀ qo, Dns.recoveredOpt true (wireOf query.val) = some qo →
      ∃ ro, oo = some ro ∧ ro.dnssecOk = qo.dnssecOk) ∧
    ((Dns.optScan true (wireOf query.val)).count = 0 →
      (Dns.optScan true (wireOf query.val)).complete = true → oo = none) := by
  have hsome : 1 ≤ (Dns.optScan true (wireOf query.val)).count → ∃ o, oo = some o := by
    intro h1
    have : oo.isSome = true := by rw [hiso, hopp]; simp only [decide_eq_true_eq]; omega
    exact Option.isSome_iff_exists.mp this
  refine ⟨fun h1 => ?_, fun qo hqo => ?_, fun h0 _ => ?_⟩
  · obtain ⟨o, ho⟩ := hsome h1
    exact ⟨o, ho, (hoo o ho).1⟩
  · have h1 := recovered_count true _ qo hqo
    obtain ⟨o, ho⟩ := hsome (by omega)
    obtain ⟨op, hQo, -, -, hdo⟩ := DnsResponderRead.kept_recovered query Q evs qo hk (hrec qo hqo)
    refine ⟨o, ho, ?_⟩
    rw [(hoo o ho).2, doOf_eq Q op hQo, hdo]
  · have : oo.isSome = false := by rw [hiso, hopp]; simpa using h0
    simpa using this

/-- What the responder reads of octets that do not decode: a whole header,
QR clear, the reader's `Query` with the header's ID, flag word and QDCOUNT,
refused (`whole` clear), OPT seen exactly when `Dns.optScan` counts one, the
first question and first OPT as `Kept`, the question events of a question
section that decodes, fewer question events than QDCOUNT otherwise, and the
recovered OPT as the first OPT event. -/
theorem undecoded_reads (query : Slice U8) (hmax : query.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (err : Dns.DecodeError)
    (hd : Dns.decodeLenient (wireOf query.val) = .error err) :
    ∃ Q evs, responder.read.read query = ok Q ∧
      Q.id.val = Dns.be16 (wireOf query.val) 0 ∧ Q.flags.val = Dns.be16 (wireOf query.val) 2 ∧
      Q.qdcount.val = Dns.be16 (wireOf query.val) 4 ∧
      Q.opt_present = decide ((Dns.optScan true (wireOf query.val)).count > 0) ∧
      Q.whole = false ∧ DnsResponderRead.Kept Q evs ∧
      (match Dns.receivedQuestions (wireOf query.val) with
       | some qs =>
         ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧
           DnsMessage.QuestionsMatch query evsQ qs ∧
           (∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12) ∧
           (∀ e ∈ rest, match e with | .Record _ _ => True | _ => False)
       | none => evs.countP DnsResponderRead.isQuestionEvent < Dns.be16 (wireOf query.val) 4) ∧
      (∀ o, Dns.recoveredOpt true (wireOf query.val) = some o → DnsMessage.FirstOptRec query evs o) := by
  obtain ⟨Q, evs, hread, hid, hfl, hqd, hopp, hwhole, hk, -, hqs, hrec⟩ :=
    DnsResponderRead.read_events query hmax h12
  refine ⟨Q, evs, hread, hid, hfl, hqd, hopp, ?_, hk, ?_, hrec⟩
  · cases hW : Q.whole
    · rfl
    · obtain ⟨m, hm⟩ := hwhole.mp hW
      have : Dns.decodeLenient (wireOf query.val) = .ok m := hm
      rw [hd] at this; cases this
  · have hqs' := hqs
    cases hr : Dns.receivedQuestions (wireOf query.val) with
    | none =>
      have : Dns.receivedQuestions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) query.val) = none := hr
      rw [this] at hqs'
      exact hqs'.2
    | some qs =>
      have : Dns.receivedQuestions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) query.val) = some qs := hr
      rw [this] at hqs'
      exact hqs'

/-- The question events the reader gave for a question section that decodes
are as many as its questions. -/
theorem count_received (query : Slice U8) (qs : List Dns.Question) (h : fictionet_proto_dns.dns_message.Header)
    (evsQ rest : List fictionet_proto_dns.dns_message.Event)
    (hqm : DnsMessage.QuestionsMatch query evsQ qs)
    (hrest : ∀ e ∈ rest, match e with | .Record _ _ => True | _ => False) :
    (.Header h :: (evsQ ++ rest)).countP DnsResponderRead.isQuestionEvent = qs.length := by
  have hq : ∀ e ∈ evsQ, DnsResponderRead.isQuestionEvent e = true := by
    clear hrest
    induction evsQ generalizing qs with
    | nil => intro e he; cases he
    | cons e es ih =>
      intro e' he'
      cases e with
      | Header _ | Record _ _ => cases qs <;> simp [DnsMessage.QuestionsMatch] at hqm
      | Question qev =>
        cases qs with
        | nil => simp [DnsMessage.QuestionsMatch] at hqm
        | cons q qs' =>
          simp only [DnsMessage.QuestionsMatch] at hqm
          rcases List.mem_cons.mp he' with rfl | hmem
          · rfl
          · exact ih qs' hqm.2.2.2.2.2 e' hmem
  have hr : ∀ e ∈ rest, DnsResponderRead.isQuestionEvent e = false := by
    intro e he
    have := hrest e he
    cases e <;> simp_all [DnsResponderRead.isQuestionEvent]
  rw [List.countP_cons, List.countP_append, List.countP_eq_length.mpr hq,
    List.countP_eq_zero.mpr (fun e he => by simp [hr e he])]
  simp [DnsResponderRead.isQuestionEvent, DnsMessage.questionsMatch_length query evsQ qs hqm]

/-- The first question the reader kept, for octets whose question section
decodes with at least one question: its name starts right after the header,
its QTYPE and QCLASS are the decoded question's, and the name is written
there in full. -/
theorem first_asked_received (query : Slice U8) (qs : List Dns.Question)
    (hrq : Dns.receivedQuestions (wireOf query.val) = some qs) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) (hk : DnsResponderRead.Kept Q evs)
    (h : fictionet_proto_dns.dns_message.Header) (evsQ rest : List fictionet_proto_dns.dns_message.Event)
    (hevs : evs = .Header h :: (evsQ ++ rest)) (hqm : DnsMessage.QuestionsMatch query evsQ qs)
    (hhead : ∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12)
    (q0 : Dns.Question) (qs' : List Dns.Question) (hq : qs = q0 :: qs') :
    ∃ asked, Q.first = some asked ∧ asked.name.start.val = 12 ∧
      asked.kind.val = q0.qtype.val ∧ asked.class.val = q0.qclass.val ∧
      Dns.Wire.At (wireOf query.val) 12 q0.qname.flat ∧
      12 + q0.qname.flat.length ≤ query.length ∧ q0.qname.Valid := by
  rw [hq] at hqm
  cases evsQ with
  | nil => simp [DnsMessage.QuestionsMatch] at hqm
  | cons e rest0 =>
    cases e with
    | Header _ => simp [DnsMessage.QuestionsMatch] at hqm
    | Record _ _ => simp [DnsMessage.QuestionsMatch] at hqm
    | Question qev =>
      simp only [DnsMessage.QuestionsMatch] at hqm
      obtain ⟨hk1, hc1, -, -, -, -⟩ := hqm
      have hs12 := hhead qev rest0 rfl
      have hfirst : DnsResponderRead.firstAsked evs = some ⟨qev.name.wire, qev.kind, qev.class⟩ := by
        rw [hevs]
        simp [DnsResponderRead.firstAsked, List.findSome?_cons]
      have hqs : ∃ p t, Dns.decodeQuestions (wireOf query.val) (Dns.be16 (wireOf query.val) 4) [] 12 =
          .ok (q0 :: qs', p, t) := by
        unfold Dns.receivedQuestions at hrq
        split at hrq
        · rename_i qs1 p1 t1 hdq
          simp only [Option.some.injEq] at hrq
          rw [hrq, hq] at hdq
          exact ⟨p1, t1, hdq⟩
        · cases hrq
      obtain ⟨p, t, hqs⟩ := hqs
      have hfirstq : ∃ e t', Dns.decodeQuestion (wireOf query.val) [] 12 = .ok (q0, e, t') := by
        cases hc : Dns.be16 (wireOf query.val) 4 with
        | zero =>
          rw [hc] at hqs
          simp [Dns.decodeQuestions, pure, Except.pure] at hqs
        | succ k =>
          rw [hc] at hqs
          simp only [Dns.decodeQuestions, Bind.bind, Except.bind] at hqs
          cases hd1 : Dns.decodeQuestion (wireOf query.val) [] 12 with
          | error _ => rw [hd1] at hqs; cases hqs
          | ok r =>
            obtain ⟨q', e', t'⟩ := r
            rw [hd1] at hqs
            simp only at hqs
            cases hd2 : Dns.decodeQuestions (wireOf query.val) k t' e' with
            | error _ => rw [hd2] at hqs; cases hqs
            | ok r2 =>
              rw [hd2] at hqs
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq] at hqs
              exact ⟨e', t', by rw [hqs.1.1]⟩
      obtain ⟨e, t', hdq⟩ := hfirstq
      obtain ⟨hat, hle, hv⟩ := DnsResponderEcho.first_name_flat _ q0 e t' hdq
      refine ⟨⟨qev.name.wire, qev.kind, qev.class⟩, by rw [hk.1, hfirst], hs12, hk1, hc1, hat, ?_, hv⟩
      simpa [wireOf, Slice.length] using hle

/-! ## The FORMERR reply that echoes the question -/

/-- The reply with the question, no RR and OPT exactly when `b`. -/
def echoMsgB (payload : Std.U16) (Q : responder.read.Query) (rcode : Std.U16) (q : Dns.Question)
    (b : Bool) : Dns.Message :=
  DnsResponderTrunc.reply (hdrOf Q rcode) [q] [] []
    (if b then some (optOf payload rcode.val (doOf Q) false) else none) []

/-- `finish` on the reply echoing a question staged in full by `expand`, with
OPT exactly when `b` (`echo_finish` for any `b`): the reply goes out whole. -/
theorem echo_finish_b (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (b : Bool) (on : responder.Transport) (query out : Slice U8)
    (asked : responder.read.Asked) (q : Dns.Question) (rcode : Std.U16)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (st0 : Slice U8) (hst0 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st0)
    (hstl : 262 ≤ st0.length) (hmax0 : st0.length + 65600 ≤ Usize.max)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hsec : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hqm : query.val.length + 65600 ≤ Usize.max)
    (hat : Dns.Wire.At (wireOf query.val) 12 q.qname.flat) (hle : 12 + q.qname.flat.length ≤ query.length)
    (hv : q.qname.Valid) (hstart : asked.name.start.val = 12) (ht : q.qtype.val = asked.kind.val)
    (hc : q.qclass.val = asked.class.val)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ (rcode.val = Dns.Rcode.badVers ∧ b = true))
    (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ s back, MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut self.arenas.stage = ok (s, back) ∧
    ∃ len1 s1, responder.read.expand query asked.name.start s 0#usize = ok (some len1, s1) ∧
      ∃ len self' out', responder.write.Server.finish MI
          { self with arenas := { self.arenas with stage := back s1 } } Q
          (echoReply b rcode len1 asked) on out = ok (.Reply len, self', out') ∧
        DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
        Wrote len out' (echoMsgB self.config.udp_payload Q rcode q b) ∧
        Dns.Wire.MessageFits (echoMsgB self.config.udp_payload Q rcode q b) ∧
        Dns.SenderRules (echoMsgB self.config.udp_payload Q rcode q b) ∧
        (echoMsgB self.config.udp_payload Q rcode q b).rcode = rcode.val ∧
        (Dns.Encode.message (echoMsgB self.config.udp_payload Q rcode q b)).length ≤ 288 := by
  obtain ⟨hlz, hlr, hlb, hlo, hls, hlx⟩ := hlaw
  obtain ⟨s, back, hm, hr, hb⟩ := hls self.arenas.stage
  rw [hst0, ok.injEq] at hr
  subst hr
  refine ⟨st0, back, hm, ?_⟩
  have hfl : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hnl : q.qname.length < q.qname.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    clear hat hle hfl hv
    induction q.qname <;> simp_all; omega
  obtain ⟨r, cur', hexp, hr, hcur⟩ := DnsResponderEcho.expand_flat query 0#usize (by omega) q.qname hv.1
    asked.name.start 0#usize 0#usize st0 (by rw [hstart]; exact hat) (by rw [hstart]; exact hle)
    (by simp; omega) (by simp only [Slice.length] at hstl ⊢; simp; omega) (by omega)
    (by simp; simp [Slice.length] at hle; omega)
  refine ⟨r, cur', hexp, ?_⟩
  have hrv : r.val = q.qname.flat.length := by rw [hr]; simp
  have hcl : cur'.length = st0.length := by
    have := DnsResponderEcho.copied_length query.val st0.val asked.name.start.val
      ((0#usize : Std.Usize).val + (0#usize : Std.Usize).val) q.qname.flat.length
      (by rw [hstart]; simpa [Slice.length] using hle) (by simp [Slice.length] at hstl ⊢; omega)
    simp only [Slice.length]; rw [hcur, this]
  have hst' := hb cur' hcl
  obtain ⟨rows, hrows⟩ := hsec
  have h1 := hrows1 rows hrows
  -- the question staged in full at the front
  have htk : cur'.val.take r.val = (query.val.drop 12).take q.qname.flat.length := by
    rw [hcur, hrv, hstart]
    simp only [DnsResponderEcho.copied, show (0#usize : Std.Usize).val = 0 from rfl, Nat.add_zero,
      List.take_zero, List.nil_append]
    apply List.take_left'
    simp [Slice.length] at hle ⊢; omega
  have hatq : Dns.Wire.At (wireOf (cur'.val.take r.val)) 0 q.qname.flat := by
    rw [htk]
    refine ⟨[], ?_⟩
    have := Dns.Wire.at_slice hat
    simp only [Dns.slice] at this
    simp only [wireOf, List.map_take, List.map_drop, List.drop_zero, List.append_nil] at this ⊢
    exact this
  have hpre : DnsResponderFinish.PreStaged MI { self with arenas := { self.arenas with stage := back cur' } }
      (echoReply b rcode r asked) [q] [] [] ([] ++ []) := by
    refine ⟨cur', rows, hst', hrows, ?_, by rw [hcl]; exact hmax0, h1, rfl, rfl, by simp [echoReply],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [echoReply]; rw [hrv, hcl]; omega
    · simp only [echoReply]; simp only [Slice.length] at h1 ⊢
      cases b
      · simp
      · simp; omega
    · intro _
      exact ⟨q.qname, q.qtype, q.qclass, rfl, by simpa [echoReply] using hatq, by simp [echoReply, hrv],
        hv, by simp [echoReply, ht], by simp [echoReply, hc]⟩
    · intro h; simp [echoReply] at h
    · simp [echoReply, List.slice]
    · simp [echoReply, List.slice]
    · simp [echoReply, List.slice]
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := header_of Q.id.val (flagsAT Q.flags.val rcode.val false false)
    hid (flagsAT_lt _ _ _ _)
  have hz : (hdrOf Q rcode).z.val < 4 := by
    simp only [hdrOf]; rw [a8, fa_z]; omega
  have hqr : (hdrOf Q rcode).qr = true := by
    simp only [hdrOf]; rw [a2, fa_qr]; rfl
  have hrc16 : rcode.val ≤ 16 := by
    have hyx : Dns.Rcode.yxDomain = 6 := rfl
    have hbv : Dns.Rcode.badVers = 16 := rfl
    omega
  have hrcv : (echoMsgB self.config.udp_payload Q rcode q b).rcode = rcode.val := by
    unfold echoMsgB Dns.Message.rcode
    rw [DnsResponderTrunc.reply_opt]
    have hr4 : (hdrOf Q rcode).rcode.val = rcode.val % 16 := by
      simp only [hdrOf, DnsResponderTrunc.reply]; rw [a9, fa_rcode]; rfl
    cases hq : b with
    | true =>
      simp only [↓reduceIte, optOf, DnsResponderTrunc.reply]
      rw [hr4]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DnsResponderTrunc.reply]
      rw [hr4]
      rcases hrc with h | ⟨-, h⟩
      · have hyx : Dns.Rcode.yxDomain = 6 := rfl
        omega
      · rw [hq] at h; cases h
  obtain ⟨hfits, hsend, hrules⟩ := echo_rules (hdrOf Q rcode) q hv
    (if b then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none)
    (fun o ho => by
      cases hq : b
      · rw [hq] at ho; cases ho
      · rw [hq] at ho; simp only [↓reduceIte, Option.some.injEq] at ho; subst ho; exact ⟨rfl, rfl⟩) hz hqr (by
      have := hrcv
      unfold echoMsgB at this
      rw [this]
      rcases hrc with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by simp [h2]⟩)
  have hoptfor : DnsResponderFinish.optFor
      ({ self with arenas := { self.arenas with stage := back cur' } } : responder.Server M Z R B O S X).config.udp_payload
      Q (echoReply b rcode r asked) =
      (if b then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none) := by
    unfold DnsResponderFinish.optFor echoReply; rfl
  have hlenE : (Dns.Encode.message (echoMsgB self.config.udp_payload Q rcode q b)).length ≤ 288 := by
    unfold echoMsgB
    rw [message_length]
    have hq4 := question_length q.qname q.qtype q.qclass
    have hfl' : q.qname.flat.length ≤ 255 := hfl
    have hqq : ([q].flatMap Dns.Encode.question).length = q.qname.flat.length + 4 := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hq4
    rw [hqq]
    cases hq : b
    · simp only [Bool.false_eq_true, ↓reduceIte, addsOf, List.flatMap_nil, List.length_nil]
      omega
    · simp only [↓reduceIte, addsOf, List.flatMap_cons, List.flatMap_nil, List.length_nil,
        List.append_nil, Dns.Encode.additional, Dns.Encode.opt, optOf, List.length_append,
        Dns.Wire.length_beBytes, List.length_singleton, Bool.false_eq_true]
      omega
  obtain ⟨room, hroom, len, self'', out', hfin, hfr, hol, hsent⟩ := DnsResponderFinish.finish_gen MI
    { self with arenas := { self.arenas with stage := back cur' } } Q (echoReply b rcode r asked)
    on [q] [] [] [] [] ⟨hlz, hlr, hlb, hlo, hls, hlx⟩ hpre rfl rfl (by simp [echoReply]; exact hrc16)
    (by rw [hoptfor]; simpa [echoReply, hdrOf] using hfits)
    (by rw [hoptfor]; simpa [echoReply, hdrOf] using hsend)
    (by rw [hoptfor]; simpa [echoReply, hdrOf] using hrules)
    (by rw [hoptfor]; have := hlenE; unfold echoMsgB at this; simp [echoReply, hdrOf] at this ⊢; omega)
    out hout hout'
  obtain ⟨-, hroom512⟩ : ∃ l, 512 ≤ room.val := by
    obtain ⟨l, hl, hlv⟩ := DnsResponderError.limit_ge on Q self.config.udp_payload
    rw [hroom, ok.injEq] at hl; subst hl; exact ⟨room, hlv⟩
  refine ⟨len, self'', out', hfin, DnsResponderFinish.Frame.trans ⟨back cur', self.arenas.sections,
    self.scratch, rfl, fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨cur', hst', hcl⟩,
    fun x hx => ⟨x, hx, rfl⟩⟩ hfr, hol, ?_⟩
  have hlenE' := hlenE
  rw [hoptfor] at hsent
  have hE : DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val (echoReply b rcode r asked).rcode.val
        (echoReply b rcode r asked).aa false))) [q] [] []
      (if b then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none) ([] ++ []) =
      echoMsgB self.config.udp_payload Q rcode q b := by
    simp [echoMsgB, echoReply, hdrOf]
  rw [hE] at hsent
  rcases hsent with ⟨-, hw⟩ | ⟨hbig, -⟩ | ⟨hbig, -⟩
  · exact ⟨hw, by simpa [echoMsgB] using hfits, by simpa [echoMsgB] using hsend, hrcv, hlenE'⟩
  · omega
  · omega

/-! ## Routes through `Server::answer` -/

/-- A query read with OPCODE 0 that the reader refused goes to `malformed`. -/
theorem malformed_route (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) (Q : responder.read.Query)
    (hlen : 12 ≤ query.val.length) (hqr : Dns.octet (wireOf query.val) 2 < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hW : Q.whole = false) :
    responder.resolve.Server.answer MI self on query out ask =
      responder.resolve.Server.malformed MI self Q query on out := by
  have h2 : 2 < query.val.length := by omega
  have hbyte : (query.val[2]'h2).val < 128 := by
    simpa [DnsResponderAnswer.octet_two, h2] using hqr
  have hs : ¬ Slice.len query < 12#usize := by scalar_tac
  obtain ⟨opcode, rop, opval⟩ := DnsResponderOverflow.opcode_spec Q
  have ho0 : opcode = 0#u16 := by apply UScalar.eq_of_val_eq; rw [opval, hop]; rfl
  subst ho0
  unfold responder.resolve.Server.answer
  simp [DnsResponderAnswer.names_octet_two, h2, hs, Nat.not_le.mpr hbyte, hread, rop, hW]

/-- `malformed` without the echo: FORMERR with no question when the query
does not have exactly one question read in full. -/
theorem malformed_plain (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (query : Slice U8) (on : responder.Transport) (out : Slice U8)
    (hop : Q.flags.val / 2048 % 16 = 0)
    (hcond : ¬ (Q.qdcount.val = 1 ∧ Q.questions.val = 1)) :
    ∃ r0, responder.write.Reply.empty Q.opt_present = ok r0 ∧
      responder.resolve.Server.malformed MI self Q query on out =
        responder.write.Server.finish MI self Q { r0 with rcode := responder.write.FORMERR } on out := by
  obtain ⟨opcode, rop, opval⟩ := DnsResponderOverflow.opcode_spec Q
  have ho0 : opcode = 0#u16 := by apply UScalar.eq_of_val_eq; rw [opval, hop]; rfl
  subst ho0
  obtain ⟨whole, id, flags, qdcount, questions, first, opts, optQ, opt_present⟩ := Q
  have hopc : ∀ f, responder.read.Query.opcode
      ⟨whole, id, flags, qdcount, questions, f, opts, optQ, opt_present⟩ = ok 0#u16 := by
    intro f; rw [← rop]; rfl
  simp only at hcond ⊢
  refine ⟨_, rfl, ?_⟩
  unfold responder.resolve.Server.malformed
  by_cases h1 : qdcount = 1#u16
  · subst h1
    have hq : ¬ questions = UScalar.cast .Usize (1#u16 : Std.U16) := by
      intro h; apply hcond; refine ⟨rfl, ?_⟩; rw [h]; simp
    simp [responder.write.Reply.empty, hopc, hq, lift]
  · simp [responder.write.Reply.empty, hopc, h1, lift]

/-- `malformed` with the echo: the one question read in full, its name
staged by `expand`, echoed in the FORMERR reply. -/
theorem malformed_echo (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (query : Slice U8) (on : responder.Transport) (out : Slice U8)
    (hop : Q.flags.val / 2048 % 16 = 0) (hq1 : Q.qdcount.val = 1) (hqs : Q.questions.val = 1)
    (asked : responder.read.Asked) (hfirst : Q.first = some asked)
    (s : Slice U8) (back : Slice U8 → S)
    (hm : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut self.arenas.stage = ok (s, back))
    (len : Std.Usize) (s1 : Slice U8)
    (hexp : responder.read.expand query asked.name.start s 0#usize = ok (some len, s1)) :
    responder.resolve.Server.malformed MI self Q query on out =
      responder.write.Server.finish MI { self with arenas := { self.arenas with stage := back s1 } } Q
        (echoReply Q.opt_present responder.write.FORMERR len asked) on out := by
  obtain ⟨opcode, rop, opval⟩ := DnsResponderOverflow.opcode_spec Q
  have ho0 : opcode = 0#u16 := by apply UScalar.eq_of_val_eq; rw [opval, hop]; rfl
  subst ho0
  obtain ⟨whole, id, flags, qdcount, questions, first, opts, optQ, opt_present⟩ := Q
  have hopc : ∀ f, responder.read.Query.opcode
      ⟨whole, id, flags, qdcount, questions, f, opts, optQ, opt_present⟩ = ok 0#u16 := by
    intro f; rw [← rop]; rfl
  simp only at hq1 hqs hfirst ⊢
  subst hfirst
  have h1 : qdcount = 1#u16 := UScalar.eq_of_val_eq (by rw [hq1]; rfl)
  subst h1
  have hq : questions = UScalar.cast .Usize (1#u16 : Std.U16) := by
    apply UScalar.eq_of_val_eq; rw [hqs]; simp
  subst hq
  unfold responder.resolve.Server.malformed
  simp [responder.write.Reply.empty, hopc, lift, hm, hexp, echoReply]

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
  ⟨fun h => ⟨h12, h128, ⟨err, hd⟩, hqr, hid, hop, hrd, hrc.1 h, hques, ho1, ho2, ho3, hsend⟩,
    fun h => ⟨h12, h128, ⟨err, hd⟩, hqr, hid, hop, hrd, hrc.2 h, hques, ho1, ho2, ho3, hsend⟩⟩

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
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (hmax : query.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (h128 : Dns.octet (wireOf query.val) 2 < 128)
    (err : Dns.DecodeError) (hd : Dns.decodeLenient (wireOf query.val) = .error err)
    (hop : Dns.octet (wireOf query.val) 2 / 8 % 16 ≠ 0) :
    ∃ o self' out', responder.resolve.Server.answer MI self on query out ask = ok (o, self', out') ∧
      DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out' := by
  obtain ⟨Q, evs, hread, hid, hfl, -, hopp, hW, hk, -, hrec⟩ := undecoded_reads query hmax h12 err hd
  obtain ⟨hopv, hrdv⟩ := opcode_octets query h12 Q hfl
  obtain ⟨r0, empty, rcode, route, version, allowed⟩ :=
    DnsResponderAnswer.answer_unsupported_finish MI self on query out ask Q h12 h128 hread
      (by rw [hopv]; exact hop)
  have hrcN : rcode = responder.write.NOTIMP := by
    rcases allowed with h | h
    · exact h
    · obtain ⟨hw, -⟩ := version.mp h
      rw [hW] at hw; cases hw
  subst hrcN
  obtain ⟨length, self', out', run, r, -, value, -, -, -, -, -, -, -, -, -, -, ropt, sender, hol,
      ⟨oo, hr, hlen, htake, hfits, hoo⟩, fr⟩ :=
    DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 responder.write.NOTIMP on out
      empty hlaw hstage hsect (Or.inl (by simp [responder.write.NOTIMP, Dns.Rcode.yxDomain])) hout hout'
  refine ⟨.Reply length, self', out', route.trans run, fr, hol, fun p t hopq hsup => ?_⟩
  subst hr
  have notImpVal : responder.write.NOTIMP.val = Dns.Rcode.notImp := by
    unfold responder.write.NOTIMP Dns.Rcode.notImp; rfl
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val responder.write.NOTIMP.val) (addsOf oo)).opt? = oo :=
    DnsResponderBare.headerOnly_opt _ _ _
  rw [hopt] at ropt
  obtain ⟨eqr, eid, eop, erd, ead⟩ := header_octets query.val h12 Q.id.val Q.flags.val
    responder.write.NOTIMP.val hid hfl
  obtain ⟨o1, o2, o3⟩ := opt_rules query Q evs hk hopp hrec oo ropt
    (fun o h => ⟨(hoo o h).2.2.1, (hoo o h).2.2.2.2.2⟩)
  have hsupB : p.supportedOpcode (Dns.Run.receivedOpcode (wireOf query.val)) = false := by
    rw [hsup]; simp [Dns.Run.receivedOpcode, hop]
  refine served_undecoded p hopq t query err hd _ length out' ⟨hlen, htake⟩ hfits sender ?_
    (rules_no_records _ rfl rfl (by cases oo <;> simp [headerOnly, addsOf, Dns.Message.additionalRRs]))
    ead (le_trans (DnsResponderBare.headerOnly_length _ _ oo (fun o h => (hoo o h).2.2.2.2.1))
      (by norm_num))
  refine undecoded_reply_of p (wireOf query.val) _ (by simpa [wireOf] using h12) (by omega) err
    (by rw [hopq]; exact hd) eqr eid eop erd ?_ (by rw [hopt, hopq]; exact o1)
    (by rw [hopt, hopq]; exact o2) (by rw [hopt, hopq]; exact o3) sender
    ⟨(fun h => by rw [hsupB] at h; cases h), (fun _ => by rw [value, notImpVal])⟩
  intro qs _
  refine Or.inr (Or.inr ⟨⟨?_, Or.inr (Or.inl (by rw [value, notImpVal]))⟩, rfl⟩)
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
    ∃ o self' out', responder.resolve.Server.answer MI self on query out ask = ok (o, self', out') ∧
      DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out' := by
  obtain ⟨hopv, hrdv⟩ := opcode_octets query h12 Q hfl
  have route := malformed_route MI self on query out ask Q h12 h128 hread (by rw [hopv]; exact hop) hW
  obtain ⟨r0, empty, hmal⟩ := malformed_plain MI self Q query on out (by rw [hopv]; exact hop) hcond
  obtain ⟨length, self', out', run, r, -, value, -, -, -, -, -, -, -, -, -, -, ropt, sender, hol,
      ⟨oo, hr, hlen, htake, hfits, hoo⟩, fr⟩ :=
    DnsResponderError.finish_header_only_rfc MI self Q Q.opt_present r0 responder.write.FORMERR on out
      empty hlaw hstage hsect (Or.inl (by simp [responder.write.FORMERR, Dns.Rcode.yxDomain])) hout hout'
  refine ⟨.Reply length, self', out', by rw [route, hmal]; exact run, fr, hol, fun p t hopq hsup => ?_⟩
  subst hr
  have formErrVal : responder.write.FORMERR.val = Dns.Rcode.formErr := by
    unfold responder.write.FORMERR Dns.Rcode.formErr; rfl
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val responder.write.FORMERR.val) (addsOf oo)).opt? = oo :=
    DnsResponderBare.headerOnly_opt _ _ _
  rw [hopt] at ropt
  obtain ⟨eqr, eid, eop, erd, ead⟩ := header_octets query.val h12 Q.id.val Q.flags.val
    responder.write.FORMERR.val hid hfl
  obtain ⟨o1, o2, o3⟩ := opt_rules query Q evs hk hopp hrec oo ropt
    (fun o h => ⟨(hoo o h).2.2.1, (hoo o h).2.2.2.2.2⟩)
  have hsupB : p.supportedOpcode (Dns.Run.receivedOpcode (wireOf query.val)) = true := by
    rw [hsup]; simp [Dns.Run.receivedOpcode, hop]
  refine served_undecoded p hopq t query err hd _ length out' ⟨hlen, htake⟩ hfits sender ?_
    (rules_no_records _ rfl rfl (by cases oo <;> simp [headerOnly, addsOf, Dns.Message.additionalRRs]))
    ead (le_trans (DnsResponderBare.headerOnly_length _ _ oo (fun o h => (hoo o h).2.2.2.2.1))
      (by norm_num))
  refine undecoded_reply_of p (wireOf query.val) _ (by simpa [wireOf] using h12) (by omega) err
    (by rw [hopq]; exact hd) eqr eid eop erd ?_ (by rw [hopt, hopq]; exact o1)
    (by rw [hopt, hopq]; exact o2) (by rw [hopt, hopq]; exact o3) sender
    ⟨(fun _ => by rw [value, formErrVal]), (fun h => by rw [hsupB] at h; cases h)⟩
  intro qs hqs
  have hne := hques qs hqs
  show Dns.ResponseQuestions (Dns.decodeHeader _).opcode _ qs []
  cases qs with
  | nil => exact Or.inl rfl
  | cons q0 rest =>
    refine Or.inr (Or.inl ⟨by rw [eop]; exact hop, ?_, List.nil_sublist _⟩)
    cases rest with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

/-- RFC 1035 4.1.1, RFC 1034 6.2.1: FORMERR with the question, to octets with
OPCODE QUERY that do not decode and whose question section is one question,
read in full. -/
theorem formerr_echo (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (hlaw : DnsResponderArena.MemoryLawful MI)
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
    ∃ o self' out', responder.resolve.Server.answer MI self on query out ask = ok (o, self', out') ∧
      DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out' := by
  obtain ⟨hopv, hrdv⟩ := opcode_octets query h12 Q hfl
  have route := malformed_route MI self on query out ask Q h12 h128 hread (by rw [hopv]; exact hop) hW
  have hqs1 : Q.questions.val = 1 := by
    rw [hk.2.1, hevs, count_received query [q0] h evsQ rest hqm hrest]; rfl
  have hqd1 : Q.qdcount.val = 1 := by
    rw [hqd, ← received_length _ _ hrq]; rfl
  obtain ⟨asked, hfirst, hstart, hkind, hclass, hat, hle, hv⟩ :=
    first_asked_received query [q0] hrq Q evs hk h evsQ rest hevs hqm hhead q0 [] rfl
  obtain ⟨s, back, hm, len1, s1, hexp, len, self', out', hfin, hfr, hol, hw, hfits, hsend, hrcv, hlenE⟩ :=
    echo_finish_b MI self Q Q.opt_present on query out asked q0 responder.write.FORMERR hlaw st0 hst0 hstl
      hmax0 hrows1 hsec hmax hat hle hv hstart hkind.symm hclass.symm
      (Or.inl (by simp [responder.write.FORMERR, Dns.Rcode.yxDomain])) hout hout'
  have hmal := malformed_echo MI self Q query on out (by rw [hopv]; exact hop) hqd1 hqs1 asked hfirst
    s back hm len1 s1 hexp
  refine ⟨.Reply len, self', out', by rw [route, hmal]; exact hfin, hfr, hol, fun p t hopq hsup => ?_⟩
  have formErrVal : responder.write.FORMERR.val = Dns.Rcode.formErr := by
    unfold responder.write.FORMERR Dns.Rcode.formErr; rfl
  have hH : (echoMsgB self.config.udp_payload Q responder.write.FORMERR q0 Q.opt_present).header =
      Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagWord Q.flags.val responder.write.FORMERR.val)) := by
    simp [echoMsgB, hdrOf, DnsResponderTrunc.reply, flagsAT_ff]
  have hopt : (echoMsgB self.config.udp_payload Q responder.write.FORMERR q0 Q.opt_present).opt? =
      (if Q.opt_present then some (optOf self.config.udp_payload responder.write.FORMERR.val (doOf Q) false)
        else none) := by
    unfold echoMsgB; rw [DnsResponderTrunc.reply_opt]
  obtain ⟨eqr, eid, eop, erd, ead⟩ := header_octets query.val h12 Q.id.val Q.flags.val
    responder.write.FORMERR.val hid hfl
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
    (rules_no_records _ (by simp [echoMsgB, DnsResponderTrunc.reply])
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
    ∃ o self' out', responder.resolve.Server.answer MI self on query out ask = ok (o, self', out') ∧
      DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
      ∀ (p : Dns.Run.Responder) (t : Dns.Transport), p.opq = true →
        (∀ op : Fin 16, p.supportedOpcode op = (op.val == 0)) →
        AnswerServes p t (wireOf query.val) o out' := by
  obtain ⟨Q, evs, hread, hid, hfl, hqd, hopp, hW, hk, hqs, hrec⟩ := undecoded_reads query hmax h12 err hd
  have hstage : ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st ∧
      1 ≤ st.length ∧ st.length + 65600 ≤ Usize.max := ⟨st0, hst0, by omega, hmax0⟩
  have hsect : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows ∧
      1 ≤ rows.length := by
    obtain ⟨rows, h⟩ := hsec; exact ⟨rows, h, hrows1 rows h⟩
  cases hr : Dns.receivedQuestions (wireOf query.val) with
  | none =>
    rw [hr] at hqs
    refine formerr_plain MI self on query out ask hlaw hstage hsect (by omega) hout' h12 h128 err hd hop
      Q evs hread hid hfl hopp hW hk hrec ?_ (fun qs h => by rw [hr] at h; cases h)
    rintro ⟨h1, hq1⟩
    rw [hk.2.1] at hq1
    rw [hqd] at h1
    omega
  | some qs =>
    rw [hr] at hqs
    obtain ⟨h, evsQ, rest, hevs, hqm, hhead, hrest⟩ := hqs
    have hlq := received_length _ _ hr
    by_cases h1 : qs.length = 1
    · obtain ⟨q0, rfl⟩ : ∃ q0, qs = [q0] := by
        cases qs with
        | nil => simp at h1
        | cons q0 rest0 =>
          cases rest0 with
          | nil => exact ⟨q0, rfl⟩
          | cons _ _ => simp at h1
      exact formerr_echo MI self on query out ask hlaw st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax
        h12 h128 err hd hop Q evs hread hid hfl hqd hopp hW hk hrec q0 hr h evsQ rest hevs hqm hhead hrest
    · refine formerr_plain MI self on query out ask hlaw hstage hsect (by omega) hout' h12 h128 err hd hop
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
  obtain ⟨⟨st0, hst0, hstl, hmax0⟩, hsec, hrows1, -⟩ := hready config s hg
  have hmax : query.val.length + 65600 ≤ Usize.max := by simpa [Slice.length] using hq
  have hfr : ∀ s1, DnsResponderBare.Frame MI s s1 → Good config s1 := fun s1 h => hframe config s s1 hg h
  have hstage : ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      1 ≤ st.length ∧ st.length + 65600 ≤ Usize.max := ⟨st0, hst0, by omega, hmax0⟩
  have hsect : ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
      1 ≤ rows.length := by
    obtain ⟨rows, h⟩ := hsec; exact ⟨rows, h, hrows1 rows h⟩
  by_cases hop : Dns.octet (wireOf query.val) 2 / 8 % 16 = 0
  · exact DnsResponderAnswerAll.of_branch MI Good config s on query out ask o s' out' hfr hrun (by
      obtain ⟨o1, s1, out1, h1, hf, hl, hserve⟩ := answer_formerr_undecoded MI s on query out ask hlaw
        st0 hst0 hstl hmax0 hrows1 hsec hout hout' hmax h12 h128 err hd hop
      exact ⟨o1, s1, out1, h1, hf, hl, fun addresses conn =>
        hserve _ _ (DnsResponderAnswerAll.resp_facts config addresses _).1
          (resp_supported config addresses _)⟩)
  · exact DnsResponderAnswerAll.of_branch MI Good config s on query out ask o s' out' hfr hrun (by
      obtain ⟨o1, s1, out1, h1, hf, hl, hserve⟩ := answer_notimp_undecoded MI s on query out ask hlaw
        hstage hsect (by omega) hout' hmax h12 h128 err hd hop
      exact ⟨o1, s1, out1, h1, hf, hl, fun addresses conn =>
        hserve _ _ (DnsResponderAnswerAll.resp_facts config addresses _).1
          (resp_supported config addresses _)⟩)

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
  obtain ⟨rows, stage, readRows, readStage, enoughRows, _, stageSize, headroom⟩ :=
    good.sizes.arenas
  refine ⟨⟨stage, readStage, by omega, headroom⟩, ⟨rows, readRows⟩, ?_, ?_⟩
  · intro rs read
    rw [readRows, Result.ok.injEq] at read
    subst rs
    omega
  · intro zone member
    have rules := good.zones zone member
    refine ⟨rules.1, ?_⟩
    simp only [dataOf, List.mem_map] at member
    obtain ⟨⟨row, i⟩, present, rfl⟩ := member
    obtain ⟨bound, equal⟩ := List.mem_zipIdx' present
    have cls := (good.zoneRowsOk i bound).cls
    change 1 ≤ row.class.val ∧ row.class.val ≤ 253
    rw [equal]
    omega

/-- The responder call contracts from the store and answer proofs, once
the encoder converse and the ordinary lookup branch are available. -/
def contracts_of_lookup (MI : responder.Memory M Z R B O S X)
    (encodable : DnsResponderStore.EncodableSound MI)
    (lookup : DnsResponderAnswerAll.LookupServes MI (DnsResponderStore.StoreGood MI)) :
    AnswerContracts MI where
  Good := DnsResponderStore.StoreGood MI
  new := fun _ => DnsResponderStore.new_good MI
  store := DnsResponderStore.store_good encodable
  answer := answer_of_lookup MI _ (store_ready MI) (by
    intro config s s' good frame
    obtain ⟨stage, sections, scratch, rfl, stageLength, sectionsLength⟩ := frame
    exact good.frame MI stage sections scratch stageLength sectionsLength) lookup

#print axioms DnsResponderUndecoded.answer_notimp_undecoded
#print axioms DnsResponderUndecoded.answer_formerr_undecoded
#print axioms DnsResponderUndecoded.undecoded_serves
#print axioms DnsResponderUndecoded.answer_of_lookup
#print axioms DnsResponderUndecoded.store_ready
#print axioms DnsResponderUndecoded.contracts_of_lookup

end DnsResponderUndecoded
