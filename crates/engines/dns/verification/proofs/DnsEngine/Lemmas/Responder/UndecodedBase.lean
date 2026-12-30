import DnsEngine.Lemmas.Responder.AnswerAll
import DnsEngine.Lemmas.Responder.Store.Good
import DnsEngine.Lemmas.Responder.Error.Flags
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit
import DnsEngine.Lemmas.Responder.Read.Events
import DnsEngine.Lemmas.Responder.Read.Kept
import DnsEngine.Lemmas.Responder.Read.Recovered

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
    Dns.Run.ServedOk p {
      on := on,
      src := src,
      dst := dst,
      query := b,
      reply := some (rs, rd, rb),
      sessionUnavailable := false } := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs' rd' rb' hr
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  refine ⟨⟨rfl, fun _ _ => rfl⟩, haddr, htcp, ⟨?_, ?_⟩⟩
  · intro err' _
    refine ⟨r, henc, hund, ⟨hrules, (fun _ h => by rw [had] at h; cases h), ?_, ?_⟩⟩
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
structure HeaderOctets (x : List U8) (id flags rc : Nat) : Prop where
  qr : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).qr = true
  id_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).id.val =
    Dns.be16 (wireOf x) 0
  opcode_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).opcode.val =
    Dns.octet (wireOf x) 2 / 8 % 16
  rd : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).rd =
    (Dns.octet (wireOf x) 2 % 2 == 1)
  ad : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagWord flags rc))).ad = false

theorem header_octets (x : List U8) (h12 : 12 ≤ x.length) (id flags rc : Nat)
    (hid : id = Dns.be16 (wireOf x) 0) (hfl : flags = Dns.be16 (wireOf x) 2) :
    HeaderOctets x id flags rc := by
  have _hbh := DnsResponderBare.bare_header x h12 id flags rc hid hfl
  have eqr := _hbh.qr; have eid := _hbh.id_eq; have eop := _hbh.opcode_eq; have erd := _hbh.rd_eq; have ead := _hbh.ad
  refine {
    qr := eqr, id_val := ?_, opcode_val := ?_, rd := ?_, ad := ead }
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
    obtain ⟨op, hQo, _, _hr30⟩ := DnsResponderRead.kept_recovered query Q evs qo hk (hrec qo hqo)
    obtain ⟨-, hdo⟩ := _hr30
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
structure UndecodedReadsAt (query : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) : Prop where
  ok_eq : responder.read.read query = ok Q
  id_val : Q.id.val = Dns.be16 (wireOf query.val) 0
  flags_val : Q.flags.val = Dns.be16 (wireOf query.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 (wireOf query.val) 4
  opt_present : Q.opt_present = decide ((Dns.optScan true (wireOf query.val)).count > 0)
  whole_false : Q.whole = false
  kept : DnsResponderRead.Kept Q evs
  received_questions : match Dns.receivedQuestions (wireOf query.val) with
    | some qs =>
      ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧
        DnsMessage.QuestionsMatch query evsQ qs ∧
        (∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12) ∧
        (∀ e ∈ rest, match e with | .Record _ _ => True | _ => False)
    | none => evs.countP DnsResponderRead.isQuestionEvent < Dns.be16 (wireOf query.val) 4
  recovered_opt : ∀ o, Dns.recoveredOpt true (wireOf query.val) = some o → DnsMessage.FirstOptRec query evs o

theorem undecoded_reads (query : Slice U8) (hmax : query.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ query.val.length) (err : Dns.DecodeError)
    (hd : Dns.decodeLenient (wireOf query.val) = .error err) :
    ∃ Q evs, UndecodedReadsAt query Q evs := by
  obtain ⟨Q, evs, _hre⟩ := DnsResponderRead.read_events query hmax h12
  have hread := _hre.ok_eq; have hid := _hre.id_val; have hfl := _hre.flags_val; have hqd := _hre.qdcount_val
  have hopp := _hre.opt_present; have hwhole := _hre.whole_iff; have hk := _hre.kept
  have hqs := _hre.received_questions; have hrec := _hre.recovered_opt
  refine ⟨Q, evs, {
    ok_eq := hread, id_val := hid, flags_val := hfl, qdcount_val := hqd,
    opt_present := hopp, whole_false := ?_, kept := hk, received_questions := ?_, recovered_opt := hrec }⟩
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
          · obtain ⟨-, -, -, hrest⟩ := hqm
            exact ih qs' hrest.2.2 e' hmem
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
    ∃ asked, DnsResponderEcho.FirstAskedAt query Q q0 asked := by
  rw [hq] at hqm
  cases evsQ with
  | nil => simp [DnsMessage.QuestionsMatch] at hqm
  | cons e rest0 =>
    cases e with
    | Header _ => simp [DnsMessage.QuestionsMatch] at hqm
    | Record _ _ => simp [DnsMessage.QuestionsMatch] at hqm
    | Question qev =>
      simp only [DnsMessage.QuestionsMatch] at hqm
      obtain ⟨hk1, hc1, _, _hr29⟩ := hqm; obtain ⟨-, -, -⟩ := _hr29
      have hs12 := hhead qev rest0 rfl
      have hfirst : DnsResponderRead.firstAsked evs = some (qev.name.wire, qev.kind, qev.class) := by
        rw [hevs]
        simp [DnsResponderRead.firstAsked]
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
      -- the question the query keeps
      have hQf : Q.first.map DnsResponderRead.askedFields = some (qev.name.wire, qev.kind, qev.class) := by
        rw [hk.1, hfirst]
      obtain ⟨asked, hQa, haf⟩ := Option.map_eq_some_iff.mp hQf
      simp only [DnsResponderRead.askedFields, Prod.mk.injEq] at haf
      obtain ⟨han, hak, hac⟩ := haf
      refine ⟨asked, {
        first_eq := hQa, start_12 := by rw [han]; exact hs12, kind_eq := by rw [hak]; exact hk1,
        class_eq := by rw [hac]; exact hc1, name_at := hat, name_fits := ?_, name_valid := hv }⟩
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
    (htr : self.truncate = .AsNeeded)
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
  have hls := hlaw.stage; have hlx := hlaw.sections
  obtain ⟨s, back, hLw6⟩ := hls self.arenas.stage; have hm := hLw6.as_mut; have hr := hLw6.as_ref; have hb := hLw6.write_back
  rw [hst0, ok.injEq] at hr
  subst hr
  refine ⟨st0, back, hm, ?_⟩
  have hfl : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hnl : q.qname.length < q.qname.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    clear hat hle hfl hv
    induction q.qname <;> simp_all; omega
  obtain ⟨r, cur', hwalk, _hr27⟩ := DnsResponderEcho.expand_flat query 0#usize (by omega) q.qname hv.1
    asked.name.start 0#usize 0#usize st0 (by rw [hstart]; exact hat) (by rw [hstart]; exact hle)
    (by simp; omega) (by simp only [Slice.length] at hstl ⊢; simp; omega) (by omega)
    (by simp; simp [Slice.length] at hle; omega)
  obtain ⟨hr, hcur⟩ := _hr27
  have hexp : responder.read.expand query asked.name.start st0 0#usize = ok (some r, cur') :=
    (DnsEffect.Responder.Read.expand_effect query asked.name.start st0 0#usize (some r, cur')).mpr
      ⟨by simp only [Slice.length] at *; omega, hwalk⟩
  refine ⟨r, cur', hexp, ?_⟩
  have hrv : r.val = q.qname.flat.length := by rw [hr]; simp
  have hcl : cur'.length = st0.length := by
    have := DnsEffect.Responder.Names.copied_length query.val st0.val asked.name.start.val
      ((0#usize : Std.Usize).val + (0#usize : Std.Usize).val) q.qname.flat.length
      (by rw [hstart]; simpa [Slice.length] using hle) (by simp [Slice.length] at hstl ⊢; omega)
    simp only [Slice.length]; rw [hcur, this]
  have hst' := hb cur' hcl
  obtain ⟨rows, hrows⟩ := hsec
  have h1 := hrows1 rows hrows
  -- the question staged in full at the front
  have htk : cur'.val.take r.val = (query.val.drop 12).take q.qname.flat.length := by
    rw [hcur, hrv, hstart]
    simp only [DnsEffect.Responder.Names.copied, show (0#usize : Std.Usize).val = 0 from rfl, Nat.add_zero,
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
    refine ⟨cur', rows, {
      stage_ref := hst', sections_ref := hrows, staged_room := ?_,
      stage_max := by rw [hcl]; exact hmax0, sections_pos := h1, answers_len := rfl, authorities_len := rfl,
      additional_len := by simp [echoReply, DnsBuild.reply], sections_fit := ?_, echo_true := ?_, echo_false := ?_,
      answers_flat := ?_, authorities_flat := ?_, additional_flat := ?_ }⟩
    · simp only [echoReply, DnsBuild.reply]; rw [hrv, hcl]; omega
    · simp only [echoReply, DnsBuild.reply]; simp only [Slice.length] at h1 ⊢
      cases b
      · simp
      · simp; omega
    · intro _
      exact ⟨q.qname, q.qtype, q.qclass, ⟨rfl, by simpa [echoReply, DnsBuild.reply] using hatq, by simp [echoReply, DnsBuild.reply, hrv], ⟨hv, by simp [echoReply, DnsBuild.reply, ht], by simp [echoReply, DnsBuild.reply, hc]⟩⟩⟩
    · intro h; simp [echoReply, DnsBuild.reply] at h
    · simp [echoReply, DnsBuild.reply, List.slice]
    · simp [echoReply, DnsBuild.reply, List.slice]
    · simp [echoReply, DnsBuild.reply, List.slice]
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have _hhdr := header_of Q.id.val (flagsAT Q.flags.val rcode.val false false)
    hid (flagsAT_lt _ _ _ _)
  have a1 := _hhdr.id_val; have a2 := _hhdr.qr; have a3 := _hhdr.opcode_val; have a4 := _hhdr.aa
  have a5 := _hhdr.tc; have a6 := _hhdr.rd; have a7 := _hhdr.ra; have a8 := _hhdr.z_val
  have a9 := _hhdr.rcode_val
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
      simp only [hdrOf]; rw [a9, fa_rcode]; rfl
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
  obtain ⟨hfits, hsend, hrules⟩ := echo_rules (hdrOf Q rcode) [q] (by simp) (by simpa using hv)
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
  obtain ⟨room, hroom, len, _hr25⟩ := DnsResponderFinish.finish_gen MI
    { self with arenas := { self.arenas with stage := back cur' } } Q (echoReply b rcode r asked)
    on [q] [] [] [] [] hlaw htr hpre rfl rfl (by simp [echoReply, DnsBuild.reply]; exact hrc16)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hfits)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hsend)
    (by rw [hoptfor]; simpa [echoReply, DnsBuild.reply, hdrOf] using hrules)
    out hout hout'
  obtain ⟨self'', out', hfin, _hr26⟩ := _hr25; obtain ⟨hfr, hol, hsent⟩ := _hr26
  obtain ⟨-, hroom512⟩ : ∃ l, 512 ≤ room.val := by
    obtain ⟨l, hl, hlv⟩ :=
      DnsResponderError.limit_ge on Q self.config.udp_payload self.config.udp_reply_bytes
    rw [hroom, ok.injEq] at hl; subst hl; exact ⟨room, hlv⟩
  refine ⟨len, self'', out', ⟨hfin, DnsResponderBare.Frame.trans ⟨back cur', self.arenas.sections, self.scratch, { eq := rfl, stage := fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨cur', hst', hcl⟩, sections := fun x hx => ⟨x, hx, rfl⟩ }⟩ hfr, hol, ?_⟩⟩
  have hlenE' := hlenE
  rw [hoptfor] at hsent
  have hE : DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val (echoReply b rcode r asked).rcode.val
        (echoReply b rcode r asked).aa false))) [q] [] []
      (if b then some (optOf self.config.udp_payload rcode.val (doOf Q) false) else none) ([] ++ []) =
      echoMsgB self.config.udp_payload Q rcode q b := by
    simp [echoMsgB, echoReply, DnsBuild.reply, hdrOf]
  rw [hE] at hsent
  rcases hsent with ⟨-, hw⟩ | ⟨hbig, -⟩ | ⟨hbig, -⟩
  · exact ⟨hw, by simpa [echoMsgB] using hfits, by simpa [echoMsgB] using hsend, ⟨hrcv, hlenE'⟩⟩
  · omega
  · omega

end DnsResponderUndecoded
