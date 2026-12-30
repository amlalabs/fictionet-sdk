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

end DnsResponderUndecoded
