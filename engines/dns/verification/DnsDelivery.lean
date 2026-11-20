import DnsSatisfiable
import DnsOptPacket

namespace DnsEngine.Interface

set_option maxRecDepth 4096

/-- Every reader result for a transport-sized message supplies the
provenance required by input admission, including decoding failures. -/
theorem delivers_provenance {route : Route} {b : Dns.Bytes} {i : Input}
    (hb : b.length ≤ 65535) (h : Delivers route b i) :
    match i with
    | .message _ m size => MessageBelow m size
    | .malformed _ f => MalformedBelow f
    | _ => False := by
  cases i with
  | message r m size =>
    exact ⟨b, h.2.2.symm, by rw [h.2.2]; exact hb, h.2.1⟩
  | malformed r f => exact ⟨b, hb, h.2.1, h.2.2⟩
  | _ => exact h.elim

theorem decodeName_wireLength {b : Dns.Bytes} {tbl tbl' : Dns.Table}
    {limit pos endPos : Nat} {n : Dns.Name}
    (h : Dns.decodeName b tbl limit pos = .ok (n, endPos, tbl')) :
    n.wireLength ≤ 255 := by
  simp only [Dns.decodeName, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      omega

theorem decodeQuestions_wireLength {b : Dns.Bytes} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos endPos : Nat} {qs : List Dns.Question},
    Dns.decodeQuestions b count tbl pos = .ok (qs, endPos, tbl') →
    ∀ q ∈ qs, q.qname.wireLength ≤ 255
  | 0, _, _, _, _, _, h => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    simp
  | count + 1, tbl, tbl', pos, endPos, qs, h => by
    simp only [Dns.decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first hfirst
      obtain ⟨q, p, entries⟩ := first
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [Dns.decodeQuestion, bind, Except.bind] at hfirst
          split at hfirst
          · cases hfirst
          · rename_i name hname
            obtain ⟨n, _, _⟩ := name
            split at hfirst
            · cases hfirst
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfirst
              obtain ⟨rfl, _, _⟩ := hfirst
              exact decodeName_wireLength hname
        · exact decodeQuestions_wireLength count hrest x hx

/-- A reader cannot fabricate a semantic name that the DNS wire format
cannot carry (RFC 1035 sections 2.3.4 and 3.1). -/
theorem messageBelow_wireLength {m : Dns.Message} {size : Nat}
    (h : MessageBelow m size) : ∀ q ∈ m.question, q.qname.wireLength ≤ 255 := by
  obtain ⟨b, _, _, hd⟩ := h
  obtain ⟨_, _, _, hq⟩ := decodeWith_questions hd
  exact decodeQuestions_wireLength _ hq

theorem encodes_questions_wireLength {m : Dns.Message} {b : Dns.Bytes}
    (h : Dns.Encodes m b) : ∀ q ∈ m.question, q.qname.wireLength ≤ 255 := by
  obtain ⟨⟨actual, hd, hc⟩, _, _⟩ := h
  obtain ⟨_, _, _, hqs⟩ := decodeWith_questions hd
  have hw := decodeQuestions_wireLength _ hqs
  have lengths : actual.question.map (fun q => q.qname.wireLength) =
      m.question.map (fun q => q.qname.wireLength) := by
    have heq := congrArg (fun x : Dns.Message =>
      x.question.map (fun q => q.qname.wireLength)) hc
    simpa [Dns.Message.canon, List.map_map, Function.comp_def, wireLength_canon] using heq
  intro q hq
  have hmem : q.qname.wireLength ∈ actual.question.map (fun x => x.qname.wireLength) := by
    rw [lengths]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
  rw [← heq]
  exact hw x hx

def oversizedLabelMessage : Dns.Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩,
    [⟨[List.replicate 600 97], 1, 1⟩], [], [], []⟩

/-- The former unrestricted semantic-message boundary admitted this input.
The reader boundary rejects it, independently of the engine and host. -/
theorem fabricated_message_rejected (cfg : Config) (s : State) (route : Route) (size : Nat) :
    ¬ InputBelow cfg s (.message route oversizedLabelMessage size) := by
  intro h
  have hm : MessageBelow oversizedLabelMessage size := by
    cases route with
    | udp => exact h.2.2
    | tcp => exact h.2
  have hw := messageBelow_wireLength hm _ (List.mem_singleton.mpr rfl)
  exact absurd hw (by decide +kernel)

theorem fabricated_encoding_impossible (b : Dns.Bytes) :
    ¬ Dns.Encodes oversizedLabelMessage b := by
  intro h
  have hw := encodes_questions_wireLength h _ (List.mem_singleton.mpr rfl)
  exact absurd hw (by decide +kernel)

theorem be16_le (b : Dns.Bytes) (pos : Nat) : Dns.be16 b pos ≤ 65535 := by
  unfold Dns.be16 Dns.slice
  cases hd : b.drop pos with
  | nil => simp [Dns.beNat]
  | cons a rest =>
    cases rest with
    | nil =>
      have ha := UInt8.toNat_lt a
      simp only [List.take_succ_cons, List.take_nil, Dns.beNat, List.foldl_cons,
        List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      omega
    | cons c rest =>
      have ha := UInt8.toNat_lt a
      have hc := UInt8.toNat_lt c
      simp only [List.take_succ_cons, List.take_zero, Dns.beNat, List.foldl_cons,
        List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      omega

theorem decodeRecords_length {b : Dns.Bytes} {opq : Bool} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos endPos : Nat} {rs : List Dns.AdditionalRecord},
    Dns.decodeRecords b opq count tbl pos = .ok (rs, endPos, tbl') → rs.length = count
  | 0, _, _, _, _, _, h => by
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    rfl
  | count + 1, tbl, tbl', pos, endPos, rs, h => by
    simp only [Dns.decodeRecords, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first _
      obtain ⟨r, p, entries⟩ := first
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h
        simpa using congrArg Nat.succ (decodeRecords_length count hrest)

theorem plainRRs_length : ∀ (rs : List Dns.AdditionalRecord) {plain : List Dns.RR},
    Dns.plainRRs rs = .ok plain → plain.length = rs.length
  | [], _, h => by
    simp only [Dns.plainRRs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | .opt _ :: _, _, h => by cases h
  | .rr r :: rs, plain, h => by
    simp only [Dns.plainRRs, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i result hr
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simpa using congrArg Nat.succ (plainRRs_length rs hr)

theorem decodeWith_record_lengths {b : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq b = .ok m) :
    m.answer.length ≤ 65535 ∧ m.authority.length ≤ 65535 ∧ m.additional.length ≤ 65535 := by
  simp only [Dns.decodeWith, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i questions _
      obtain ⟨_, p, entries⟩ := questions
      simp only at h
      split at h
      · cases h
      · rename_i records hrecords
        obtain ⟨rs, p', entries'⟩ := records
        simp only at h
        split at h
        · cases h
        · rename_i plain hplain
          have hlen : plain.length ≤ 65535 := by
            rw [plainRRs_length rs hplain, decodeRecords_length _ hrecords]
            exact be16_le b 6
          split at h
          · cases h
          · rename_i authority hauthority
            obtain ⟨ns, pns, tns⟩ := authority
            simp only at h
            split at h
            · cases h
            · rename_i plainNs hplainNs
              have hns : plainNs.length ≤ 65535 := by
                rw [plainRRs_length ns hplainNs, decodeRecords_length _ hauthority]
                exact be16_le b 8
              split at h
              · cases h
              · rename_i additional hadd
                obtain ⟨ar, par, tar⟩ := additional
                have har : ar.length ≤ 65535 := by
                  rw [decodeRecords_length _ hadd]
                  exact be16_le b 10
                simp only [pure, Except.pure] at h
                repeat' split at h
                all_goals first
                  | (cases h; done)
                  | (cases h; exact ⟨hlen, hns, har⟩)

/-- ANCOUNT is a sixteen-bit field in the DNS wire header
(RFC 1035 section 4.1.1). -/
theorem decodeWith_answer_length {b : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq b = .ok m) : m.answer.length ≤ 65535 :=
  (decodeWith_record_lengths h).1

theorem messageBelow_records_length {m : Dns.Message} {size : Nat} (h : MessageBelow m size) :
    m.records.length ≤ 3 * 65535 := by
  obtain ⟨b, _, _, hd⟩ := h
  obtain ⟨ha, hn, hr⟩ := decodeWith_record_lengths hd
  have har : m.additionalRRs.length ≤ m.additional.length := List.length_filterMap_le _ _
  simp only [Dns.Message.records, List.length_append]
  omega

theorem encodes_answer_length {b : Dns.Bytes} {m : Dns.Message}
    (h : Dns.Encodes m b) : m.answer.length ≤ 65535 := by
  obtain ⟨⟨actual, hd, hc⟩, _, _⟩ := h
  have heq := congrArg (fun x : Dns.Message => x.answer.length) hc
  simp only [Dns.Message.canon, List.length_map] at heq
  rw [← heq]
  exact decodeWith_answer_length hd

def overfullRecord (i : Nat) : Dns.RR :=
  ⟨[[97]], 1, 1, 60, .a ⟨i % 2^32, Nat.mod_lt _ (by decide)⟩⟩

def overfullRRSet : List Dns.RR := (List.range 65536).map overfullRecord

def overfullAnswer : Dns.Message :=
  ⟨⟨42, true, 0, true, false, false, false, 0, 0⟩,
    [⟨[[97]], 1, 1⟩], overfullRRSet, [], []⟩

/-- The former full-encoding prerequisite cannot hold for this logical
RRSet, independently of channel capacity or the chosen transmitted subset. -/
theorem overfull_answer_no_full_encoding (fullBytes : Dns.Bytes) :
    ¬ Dns.Encodes overfullAnswer fullBytes := by
  intro h
  have bound := encodes_answer_length h
  simp [overfullAnswer, overfullRRSet] at bound

theorem overfull_answer_not_countsFit : ¬ Dns.CountsFit overfullAnswer := by
  intro h
  have hc := h.2.1
  simp [overfullAnswer, overfullRRSet] at hc

theorem overfull_records : overfullAnswer.records = overfullRRSet := by
  simp [overfullAnswer, Dns.Message.records, Dns.Message.additionalRRs]

theorem overfull_record_mem {r : Dns.RR} (h : r ∈ overfullAnswer.records) :
    ∃ i, i < 65536 ∧ r = overfullRecord i := by
  rw [overfull_records] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem overfull_sender : Dns.SenderRules overfullAnswer := by
  refine ⟨(show (0 : Nat) < 4 by decide), Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := overfull_record_mem hr
    change (60 : Nat) < 2^31
    decide
  · intro r hr
    obtain ⟨i, _, rfl⟩ := overfull_record_mem hr
    change Dns.RRType.isQueryOnly 1 = false
    decide
  · intro r hr
    obtain ⟨i, _, rfl⟩ := overfull_record_mem hr
    change (1 : Nat) = 33 → _
    intro h
    cases h
  · simp [overfullAnswer]
  · intro r hr
    have hr' : r ∈ overfullRRSet := by
      simpa only [overfullAnswer, List.append_nil] using hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr'
    change (1 : Nat) ≠ Dns.RRClass.any
    decide
  · simp [overfullAnswer, Dns.Message.opt?]
  · intro pre x post h _
    have he : pre ++ x :: post = [] := h.symm
    have hempty := (List.append_eq_nil_iff.mp he).2
    cases hempty

/-- An IN/A record's four RDATA octets load (RFC 1035 section 3.4.1). -/
theorem aRecord_onload (name : Dns.Name) (ttl : Fin (2 ^ 32)) (addr : Fin (2 ^ 32)) :
    RDataOnLoad ⟨name, 1, 1, ttl, .a addr⟩ := by
  have h := decodeRData_a_flat addr [] [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at h
  have hf : Dns.rdataFormat ((1 : Fin (2 ^ 16)).val) ((1 : Fin (2 ^ 16)).val) = .a := by decide
  unfold RDataOnLoad
  refine ⟨by simp [flatRData, beBytes_length], ?_⟩
  simp only [hf, h]

/-- Every record of the overfull answer is individually provisionable
(`Dns.RR.WireValid`): only the count of the whole RRSet overflows. -/
theorem overfull_records_wireValid : ∀ r ∈ overfullAnswer.records, r.WireValid := by
  intro r hr
  obtain ⟨i, _, he⟩ := overfull_record_mem hr
  subst he
  have hname : Dns.Name.Valid [[97]] := by decide
  have hopt : (1 : Nat) ≠ Dns.RRType.opt := by decide
  exact sender_record_wireValid overfull_sender hr ⟨hname, aRecord_onload _ _ _, hopt⟩

theorem overfull_rrset_rules : Dns.ResponseRRSetRules overfullAnswer := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    obtain ⟨i, _, rfl⟩ := overfull_record_mem ha
    obtain ⟨j, _, rfl⟩ := overfull_record_mem hb
    rfl
  · rw [overfull_records]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hsame
    have hi' : i < 65536 := by simpa [overfullRRSet] using hi
    have hj' : j < 65536 := by simpa [overfullRRSet] using hj
    have hi32 : i < 2^32 := by omega
    have hj32 : j < 2^32 := by omega
    have heq := congrArg (fun d : Dns.RData => match d with | .a addr => addr.val | _ => 0)
      hsame.2
    simp only [overfullRRSet, List.getElem_map, List.getElem_range,
      overfullRecord, Dns.RData.canon, Nat.mod_eq_of_lt hi32, Nat.mod_eq_of_lt hj32] at heq
    omega
  all_goals simp [overfullAnswer, Dns.Message.additionalRRs]

def overfullQuery : Dns.Message :=
  { overfullAnswer with header := { overfullAnswer.header with qr := false, aa := false }
                        answer := [] }

def overfullSent : Dns.Message :=
  { overfullAnswer with header := { overfullAnswer.header with tc := true }
                        answer := [] }

def overfullSentBytes : Dns.Bytes :=
  [0, 42, 134, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 0, 0, 1, 0, 1]

theorem overfull_response : Dns.ResponseTo overfullQuery overfullAnswer := by
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, ?_, ?_, overfull_rrset_rules, overfull_sender⟩
  · intro _; rfl
  · intro o ho; cases ho

theorem overfull_sent_sender : Dns.SenderRules overfullSent := by
  simp [Dns.SenderRules, overfullSent, overfullAnswer, Dns.Message.records,
    Dns.Message.additionalRRs, Dns.Message.opt?, Dns.Message.rcode]

theorem overfull_sent_response : Dns.ResponseTo overfullQuery overfullSent := by
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, ?_, ?_, ?_, overfull_sent_sender⟩
  · intro _; rfl
  · intro o ho; cases ho
  · simp [Dns.ResponseRRSetRules, overfullSent, overfullAnswer, Dns.Message.records,
      Dns.Message.additionalRRs]

theorem overfull_sent_encodes : Dns.Encodes overfullSent overfullSentBytes := by
  refine ⟨⟨overfullSent, ?_, rfl⟩, ?_, overfull_sent_sender⟩
  · have h : (match Dns.decode overfullSentBytes with
        | .ok actual => decide (actual = overfullSent)
        | .error _ => false) = true := by decide +kernel
    split at h
    · rename_i actual hd
      rw [hd, of_decide_eq_true h]
    · cases h
  · decide +kernel

/-- The complete logical RRSet has no ANCOUNT encoding. The fixed rule
nevertheless sends a real nineteen-octet response with TC set, omitting
the required RRSet as a whole (RFC 2181 sections 5.1 and 9). -/
theorem overfull_answer_truncated :
    Dns.Truncation 512 overfullQuery overfullAnswer none overfullSent overfullSentBytes := by
  refine ⟨overfull_response, rfl,
    ⟨overfull_answer_not_countsFit, overfull_records_wireValid, ?_⟩,
    overfull_sent_response, overfull_sent_encodes, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [overfullAnswer, List.mem_singleton] at hq
    subst hq
    decide
  · intro b hb
    cases hb
  · intro _
    apply Or.inl
    have heq : Dns.RequiredPart overfullQuery overfullAnswer = overfullAnswer := by
      simp [Dns.RequiredPart, overfullAnswer]
    rw [heq]
    exact overfull_answer_not_countsFit
  · exact ⟨rfl, List.Sublist.refl _, List.nil_sublist _, List.Sublist.refl _,
      List.Sublist.refl _⟩
  · constructor
    · intro _
      refine ⟨overfullRecord 0, ?_, Or.inl ?_, ?_⟩
      · rw [overfull_records]
        exact List.mem_map.mpr ⟨0, by simp, rfl⟩
      · dsimp only [overfullAnswer]
        exact List.mem_map.mpr ⟨0, by simp, rfl⟩
      · simp [overfullSent, overfullAnswer, Dns.Message.records, Dns.Message.additionalRRs]
    · intro _; rfl
  · intro r _ _
    apply Or.inl
    simp [overfullSent, overfullAnswer, Dns.Message.records, Dns.Message.additionalRRs]

def versionedMultiQuery : Dns.Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩,
    [⟨[[97]], 1, 1⟩, ⟨[[98]], 1, 1⟩], [], [],
    [.opt ⟨512, 0, 1, false, 0, []⟩]⟩

def versionedMultiBytes : Dns.Bytes :=
  [0, 42, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1,
   1, 97, 0, 0, 1, 0, 1, 1, 98, 0, 0, 1, 0, 1,
   0, 0, 41, 2, 0, 0, 1, 0, 0, 0, 0]

theorem versioned_multi_receivable : MessageBelow versionedMultiQuery 37 := by
  refine ⟨versionedMultiBytes, by decide, by decide, ?_⟩
  have h : (match Dns.decodeWith receiverProfile versionedMultiBytes with
      | .ok actual => decide (actual = versionedMultiQuery)
      | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i actual hd
    rw [hd, of_decide_eq_true h]
  · cases h

theorem standard_question_error_precedes_version {q : Dns.Message}
    (h : Dns.StandardQuestionOverflow q) : immediateError q = some Dns.Rcode.formErr := by
  simp only [immediateError]
  split
  · rfl
  · simp [h.1, h.2, Dns.Rcode.formErr]

theorem formerr_response_code (cfg : Config) (q : Dns.Message) :
    (responseMessage cfg q ⟨false, 1, [], []⟩).rcode = Dns.Rcode.formErr := by
  cases hopt : q.opt? <;> unfold responseMessage responseOpt <;> rw [hopt] <;>
    simp [Dns.Message.rcode, Dns.Message.opt?, Dns.Rcode.formErr]

theorem standard_question_response_error (cfg : Config) (q : Dns.Message) :
    Dns.StandardQuestionError q (responseMessage cfg q ⟨false, 1, [], []⟩) := by
  intro _
  exact formerr_response_code cfg q

/-- The received query really carries EDNS version one and two standard
questions. The format error required by RFC 9619 section 4 takes
precedence; it cannot be answered with the former BADVERS response. -/
theorem versioned_multi_formerr (cfg : Config) :
    immediateError versionedMultiQuery = some Dns.Rcode.formErr ∧
    ¬ Dns.ResponseTo versionedMultiQuery
      (responseMessage cfg versionedMultiQuery ⟨false, 16, [], []⟩) := by
  refine ⟨standard_question_error_precedes_version (by decide), ?_⟩
  intro h
  have version := (h.2.2.2.2.2.2.1 ⟨512, 0, 1, false, 0, []⟩ rfl).2
  simp [Dns.StandardQuestionOverflow, versionedMultiQuery, responseMessage, responseOpt,
    Dns.Message.rcode, Dns.Message.opt?, Dns.Rcode.formErr] at version

def unsupportedOversizedQuestions : List Dns.Question :=
  [120, 121, 122].map fun last =>
    ⟨[List.replicate 61 97, List.replicate 61 97,
       List.replicate 61 97, List.replicate 61 last], 1, 1⟩

def unsupportedOversizedQuery : Dns.Message :=
  ⟨⟨42, false, 2, false, false, false, false, 0, 0⟩,
    unsupportedOversizedQuestions, [], [], [.opt ⟨512, 0, 0, false, 0, []⟩]⟩

def unsupportedOversizedBytes : Dns.Bytes :=
  [0, 42, 16, 0, 0, 3, 0, 0, 0, 0, 0, 1] ++
    (unsupportedOversizedQuestions.map fun q => q.qname.flat ++ [0, 1, 0, 1]).flatten ++
    [0, 0, 41, 2, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 4096 in
theorem unsupported_oversized_receivable : MessageBelow unsupportedOversizedQuery 782 := by
  refine ⟨unsupportedOversizedBytes, by decide +kernel, by decide, ?_⟩
  have h : (match Dns.decodeWith receiverProfile unsupportedOversizedBytes with
      | .ok actual => decide (actual = unsupportedOversizedQuery)
      | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i actual hd
    rw [hd, of_decide_eq_true h]
  · cases h

theorem unsupported_oversized_notimp :
    immediateError unsupportedOversizedQuery = some Dns.Rcode.notImp := by decide +kernel

/-- All three errors of an unimplemented operation may omit its unfamiliar
question body; the established singleton echo remains the engine's choice. -/
theorem unsupported_error_questions_empty (cfg : Config) (q : Dns.Message) (code : Nat)
    (herr : Dns.UnsupportedQuestionError q.header.opcode code)
    (hcount : q.question.length ≠ 1) :
    (responseMessage cfg q ⟨false, code, [], []⟩).question = [] := by
  simp [responseMessage, hcount, herr]

def unsupportedReply : Dns.Message :=
  responseMessage DnsEngine.Satisfiable.modelConfig unsupportedOversizedQuery ⟨false, 4, [], []⟩

def unsupportedReplyBytes : Dns.Bytes :=
  [0, 42, 144, 4, 0, 0, 0, 0, 0, 0, 0, 1,
   0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0]

def unsupportedCopiedBytes : Dns.Bytes :=
  [0, 42, 144, 4, 0, 3, 0, 0, 0, 0, 0, 1] ++
    (unsupportedOversizedQuestions.map fun q => q.qname.flat ++ [0, 1, 0, 1]).flatten ++
    [0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0]

theorem unsupported_reply_eq : unsupportedReply =
    ⟨⟨42, true, 2, false, false, false, false, 0, 4⟩, [], [], [],
      [.opt ⟨4096, 0, 0, false, 0, []⟩]⟩ := by decide +kernel

theorem unsupported_reply_sender : Dns.SenderRules unsupportedReply := by
  rw [unsupported_reply_eq]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;>
    simp [Dns.Message.records, Dns.Message.additionalRRs, Dns.Message.opt?]
  intro pre x post h _
  rcases pre with _ | ⟨p, pre⟩ <;> simp_all

theorem unsupported_reply_response : Dns.ResponseTo unsupportedOversizedQuery unsupportedReply := by
  refine ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨⟨by decide, Or.inr (Or.inl rfl)⟩, rfl⟩),
    (fun h => absurd h (by decide)), ?_, ?_, unsupported_reply_sender⟩
  · intro o ho
    have he : o = ⟨512, 0, 0, false, 0, []⟩ := by
      simpa [unsupportedOversizedQuery, Dns.Message.opt?] using ho.symm
    subst he
    exact ⟨⟨_, rfl, rfl, rfl⟩, by decide +kernel⟩
  · rw [unsupported_reply_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Dns.Message.records, Dns.Message.additionalRRs]

def unsupportedOut : Output :=
  serverOutput DnsEngine.Satisfiable.modelConfig DnsEngine.Satisfiable.serverRoute
    unsupportedOversizedQuery ⟨false, 4, [], []⟩ []

theorem unsupported_reply_writes : Writes unsupportedOut unsupportedReplyBytes := by
  have he : Dns.Encodes unsupportedReply unsupportedReplyBytes := by
    refine ⟨⟨unsupportedReply, DnsEngine.Satisfiable.sender_decodes_to ?_, rfl⟩,
      ?_, unsupported_reply_sender⟩
    · rw [unsupported_reply_eq]; decide +kernel
    · rw [unsupported_reply_eq]; decide +kernel
  have hp : Packetized [] unsupportedReply unsupportedReply := by
    rw [unsupported_reply_eq]
    simp [Packetized, Dns.Message.additionalRRs, Dns.AdditionalAddresses]
  exact ⟨unsupportedReply, unsupportedReplyBytes, unsupportedReply, hp,
    DnsEngine.Satisfiable.truncation_whole unsupported_reply_response rfl he (by decide)⟩

/-- The old copied response consumes 782 octets. The fixed budget rejects
that transmitted behavior, while permitting the shorter operation error. -/
theorem unsupported_copied_bytes_rejected : ¬ Writes unsupportedOut unsupportedCopiedBytes := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, hlen, _⟩ := h
  have : unsupportedCopiedBytes.length = 782 := by decide +kernel
  have : responseBudget DnsEngine.Satisfiable.modelConfig DnsEngine.Satisfiable.serverRoute
      unsupportedOversizedQuery = 512 := by decide
  omega

/-- A real oversized unknown-operation query is delivered, answered and
written by every obligated engine and host, rather than silently lost. -/
theorem unsupported_oversized_run {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) :
    (impl.run (impl.start DnsEngine.Satisfiable.modelConfig)
      [host.deliver DnsEngine.Satisfiable.serverRoute unsupportedOversizedBytes, .drain]).1 =
      [none, some unsupportedOut] ∧ (host.write unsupportedOut).isSome := by
  have hc := DnsEngine.Satisfiable.modelConfig_admitted
  have hd : host.deliver DnsEngine.Satisfiable.serverRoute unsupportedOversizedBytes =
      .message DnsEngine.Satisfiable.serverRoute unsupportedOversizedQuery 782 :=
    DnsEngine.Satisfiable.delivers_decoded (DnsEngine.Satisfiable.decodes_to (by decide +kernel))
      (h.deliver _ _)
  rw [hd]
  have hl : DnsEngine.Satisfiable.listener.addr ∈
      DnsEngine.Satisfiable.modelConfig.unicastAddresses := by decide
  obtain ⟨o1, T1, hT1, a1⟩ := (DnsEngine.Satisfiable.At.start h hc).next h hc
    (i := .message DnsEngine.Satisfiable.serverRoute unsupportedOversizedQuery 782)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      unsupported_oversized_receivable⟩
    (fun _ _ ht => DnsEngine.Satisfiable.error_inv (code := 4) rfl (by decide)
      unsupported_oversized_notimp (by decide) rfl
      (fun x hx => DnsEngine.Satisfiable.serverRoute_udp hl hx) ht)
  subst hT1
  obtain ⟨o2, _, _, _⟩ := a1.next h hc (i := .drain) trivial
    (fun _ _ ht => DnsEngine.Satisfiable.drain_inv rfl ht)
  refine ⟨?_, h.writeComplete _ ⟨_, unsupported_reply_writes⟩⟩
  simp only [DnsEngine.Satisfiable.run_cons, DnsEngine.Satisfiable.run_nil, o1, o2]
  rfl

#print axioms delivers_provenance
#print axioms decodeName_wireLength
#print axioms decodeQuestions_wireLength
#print axioms messageBelow_wireLength
#print axioms encodes_questions_wireLength
#print axioms fabricated_message_rejected
#print axioms fabricated_encoding_impossible
#print axioms be16_le
#print axioms decodeRecords_length
#print axioms plainRRs_length
#print axioms decodeWith_record_lengths
#print axioms decodeWith_answer_length
#print axioms messageBelow_records_length
#print axioms encodes_answer_length
#print axioms overfull_answer_no_full_encoding
#print axioms overfull_answer_not_countsFit
#print axioms aRecord_onload
#print axioms overfull_records_wireValid
#print axioms overfull_records
#print axioms overfull_record_mem
#print axioms overfull_sender
#print axioms overfull_rrset_rules
#print axioms overfull_response
#print axioms overfull_sent_sender
#print axioms overfull_sent_response
#print axioms overfull_sent_encodes
#print axioms overfull_answer_truncated
#print axioms versioned_multi_receivable
#print axioms standard_question_error_precedes_version
#print axioms formerr_response_code
#print axioms standard_question_response_error
#print axioms versioned_multi_formerr
#print axioms unsupported_oversized_receivable
#print axioms unsupported_oversized_notimp
#print axioms unsupported_error_questions_empty
#print axioms unsupported_reply_eq
#print axioms unsupported_reply_sender
#print axioms unsupported_reply_response
#print axioms unsupported_reply_writes
#print axioms unsupported_copied_bytes_rejected
#print axioms unsupported_oversized_run

end DnsEngine.Interface
