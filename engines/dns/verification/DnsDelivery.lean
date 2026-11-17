import DnsEngineSpec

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

/-- ANCOUNT is a sixteen-bit field in the DNS wire header
(RFC 1035 section 4.1.1). -/
theorem decodeWith_answer_length {b : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq b = .ok m) : m.answer.length ≤ 65535 := by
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
          simp only [pure, Except.pure] at h
          repeat' split at h
          all_goals first
            | (cases h; done)
            | (cases h; exact hlen)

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

theorem overfull_answer_count_unencodable : Dns.CountUnencodable overfullAnswer := by
  refine ⟨Or.inr (Or.inl ?_), ?_⟩
  · simp [overfullAnswer, overfullRRSet]
  · rintro ⟨b, hb⟩
    exact overfull_answer_no_full_encoding b hb

theorem overfull_records : overfullAnswer.records = overfullRRSet := by
  simp [overfullAnswer, Dns.Message.records, Dns.Message.additionalRRs]

theorem overfull_record_mem {r : Dns.RR} (h : r ∈ overfullAnswer.records) :
    ∃ i, i < 65536 ∧ r = overfullRecord i := by
  rw [overfull_records] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem overfull_sender : Dns.SenderRules overfullAnswer := by
  refine ⟨rfl, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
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
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, overfull_rrset_rules, overfull_sender⟩
  · intro _; rfl
  · intro o ho; cases ho

theorem overfull_sent_sender : Dns.SenderRules overfullSent := by
  simp [Dns.SenderRules, overfullSent, overfullAnswer, Dns.Message.records,
    Dns.Message.additionalRRs, Dns.Message.opt?, Dns.Message.rcode]

theorem overfull_sent_response : Dns.ResponseTo overfullQuery overfullSent := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, overfull_sent_sender⟩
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
    Dns.Truncation 512 overfullQuery overfullAnswer [] overfullSent overfullSentBytes := by
  refine ⟨overfull_response, rfl, Or.inr ⟨overfull_answer_count_unencodable, rfl⟩,
    overfull_sent_response, overfull_sent_encodes, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro he _
    exact (overfull_answer_no_full_encoding _ he).elim
  · intro _
    apply Or.inr
    have heq : Dns.RequiredPart overfullQuery overfullAnswer = overfullAnswer := by
      simp [Dns.RequiredPart, overfullAnswer]
    rw [heq]
    exact overfull_answer_count_unencodable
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
#print axioms decodeWith_answer_length
#print axioms encodes_answer_length
#print axioms overfull_answer_no_full_encoding
#print axioms overfull_answer_count_unencodable
#print axioms overfull_records
#print axioms overfull_record_mem
#print axioms overfull_sender
#print axioms overfull_rrset_rules
#print axioms overfull_response
#print axioms overfull_sent_sender
#print axioms overfull_sent_response
#print axioms overfull_sent_encodes
#print axioms overfull_answer_truncated

end DnsEngine.Interface
