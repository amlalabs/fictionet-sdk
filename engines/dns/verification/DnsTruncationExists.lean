import DnsFullEncoding
import DnsPacketization

namespace DnsEngine.Interface

theorem responseTo_same_shape {q old next : Dns.Message} (h : Dns.ResponseTo q old)
    (hheader : next.header = {old.header with tc := next.header.tc})
    (hquestion : next.question = old.question) (hopt : next.opt? = old.opt?)
    (hsets : Dns.ResponseRRSetRules next) (hsender : Dns.SenderRules next) :
    Dns.ResponseTo q next := by
  have hqr' := congrArg Dns.Header.qr hheader
  have hid' := congrArg Dns.Header.id hheader
  have hop' := congrArg Dns.Header.opcode hheader
  have hrd' := congrArg Dns.Header.rd hheader
  have hcode' := congrArg Dns.Header.rcode hheader
  dsimp only at hqr' hid' hop' hrd' hcode'
  have hrcode : next.rcode = old.rcode := by simp only [Dns.Message.rcode, hopt, hcode']
  obtain ⟨hqr,hid,hop,hrd,hno,hedns,_,_⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsets, hsender⟩
  · exact hqr'.trans hqr
  · exact hid'.trans hid
  · exact hop'.trans hop
  · exact hrd'.trans hrd
  · intro hn
    rw [hopt]
    exact hno hn
  · intro o ho
    simpa only [hopt, hquestion, hrcode] using hedns o ho

def minimalPacket (full : Dns.Message) (tc : Bool) : Dns.Message :=
  ⟨{full.header with tc := tc}, full.question, [], [], full.opt?.toList.map .opt⟩

theorem minimalPacket_opt (full : Dns.Message) (tc : Bool) :
    (minimalPacket full tc).opt? = full.opt? := rr_option_opt [] _

theorem minimalPacket_records (full : Dns.Message) (tc : Bool) :
    (minimalPacket full tc).records = [] := by
  have he := rr_option_additionalRRs (h := {full.header with tc := tc})
    (qs := full.question) (an := []) (ns := []) [] full.opt?
  exact he

theorem minimalPacket_sender {full : Dns.Message} (h : Dns.SenderRules full) (tc : Bool) :
    Dns.SenderRules (minimalPacket full tc) := by
  obtain ⟨hz,hcode,httl,hquery,hsrv,hclass,hnoclass,hopt,hmeta,hquestions⟩ := h
  have hrcode : (minimalPacket full tc).rcode = full.rcode := by
    unfold Dns.Message.rcode
    rw [minimalPacket_opt]
    rfl
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hquestions⟩
  · simpa only [hrcode, minimalPacket_opt] using hcode
  · simp only [minimalPacket_records, List.not_mem_nil, false_implies, implies_true]
  · simp only [minimalPacket_records, List.not_mem_nil, false_implies, implies_true]
  · simp only [minimalPacket_records, List.not_mem_nil, false_implies, implies_true]
  · cases ho : full.opt? <;> simp [minimalPacket, ho]
  · simp [minimalPacket]
  · simpa only [minimalPacket_opt] using hopt
  · intro pre x post heq hsig
    have hx : x ∈ (minimalPacket full tc).additional := by rw [heq]; simp
    cases ho : full.opt? with
    | none => simp [minimalPacket, ho] at hx
    | some o =>
      have hx' : x = .opt o := by simpa [minimalPacket, ho] using hx
      subst x
      cases hsig

theorem minimalPacket_rrsets (full : Dns.Message) (tc : Bool) :
    Dns.ResponseRRSetRules (minimalPacket full tc) := by
  unfold Dns.ResponseRRSetRules
  rw [minimalPacket_records]
  simp [minimalPacket, Dns.Message.additionalRRs]

theorem minimalPacket_response {q full : Dns.Message} (h : Dns.ResponseTo q full) (tc : Bool) :
    Dns.ResponseTo q (minimalPacket full tc) :=
  responseTo_same_shape h rfl rfl (minimalPacket_opt full tc)
    (minimalPacket_rrsets full tc) (minimalPacket_sender h.2.2.2.2.2.2.2 tc)

theorem minimalPacket_encodes {full : Dns.Message} (hs : Dns.SenderRules full)
    (hn : ∀q ∈ full.question, q.qname.Valid) (hqlen : full.question.length ≤ 1)
    (ho : ∀o, full.opt? = some o → o.options = []) (tc : Bool) :
    ∃ bytes, Dns.Encodes (minimalPacket full tc) bytes ∧ bytes.length ≤ 282 := by
  have hopen : full.opt?.toList.length ≤ 1 := by cases full.opt? <;> simp
  have he := optMessage_encodes {full.header with tc := tc} full.question [] [] [] full.opt?
    hn (by simp) ho (by omega) (by decide) (by decide) (by simp only [List.length_nil]; omega)
    (minimalPacket_sender hs tc)
  refine ⟨flatOptMessage {full.header with tc := tc} full.question [] [] [] full.opt?, he, ?_⟩
  exact flatOptMessage_minimum_bound _ _ _ hn hqlen

theorem optList_sublist (entries : List Dns.AdditionalRecord) :
    (entries.findSome? fun | .opt o => some o | .rr _ => none).toList.map .opt |>.Sublist entries := by
  induction entries with
  | nil => exact List.Sublist.refl []
  | cons e entries ih =>
    cases e with
    | rr r => exact List.Sublist.cons _ ih
    | opt o => exact List.singleton_sublist.mpr List.mem_cons_self

theorem minimalPacket_truncates (full : Dns.Message) (tc : Bool) :
    Dns.Truncates full (minimalPacket full tc) :=
  ⟨rfl, List.Sublist.refl _, List.nil_sublist _, List.nil_sublist _, optList_sublist _⟩

theorem requiredPart_additional {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).additional = full.opt?.toList.map .opt := by
  classical
  change full.additional.filter _ = _
  rw [hshape, List.filter_append]
  simp only [List.filter_map, Function.comp_def]
  have hf : extras.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  have ht : full.opt?.toList.filter (fun _ => true) = full.opt?.toList := List.filter_eq_self.mpr (by simp)
  rw [hf, ht]
  rfl

theorem requiredPart_opt {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).opt? = full.opt? := by
  have ha := requiredPart_additional (q := q) hshape
  change (Dns.RequiredPart q full).additional.findSome? _ = full.opt?
  rw [ha]
  cases full.opt? <;> rfl

theorem requiredPart_additionalRRs {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).additionalRRs = [] := by
  unfold Dns.Message.additionalRRs
  rw [requiredPart_additional hshape]
  cases full.opt? <;> rfl

theorem requiredPart_records_sublist {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).records.Sublist full.records := by
  classical
  rw [Dns.Message.records, requiredPart_additionalRRs hshape, List.append_nil]
  exact (List.Sublist.append (List.Sublist.refl _) List.filter_sublist).trans
    (List.sublist_append_left (full.answer ++ full.authority) full.additionalRRs)

theorem requiredPart_sender {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.SenderRules full) : Dns.SenderRules (Dns.RequiredPart q full) := by
  classical
  have ha := requiredPart_additional (q := q) hshape
  have hopt' := requiredPart_opt (q := q) hshape
  have hrecords := (requiredPart_records_sublist (q := q) hshape).subset
  have hrcode : (Dns.RequiredPart q full).rcode = full.rcode := by
    unfold Dns.Message.rcode
    rw [hopt']
    rfl
  obtain ⟨hz,hcode,httl,hquery,hsrv,hclass,hnoclass,hopt,hmeta,hquestions⟩ := h
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hquestions⟩
  · simpa only [hrcode,hopt'] using hcode
  · exact fun r hr => httl r (hrecords hr)
  · exact fun r hr => hquery r (hrecords hr)
  · exact fun r hr => hsrv r (hrecords hr)
  · rw [ha]
    cases full.opt? <;> simp
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hnoclass r (List.mem_append_left _ hr)
    · exact hnoclass r (List.mem_append_right _ (List.mem_filter.mp hr).1)
  · simpa only [hopt'] using hopt
  · intro pre x post heq hsig
    have hx : x ∈ (Dns.RequiredPart q full).additional := by rw [heq]; simp
    rw [ha] at hx
    cases ho : full.opt? with
    | none => simp [ho] at hx
    | some o =>
      have hx' : x = .opt o := by simpa [ho] using hx
      subst x
      cases hsig

theorem requiredPart_rrsets {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.ResponseRRSetRules full) : Dns.ResponseRRSetRules (Dns.RequiredPart q full) := by
  classical
  have hrecords := requiredPart_records_sublist (q := q) hshape
  obtain ⟨httl,hpairs,hcross,hcross',hsoa⟩ := h
  refine ⟨fun r hr s hs => httl r (hrecords.subset hr) s (hrecords.subset hs),
    hpairs.sublist hrecords, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [requiredPart_additionalRRs hshape, List.append_nil] at hb
    exact hcross a ha b (List.mem_append_left _ (List.mem_filter.mp hb).1)
  · rw [requiredPart_additionalRRs hshape]
    simp
  · rw [requiredPart_additionalRRs hshape]
    simp

theorem requiredPart_response {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.ResponseTo q full) : Dns.ResponseTo q (Dns.RequiredPart q full) :=
  responseTo_same_shape h rfl rfl (requiredPart_opt hshape)
    (requiredPart_rrsets hshape h.2.2.2.2.2.2.1) (requiredPart_sender hshape h.2.2.2.2.2.2.2)

theorem requiredPart_records_iff {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) (r : Dns.RR) :
    r ∈ (Dns.RequiredPart q full).records ↔ Dns.NeededInResponse q full r := by
  classical
  rw [Dns.Message.records, requiredPart_additionalRRs hshape, List.append_nil]
  simp only [Dns.RequiredPart, List.mem_append, List.mem_filter, decide_eq_true_eq, Dns.NeededInResponse]

theorem needed_same_set {q full : Dns.Message} (h : Dns.ResponseRRSetRules full)
    {a b : Dns.RR} (ha : Dns.NeededInResponse q full a) (hb : b ∈ full.records)
    (hset : Dns.SameRRSet a b) : Dns.NeededInResponse q full b := by
  obtain ⟨_,_,hans,hauth,_⟩ := h
  simp only [Dns.Message.records, List.mem_append] at hb
  rcases ha with ha | ⟨ha,hreq⟩
  · rcases hb with (hb|hb)|hb
    · exact Or.inl hb
    · exact False.elim (hans a ha b (List.mem_append_left _ hb) hset)
    · exact False.elim (hans a ha b (List.mem_append_right _ hb) hset)
  · rcases hb with (hb|hb)|hb
    · exact False.elim (hans b hb a (List.mem_append_left _ ha) (sameRRSet_symm hset))
    · exact Or.inr ⟨hb, (Dns.authorityRequired_sameSet q full a b hset).mp hreq⟩
    · exact False.elim (hauth a ha b hb hset)

theorem requiredPart_whole_sets {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.ResponseRRSetRules full) (r : Dns.RR) (hr : r ∈ full.records)
    (hmissing : r ∉ (Dns.RequiredPart q full).records) :
    ∀ x ∈ (Dns.RequiredPart q full).records, ¬ Dns.SameRRSet x r := by
  intro x hx hset
  have hxneed := (requiredPart_records_iff hshape x).mp hx
  exact hmissing ((requiredPart_records_iff hshape r).mpr (needed_same_set h hxneed hr hset))

theorem requiredPart_truncates {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    Dns.Truncates full (Dns.RequiredPart q full) := by
  classical
  refine ⟨rfl, List.Sublist.refl _, List.Sublist.refl _, List.filter_sublist, ?_⟩
  rw [requiredPart_additional hshape]
  exact optList_sublist _

theorem truncation_required {q full : Dns.Message} {extras : List Dns.RR} {limit : Nat} {fb rb : Dns.Bytes}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (hr : Dns.ResponseTo q full) (htc : full.header.tc = false)
    (hf : Dns.FullEncoding full fb) (hnotfit : Dns.Encodes full fb → limit < fb.length)
    (he : Dns.Encodes (Dns.RequiredPart q full) rb) (hfit : rb.length ≤ limit) :
    Dns.Truncation limit q full fb (Dns.RequiredPart q full) rb := by
  refine ⟨hr, htc, hf, requiredPart_response hshape hr, he, hfit, ?_, ?_,
    requiredPart_truncates hshape, ?_, ?_⟩
  · intro henc hlen
    exact False.elim (Nat.not_le.mpr (hnotfit henc) hlen)
  · intro h
    change full.header.tc = true at h
    rw [htc] at h
    cases h
  · change full.header.tc = true ↔ _
    rw [htc]
    constructor
    · intro h
      cases h
    · rintro ⟨r,_,hneed,hmiss⟩
      exact False.elim (hmiss ((requiredPart_records_iff hshape r).mpr hneed))
  · intro r hrfull hmiss
    exact Or.inl (requiredPart_whole_sets hshape hr.2.2.2.2.2.2.1 r hrfull hmiss)

theorem truncation_minimal {q full : Dns.Message} {limit : Nat} {fb rb : Dns.Bytes}
    (hr : Dns.ResponseTo q full) (htc : full.header.tc = false)
    (hf : Dns.FullEncoding full fb) (hnotfit : Dns.Encodes full fb → limit < fb.length)
    (he : Dns.Encodes (minimalPacket full true) rb) (hfit : rb.length ≤ limit)
    (hsize : (∃ neededBytes, Dns.Encodes (Dns.RequiredPart q full) neededBytes ∧ limit < neededBytes.length) ∨
      Dns.CountUnencodable (Dns.RequiredPart q full))
    (hneeded : ∃r ∈ full.records, Dns.NeededInResponse q full r) :
    Dns.Truncation limit q full fb (minimalPacket full true) rb := by
  refine ⟨hr, htc, hf, minimalPacket_response hr true, he, hfit, ?_, fun _ => hsize,
    minimalPacket_truncates full true, ?_, ?_⟩
  · intro henc hlen
    exact False.elim (Nat.not_le.mpr (hnotfit henc) hlen)
  · constructor
    · intro _
      obtain ⟨r,hr,hneed⟩ := hneeded
      exact ⟨r,hr,hneed, by rw [minimalPacket_records]; simp⟩
    · intro _
      rfl
  · intro r _ _
    left
    rw [minimalPacket_records]
    simp

def literalMessage (m : Dns.Message) (extras : List Dns.RR) : Dns.Bytes :=
  flatOptMessage m.header m.question m.answer m.authority extras m.opt?

theorem literalEncoding_cases {full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (hq : ∀q ∈ full.question, q.qname.Valid)
    (hrr : ∀r ∈ full.records, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, full.opt? = some o → o.options = []) (hs : Dns.SenderRules full) :
    Dns.CountUnencodable full ∨ Dns.Encodes full (literalMessage full extras) := by
  have heq : (⟨full.header, full.question, full.answer, full.authority,
      extras.map .rr ++ full.opt?.toList.map .opt⟩ : Dns.Message) = full := by rw [← hshape]
  have hextra : full.additionalRRs = extras := by
    have he := rr_option_additionalRRs (h := full.header) (qs := full.question)
      (an := full.answer) (ns := full.authority) extras full.opt?
    rw [heq] at he
    exact he
  by_cases hover : Dns.HeaderCountOverflow full
  · exact Or.inl (countOverflow_unencodable hover)
  · have hb : full.question.length < 2^16 ∧ full.answer.length < 2^16 ∧
        full.authority.length < 2^16 ∧ extras.length + full.opt?.toList.length < 2^16 := by
      unfold Dns.HeaderCountOverflow at hover
      rw [hshape, List.length_append, List.length_map, List.length_map] at hover
      omega
    obtain ⟨hqd,han,hns,har⟩ := hb
    have he := optMessage_encodes full.header full.question full.answer full.authority extras full.opt? hq
      (by intro r hr; apply hrr r; simpa only [Dns.Message.records, hextra] using hr)
      ho hqd han hns har (by rw [heq]; exact hs)
    rw [heq] at he
    exact Or.inr he

theorem empty_records_literal_bound {m : Dns.Message} (he : m.records = [])
    (hq : ∀q ∈ m.question, q.qname.Valid) (hqlen : m.question.length ≤ 1) :
    (literalMessage m []).length ≤ 282 := by
  have han := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1
  have hns := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2
  simpa only [literalMessage, han, hns] using flatOptMessage_minimum_bound m.header m.question m.opt? hq hqlen

theorem empty_records_count_bound {m : Dns.Message} (he : m.records = [])
    (hqlen : m.question.length ≤ 1) (har : m.additional.length ≤ 1) : ¬Dns.HeaderCountOverflow m := by
  have han := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1
  have hns := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2
  simp only [Dns.HeaderCountOverflow, han, hns, List.length_nil]
  omega

theorem truncation_exists {q full : Dns.Message} {extras : List Dns.RR} {limit : Nat}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (hq : ∀q ∈ full.question, q.qname.Valid) (hqlen : full.question.length ≤ 1)
    (hrr : ∀r ∈ full.records, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, full.opt? = some o → o.options = [])
    (hr : Dns.ResponseTo q full) (htc : full.header.tc = false) (hlimit : 282 ≤ limit) :
    ∃ fb sent rb, Dns.Truncation limit q full fb sent rb := by
  classical
  have hsender := hr.2.2.2.2.2.2.2
  have htail : ∀fb, Dns.FullEncoding full fb →
      (Dns.Encodes full fb → limit < fb.length) → ∃sent rb, Dns.Truncation limit q full fb sent rb := by
    intro fb hf hnotfit
    let needed := Dns.RequiredPart q full
    have hnopt : needed.opt? = full.opt? := requiredPart_opt hshape
    have hnshape : needed.additional = ([] : List Dns.RR).map .rr ++ needed.opt?.toList.map .opt := by
      rw [hnopt, requiredPart_additional hshape]
      rfl
    have hnq : ∀q ∈ needed.question, q.qname.Valid := hq
    have hnqlen : needed.question.length ≤ 1 := hqlen
    have hno : ∀o, needed.opt? = some o → o.options = [] := by
      simpa only [hnopt] using ho
    have hnrr : ∀r ∈ needed.records, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt := by
      intro r hmem
      exact hrr r ((requiredPart_records_sublist hshape).subset hmem)
    have hcases := literalEncoding_cases hnshape hnq hnrr hno (requiredPart_sender hshape hsender)
    have hminimum : Dns.CountUnencodable needed ∨
        (Dns.Encodes needed (literalMessage needed []) ∧ limit < (literalMessage needed []).length) →
        ∃sent rb, Dns.Truncation limit q full fb sent rb := by
      intro hlarge
      have hnonempty : needed.records ≠ [] := by
        intro hempty
        rcases hlarge with hc | ⟨_,hlarge⟩
        · have har : needed.additional.length ≤ 1 := by
            rw [hnshape, List.length_append, List.length_map, List.length_map]
            cases needed.opt? <;> simp
          exact empty_records_count_bound hempty hnqlen har hc.1
        · have hb := empty_records_literal_bound hempty hnq hnqlen
          omega
      obtain ⟨r,hrneeded⟩ := List.exists_mem_of_ne_nil needed.records hnonempty
      have hneeded : ∃r ∈ full.records, Dns.NeededInResponse q full r :=
        ⟨r, (requiredPart_records_sublist hshape).subset hrneeded,
          (requiredPart_records_iff hshape r).mp hrneeded⟩
      obtain ⟨rb,henc,hbound⟩ := minimalPacket_encodes hsender hq hqlen ho true
      refine ⟨minimalPacket full true, rb,
        truncation_minimal hr htc hf hnotfit henc (Nat.le_trans hbound hlimit) ?_ hneeded⟩
      rcases hlarge with hc | ⟨henc,hlarge⟩
      · exact Or.inr hc
      · exact Or.inl ⟨_,henc,hlarge⟩
    rcases hcases with hc | henc
    · exact hminimum (Or.inl hc)
    · by_cases hfit : (literalMessage needed []).length ≤ limit
      · exact ⟨needed, literalMessage needed [], truncation_required hshape hr htc hf hnotfit henc hfit⟩
      · exact hminimum (Or.inr ⟨henc, by omega⟩)
  rcases literalEncoding_cases hshape hq hrr ho hsender with hc | henc
  · obtain ⟨sent,rb,ht⟩ := htail [] (Or.inr ⟨hc,rfl⟩) (fun he => False.elim (hc.2 ⟨_,he⟩))
    exact ⟨[],sent,rb,ht⟩
  · by_cases hfit : (literalMessage full extras).length ≤ limit
    · exact ⟨_,full,_,DnsEngine.Satisfiable.truncation_whole hr htc henc hfit⟩
    · obtain ⟨sent,rb,ht⟩ := htail (literalMessage full extras) (Or.inl henc) (fun _ => by omega)
      exact ⟨_,sent,rb,ht⟩

#print axioms truncation_exists

#print axioms literalEncoding_cases
#print axioms empty_records_literal_bound
#print axioms empty_records_count_bound

#print axioms truncation_required
#print axioms truncation_minimal

#print axioms requiredPart_records_iff
#print axioms needed_same_set
#print axioms requiredPart_whole_sets
#print axioms requiredPart_truncates

#print axioms requiredPart_additional
#print axioms requiredPart_opt
#print axioms requiredPart_additionalRRs
#print axioms requiredPart_records_sublist
#print axioms requiredPart_sender
#print axioms requiredPart_rrsets
#print axioms requiredPart_response

#print axioms minimalPacket_encodes
#print axioms optList_sublist
#print axioms minimalPacket_truncates

#print axioms responseTo_same_shape
#print axioms minimalPacket_opt
#print axioms minimalPacket_records
#print axioms minimalPacket_sender
#print axioms minimalPacket_rrsets
#print axioms minimalPacket_response

end DnsEngine.Interface
