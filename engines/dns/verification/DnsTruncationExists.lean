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
  obtain ⟨hqr,hid,hop,hrd,hquest,hno,hedns,_,_⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsets, hsender⟩
  · exact hqr'.trans hqr
  · exact hid'.trans hid
  · exact hop'.trans hop
  · exact hrd'.trans hrd
  · simpa only [hquestion, hrcode] using hquest
  · intro hn
    rw [hopt]
    exact hno hn
  · intro o ho
    simpa only [hopt, hrcode] using hedns o ho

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
  · have hqr : (minimalPacket full tc).header.qr = full.header.qr := rfl
    simpa only [hrcode, minimalPacket_opt, hqr] using hcode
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
    (minimalPacket_rrsets full tc) (minimalPacket_sender h.2.2.2.2.2.2.2.2 tc)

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

/-- The in-domain glue of `full` (RFC 9471 section 3.1) among `extras`. -/
noncomputable def glueOf (q full : Dns.Message) (extras : List Dns.RR) : List Dns.RR :=
  open Classical in extras.filter fun r => decide (Dns.InDomainGlue q full r)

theorem shape_additionalRRs {m : Dns.Message} {extras : List Dns.RR}
    (hshape : m.additional = extras.map .rr ++ m.opt?.toList.map .opt) :
    m.additionalRRs = extras := by
  have he := rr_option_additionalRRs (h := m.header) (qs := m.question) (an := m.answer)
    (ns := m.authority) extras m.opt?
  have heq : (⟨m.header, m.question, m.answer, m.authority,
      extras.map .rr ++ m.opt?.toList.map .opt⟩ : Dns.Message) = m := by rw [← hshape]
  rw [heq] at he
  exact he

theorem requiredPart_additional {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).additional =
      (glueOf q full extras).map .rr ++ full.opt?.toList.map .opt := by
  classical
  change full.additional.filter _ = _
  rw [hshape, List.filter_append]
  simp only [List.filter_map, Function.comp_def, glueOf]
  have ht : full.opt?.toList.filter (fun _ => true) = full.opt?.toList :=
    List.filter_eq_self.mpr (by simp)
  rw [ht]

theorem requiredPart_opt {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).opt? = full.opt? := by
  have ha := requiredPart_additional (q := q) hshape
  have he := rr_option_opt (h := (Dns.RequiredPart q full).header)
    (qs := (Dns.RequiredPart q full).question) (an := (Dns.RequiredPart q full).answer)
    (ns := (Dns.RequiredPart q full).authority) (glueOf q full extras) full.opt?
  rw [← ha] at he
  exact he

theorem requiredPart_additionalRRs {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).additionalRRs = glueOf q full extras := by
  have ha := requiredPart_additional (q := q) hshape
  rw [← requiredPart_opt (q := q) hshape] at ha
  exact shape_additionalRRs ha

theorem requiredPart_records_sublist {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) :
    (Dns.RequiredPart q full).records.Sublist full.records := by
  classical
  rw [Dns.Message.records, Dns.Message.records, requiredPart_additionalRRs hshape,
    shape_additionalRRs hshape]
  exact List.Sublist.append (List.Sublist.append (List.Sublist.refl _) List.filter_sublist)
    List.filter_sublist

theorem glue_not_signature {q full : Dns.Message} {r : Dns.RR} (h : Dns.InDomainGlue q full r) :
    Dns.isTsigOrSig0 (.rr r) = false := by
  rcases h.1 with ht | ht <;>
    simp [Dns.isTsigOrSig0, ht, Dns.RRType.a, Dns.RRType.aaaa]

theorem requiredPart_sender {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.SenderRules full) : Dns.SenderRules (Dns.RequiredPart q full) := by
  classical
  have hopt' := requiredPart_opt (q := q) hshape
  have hrecords := (requiredPart_records_sublist (q := q) hshape).subset
  have hrcode : (Dns.RequiredPart q full).rcode = full.rcode := by
    unfold Dns.Message.rcode
    rw [hopt']
    rfl
  obtain ⟨hz,hcode,httl,hquery,hsrv,hclass,hnoclass,hopt,hmeta,hquestions⟩ := h
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hquestions⟩
  · have hqr : (Dns.RequiredPart q full).header.qr = full.header.qr := rfl
    simpa only [hrcode, hopt', hqr] using hcode
  · exact fun r hr => httl r (hrecords hr)
  · exact fun r hr => hquery r (hrecords hr)
  · exact fun r hr => hsrv r (hrecords hr)
  · exact fun r hr => hclass r (List.mem_filter.mp hr).1
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hnoclass r (List.mem_append_left _ hr)
    · exact hnoclass r (List.mem_append_right _ (List.mem_filter.mp hr).1)
  · simpa only [hopt'] using hopt
  · intro pre x post heq hsig
    have hx : x ∈ (Dns.RequiredPart q full).additional := by rw [heq]; simp
    have hkept := (List.mem_filter.mp hx).2
    cases x with
    | opt o => cases hsig
    | rr r =>
      have hg : Dns.InDomainGlue q full r := by simpa using hkept
      rw [glue_not_signature hg] at hsig
      cases hsig

theorem requiredPart_rrsets {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.ResponseRRSetRules full) : Dns.ResponseRRSetRules (Dns.RequiredPart q full) := by
  classical
  have hrecords := requiredPart_records_sublist (q := q) hshape
  have hglue : ∀ r ∈ (Dns.RequiredPart q full).additionalRRs, r ∈ full.additionalRRs := by
    intro r hr
    rw [requiredPart_additionalRRs hshape] at hr
    rw [shape_additionalRRs hshape]
    exact (List.mem_filter.mp hr).1
  obtain ⟨httl,hpairs,hcross,hcross',hsoa⟩ := h
  refine ⟨fun r hr s hs => httl r (hrecords.subset hr) s (hrecords.subset hs),
    hpairs.sublist hrecords, ?_, ?_, ?_⟩
  · intro a ha b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hcross a ha b (List.mem_append_left _ (List.mem_filter.mp hb).1)
    · exact hcross a ha b (List.mem_append_right _ (hglue b hb))
  · intro a ha b hb
    exact hcross' a (List.mem_filter.mp ha).1 b (hglue b hb)
  · exact fun r hr => hsoa r (hglue r hr)

theorem requiredPart_response {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.ResponseTo q full) : Dns.ResponseTo q (Dns.RequiredPart q full) :=
  responseTo_same_shape h rfl rfl (requiredPart_opt hshape)
    (requiredPart_rrsets hshape h.2.2.2.2.2.2.2.1) (requiredPart_sender hshape h.2.2.2.2.2.2.2.2)

theorem requiredPart_records_iff {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt) (r : Dns.RR) :
    r ∈ (Dns.RequiredPart q full).records ↔ Dns.NeededInResponse q full r := by
  classical
  rw [Dns.Message.records, requiredPart_additionalRRs hshape]
  simp only [Dns.RequiredPart, glueOf, List.mem_append, List.mem_filter, decide_eq_true_eq,
    Dns.NeededInResponse, shape_additionalRRs hshape, or_assoc]

theorem needed_same_set {q full : Dns.Message} (h : Dns.ResponseRRSetRules full)
    {a b : Dns.RR} (ha : Dns.NeededInResponse q full a) (hb : b ∈ full.records)
    (hset : Dns.SameRRSet a b) : Dns.NeededInResponse q full b := by
  obtain ⟨_,_,hans,hauth,_⟩ := h
  simp only [Dns.Message.records, List.mem_append] at hb
  rcases ha with ha | ⟨ha,hreq⟩ | ⟨ha,hglue⟩
  · rcases hb with (hb|hb)|hb
    · exact Or.inl hb
    · exact False.elim (hans a ha b (List.mem_append_left _ hb) hset)
    · exact False.elim (hans a ha b (List.mem_append_right _ hb) hset)
  · rcases hb with (hb|hb)|hb
    · exact False.elim (hans b hb a (List.mem_append_left _ ha) (sameRRSet_symm hset))
    · exact Or.inr (Or.inl ⟨hb, (Dns.authorityRequired_sameSet q full a b hset).mp hreq⟩)
    · exact False.elim (hauth a ha b hb hset)
  · rcases hb with (hb|hb)|hb
    · exact False.elim (hans b hb a (List.mem_append_right _ ha) (sameRRSet_symm hset))
    · exact False.elim (hauth b hb a ha (sameRRSet_symm hset))
    · exact Or.inr (Or.inr ⟨hb, (Dns.inDomainGlue_sameSet q full a b hset).mp hglue⟩)

theorem requiredPart_whole_sets {q full : Dns.Message} {extras : List Dns.RR}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (h : Dns.ResponseRRSetRules full) (r : Dns.RR) (hr : r ∈ full.records)
    (hmissing : r ∉ (Dns.RequiredPart q full).records) :
    ∀ x ∈ (Dns.RequiredPart q full).records, ¬ Dns.SameRRSet x r := by
  intro x hx hset
  have hxneed := (requiredPart_records_iff hshape x).mp hx
  exact hmissing ((requiredPart_records_iff hshape r).mpr (needed_same_set h hxneed hr hset))

theorem requiredPart_truncates (q full : Dns.Message) :
    Dns.Truncates full (Dns.RequiredPart q full) := by
  classical
  exact ⟨rfl, List.Sublist.refl _, List.Sublist.refl _, List.filter_sublist, List.filter_sublist⟩

theorem truncation_required {q full : Dns.Message} {extras : List Dns.RR} {limit : Nat}
    {fb : Option Dns.Bytes} {rb : Dns.Bytes}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (hr : Dns.ResponseTo q full) (htc : full.header.tc = false)
    (hf : Dns.FullEncoding full fb) (hnotfit : ∀ b, fb = some b → limit < b.length)
    (he : Dns.Encodes (Dns.RequiredPart q full) rb) (hfit : rb.length ≤ limit) :
    Dns.Truncation limit q full fb (Dns.RequiredPart q full) rb := by
  refine ⟨hr, htc, hf, requiredPart_response hshape hr, he, hfit, ?_, ?_,
    requiredPart_truncates q full, ?_, ?_⟩
  · intro b hb hlen
    exact False.elim (Nat.not_le.mpr (hnotfit b hb) hlen)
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
    exact Or.inl (requiredPart_whole_sets hshape hr.2.2.2.2.2.2.2.1 r hrfull hmiss)

theorem truncation_minimal {q full : Dns.Message} {limit : Nat} {fb : Option Dns.Bytes}
    {rb : Dns.Bytes}
    (hr : Dns.ResponseTo q full) (htc : full.header.tc = false)
    (hf : Dns.FullEncoding full fb) (hnotfit : ∀ b, fb = some b → limit < b.length)
    (he : Dns.Encodes (minimalPacket full true) rb) (hfit : rb.length ≤ limit)
    (hsize : Dns.Exceeds limit (Dns.RequiredPart q full))
    (hneeded : ∃r ∈ full.records, Dns.NeededInResponse q full r) :
    Dns.Truncation limit q full fb (minimalPacket full true) rb := by
  refine ⟨hr, htc, hf, minimalPacket_response hr true, he, hfit, ?_, fun _ => hsize,
    minimalPacket_truncates full true, ?_, ?_⟩
  · intro b hb hlen
    exact False.elim (Nat.not_le.mpr (hnotfit b hb) hlen)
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
    ¬ Dns.CountsFit full ∨ Dns.Encodes full (literalMessage full extras) := by
  have heq : (⟨full.header, full.question, full.answer, full.authority,
      extras.map .rr ++ full.opt?.toList.map .opt⟩ : Dns.Message) = full := by rw [← hshape]
  have hextra : full.additionalRRs = extras := by
    have he := rr_option_additionalRRs (h := full.header) (qs := full.question)
      (an := full.answer) (ns := full.authority) extras full.opt?
    rw [heq] at he
    exact he
  by_cases hfits : Dns.CountsFit full
  · have hb : full.question.length < 2^16 ∧ full.answer.length < 2^16 ∧
        full.authority.length < 2^16 ∧ extras.length + full.opt?.toList.length < 2^16 := by
      unfold Dns.CountsFit at hfits
      rw [hshape, List.length_append, List.length_map, List.length_map] at hfits
      omega
    obtain ⟨hqd,han,hns,har⟩ := hb
    have he := optMessage_encodes full.header full.question full.answer full.authority extras full.opt? hq
      (by intro r hr; apply hrr r; simpa only [Dns.Message.records, hextra] using hr)
      ho hqd han hns har (by rw [heq]; exact hs)
    rw [heq] at he
    exact Or.inr he
  · exact Or.inl hfits

theorem empty_records_literal_bound {m : Dns.Message} (he : m.records = [])
    (hq : ∀q ∈ m.question, q.qname.Valid) (hqlen : m.question.length ≤ 1) :
    (literalMessage m []).length ≤ 282 := by
  have han := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1
  have hns := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2
  simpa only [literalMessage, han, hns] using flatOptMessage_minimum_bound m.header m.question m.opt? hq hqlen

theorem empty_records_count_bound {m : Dns.Message} (he : m.records = [])
    (hqlen : m.question.length ≤ 1) (har : m.additional.length ≤ 1) : Dns.CountsFit m := by
  have han := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1
  have hns := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2
  simp only [Dns.CountsFit, han, hns, List.length_nil]
  omega

theorem truncation_exists {q full : Dns.Message} {extras : List Dns.RR} {limit : Nat}
    (hshape : full.additional = extras.map .rr ++ full.opt?.toList.map .opt)
    (hq : ∀q ∈ full.question, q.qname.Valid) (hqlen : full.question.length ≤ 1)
    (hrr : ∀r ∈ full.records, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, full.opt? = some o → o.options = [])
    (hr : Dns.ResponseTo q full) (htc : full.header.tc = false) (hlimit : 282 ≤ limit) :
    ∃ fb sent rb, Dns.Truncation limit q full fb sent rb := by
  classical
  have hsender := hr.2.2.2.2.2.2.2.2
  have htail : ∀fb, Dns.FullEncoding full fb →
      (∀ b, fb = some b → limit < b.length) → ∃sent rb, Dns.Truncation limit q full fb sent rb := by
    intro fb hf hnotfit
    let needed := Dns.RequiredPart q full
    have hnopt : needed.opt? = full.opt? := requiredPart_opt hshape
    let glue := glueOf q full extras
    have hnshape : needed.additional = glue.map .rr ++ needed.opt?.toList.map .opt := by
      rw [hnopt, requiredPart_additional hshape]
    have hnq : ∀q ∈ needed.question, q.qname.Valid := hq
    have hnqlen : needed.question.length ≤ 1 := hqlen
    have hno : ∀o, needed.opt? = some o → o.options = [] := by
      simpa only [hnopt] using ho
    have hnrr : ∀r ∈ needed.records, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt := by
      intro r hmem
      exact hrr r ((requiredPart_records_sublist hshape).subset hmem)
    have hcases := literalEncoding_cases hnshape hnq hnrr hno (requiredPart_sender hshape hsender)
    have hminimum : ¬ Dns.CountsFit needed ∨
        (Dns.Encodes needed (literalMessage needed glue) ∧
          limit < (literalMessage needed glue).length) →
        ∃sent rb, Dns.Truncation limit q full fb sent rb := by
      intro hlarge
      have hnonempty : needed.records ≠ [] := by
        intro hempty
        have hglue : glue = [] := by
          have hrrs : needed.additionalRRs = [] :=
            (List.append_eq_nil_iff.mp hempty).2
          rw [requiredPart_additionalRRs hshape] at hrrs
          exact hrrs
        rcases hlarge with hc | ⟨_,hlarge⟩
        · have har : needed.additional.length ≤ 1 := by
            rw [hnshape, hglue, List.length_append, List.length_map, List.length_map]
            cases needed.opt? <;> simp
          exact hc (empty_records_count_bound hempty hnqlen har)
        · have hb := empty_records_literal_bound hempty hnq hnqlen
          rw [hglue] at hlarge
          omega
      obtain ⟨r,hrneeded⟩ := List.exists_mem_of_ne_nil needed.records hnonempty
      have hneeded : ∃r ∈ full.records, Dns.NeededInResponse q full r :=
        ⟨r, (requiredPart_records_sublist hshape).subset hrneeded,
          (requiredPart_records_iff hshape r).mp hrneeded⟩
      obtain ⟨rb,henc,hbound⟩ := minimalPacket_encodes hsender hq hqlen ho true
      refine ⟨minimalPacket full true, rb,
        truncation_minimal hr htc hf hnotfit henc (Nat.le_trans hbound hlimit) ?_ hneeded⟩
      rcases hlarge with hc | ⟨henc,hlarge⟩
      · exact Or.inl hc
      · exact Or.inr ⟨_,henc,hlarge⟩
    rcases hcases with hc | henc
    · exact hminimum (Or.inl hc)
    · by_cases hfit : (literalMessage needed glue).length ≤ limit
      · exact ⟨needed, literalMessage needed glue,
          truncation_required hshape hr htc hf hnotfit henc hfit⟩
      · exact hminimum (Or.inr ⟨henc, by omega⟩)
  rcases literalEncoding_cases hshape hq hrr ho hsender with hc | henc
  · have hvalid : ∀ r ∈ full.records, r.WireValid :=
      fun r hm => sender_record_wireValid hsender hm (hrr r hm)
    obtain ⟨sent,rb,ht⟩ := htail none ⟨hc, hvalid, hq⟩ (fun _ hb => by cases hb)
    exact ⟨none,sent,rb,ht⟩
  · by_cases hfit : (literalMessage full extras).length ≤ limit
    · exact ⟨_,full,_,DnsEngine.Satisfiable.truncation_whole hr htc henc hfit⟩
    · obtain ⟨sent,rb,ht⟩ := htail (some (literalMessage full extras)) henc
        (fun b hb => by cases hb; omega)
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
#print axioms shape_additionalRRs
#print axioms glue_not_signature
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
