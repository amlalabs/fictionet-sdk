import DnsEncLogicSpec

/-! # The emitter's checks are the RFC's limits and sender rules

For borrowed fields that stand for a message `m` (`Mean`), the checks
`Message::emitter` makes beyond names and RDATA (`accepts`) pass exactly
when `m` is within the RFCs' field limits (`Dns.Wire.MessageFits`) and
meets the sender rules (`Dns.SenderRules`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncAccept

open DnsEncWalk

/-- The three record sections `accepts` runs, as `Message::emitter` runs them. -/
def chainOf (msg : dns_message.Message) (bytes : Slice U8) : Option St :=
  do
    let st ← msg.answers.val.foldlM (recCheck bytes 1)
      { opt := false, optTtl := 0, metaSeen := false }
    let st ← msg.authorities.val.foldlM (recCheck bytes 2) st
    msg.additionals.val.foldlM (recCheck bytes 3) st

theorem accepts_split (msg : dns_message.Message) (bytes : Slice U8) :
    accepts msg bytes = true ↔
      ((msg.flags.val / 64 % 2 == 0 && msg.questions.length < 2 ^ 16 &&
        msg.answers.length < 2 ^ 16 && msg.authorities.length < 2 ^ 16 &&
        msg.additionals.length < 2 ^ 16 &&
        (msg.flags.val / 2 ^ 11 % 16 != 0 || msg.questions.length ≤ 1)) = true ∧
      ∃ st, chainOf msg bytes = some st ∧ rcodeOk msg.flags.val st = true) := by
  unfold accepts chainOf
  split
  next st heq =>
    rw [heq]
    simp [Bool.and_eq_true]
  next heq =>
    rw [heq]
    simp

theorem mem_records_cases (m : Dns.Message) {r : Dns.RR} (h : r ∈ m.records) :
    r ∈ m.answer ∨ r ∈ m.authority ∨ r ∈ m.additionalRRs := by
  simp only [Dns.Message.records, List.mem_append] at h
  tauto

/-- A record of the message's records, by its section. -/
theorem mem_records_ans (m : Dns.Message) {x : Dns.RR} (h : x ∈ m.answer) : x ∈ m.records := by
  simp [Dns.Message.records, h]

theorem mem_records_auth (m : Dns.Message) {x : Dns.RR} (h : x ∈ m.authority) :
    x ∈ m.records := by
  simp [Dns.Message.records, h]

theorem mem_records_add (m : Dns.Message) {x : Dns.RR} (h : x ∈ m.additionalRRs) :
    x ∈ m.records := by
  simp [Dns.Message.records, h]

theorem findSome_mem (xs : List Dns.AdditionalRecord) (o : Dns.Opt)
    (h : xs.findSome? optOfA = some o) : Dns.AdditionalRecord.opt o ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases a with
    | opt o' =>
      simp only [List.findSome?, optOfA, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    | rr x =>
      simp only [List.findSome?, optOfA] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The emitter's chain, from the empty state, succeeds with state `s` exactly
when the answer and authority sections pass and the additional section's
fold succeeds with `s`. -/
theorem chainOf_iff (msg : dns_message.Message) (bytes : Slice U8) (P : St → Prop) :
    (∃ s, chainOf msg bytes = some s ∧ P s) ↔
      ((msg.answers.val.foldlM (recCheck bytes 1)
          { opt := false, optTtl := 0, metaSeen := false }).isSome = true ∧
        (msg.authorities.val.foldlM (recCheck bytes 2)
          { opt := false, optTtl := 0, metaSeen := false }).isSome = true ∧
        ∃ s, msg.additionals.val.foldlM (recCheck bytes 3)
            { opt := false, optTtl := 0, metaSeen := false } = some s ∧ P s) := by
  unfold chainOf
  cases hA : msg.answers.val.foldlM (recCheck bytes 1)
      { opt := false, optTtl := 0, metaSeen := false } with
  | none => simp
  | some sA =>
    have hsA := fold_state12 (sec := 1) (by decide) _ _ _ hA
    subst hsA
    cases hB : msg.authorities.val.foldlM (recCheck bytes 2)
        { opt := false, optTtl := 0, metaSeen := false } with
    | none => simp [hB]
    | some sB =>
      have hsB := fold_state12 (sec := 2) (by decide) _ _ _ hB
      subst hsB
      simp [hB]

/-- RCODE of the message, from the state the additional section ends in. -/
theorem rcode_of_fold3 (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message)
    (hhdr : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hf : msg.flags.val < 2 ^ 16)
    (hadd : List.Forall₂ (AMean bytes) msg.additionals.val m.additional)
    (s : St) (hs : msg.additionals.val.foldlM (recCheck bytes 3)
      { opt := false, optTtl := 0, metaSeen := false } = some s) :
    rcodeOk msg.flags.val s = true ↔
      (m.rcode ≤ Dns.Rcode.baseLimit m.header.qr ∨
        (m.header.qr = true ∧ m.rcode = 9) ∨
        (m.header.qr = true ∧ m.rcode = Dns.Rcode.badVers ∧ m.opt?.isSome)) := by
  obtain ⟨hqr, _, _, hrc⟩ := header_facts msg m hhdr hf
  obtain ⟨hopt1, hext1⟩ := fold3_state hadd _ s hs
  have hopt : s.opt = m.opt?.isSome := by
    rw [opt?_eq]
    simpa using hopt1
  have hext : ∀ o, m.opt? = some o → s.optTtl / 2 ^ 24 = o.extendedRcode.val := by
    intro o ho
    rw [opt?_eq] at ho
    exact hext1 o ho rfl
  exact rcode_iff m msg.flags.val s hqr hrc hopt hext

theorem chain_iff (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message)
    (hm : Mean msg bytes m) :
    (∃ s, chainOf msg bytes = some s ∧ rcodeOk msg.flags.val s = true) ↔
      ((∀ x ∈ m.answer, Pass12 x) ∧ (∀ x ∈ m.authority, Pass12 x) ∧
        Ok3 false false m.additional ∧
        (m.rcode ≤ Dns.Rcode.baseLimit m.header.qr ∨
          (m.header.qr = true ∧ m.rcode = 9) ∨
          (m.header.qr = true ∧ m.rcode = Dns.Rcode.badVers ∧ m.opt?.isSome))) := by
  have hf : msg.flags.val < 2 ^ 16 := msg.flags.hBounds
  obtain ⟨hh, _, ha, hau, hadd⟩ := hm
  rw [chainOf_iff]
  have F1 := fold12 (bytes := bytes) (sec := 1) (by decide) ha
    { opt := false, optTtl := 0, metaSeen := false } rfl
  have F2 := fold12 (bytes := bytes) (sec := 2) (by decide) hau
    { opt := false, optTtl := 0, metaSeen := false } rfl
  have F3 := fold3 (bytes := bytes) hadd { opt := false, optTtl := 0, metaSeen := false }
  constructor
  · rintro ⟨h1, h2, s, hs, hr⟩
    have hO : Ok3 false false m.additional := by
      have := F3.mp (by rw [hs]; rfl)
      exact this
    exact ⟨F1.mp h1, F2.mp h2, hO,
      (rcode_of_fold3 msg bytes m hh hf hadd s hs).mp hr⟩
  · rintro ⟨hP1, hP2, hO, hR⟩
    have h3 : (msg.additionals.val.foldlM (recCheck bytes 3)
        { opt := false, optTtl := 0, metaSeen := false }).isSome = true := F3.mpr hO
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
    exact ⟨F1.mpr hP1, F2.mpr hP2, s, hs,
      (rcode_of_fold3 msg bytes m hh hf hadd s hs).mpr hR⟩

/-- The Bool checks of `accepts` before the chain: the Z bit, the counts, and
OPCODE 0's one question (RFC 1035 4.1.1, RFC 9619 4). -/
theorem bool_iff (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message)
    (hhdr : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hf : msg.flags.val < 2 ^ 16)
    (hq : List.Forall₂ (QMean bytes) msg.questions.val m.question)
    (ha : List.Forall₂ (RMean bytes) msg.answers.val m.answer)
    (hau : List.Forall₂ (RMean bytes) msg.authorities.val m.authority)
    (hadd : List.Forall₂ (AMean bytes) msg.additionals.val m.additional) :
    (msg.flags.val / 64 % 2 == 0 && msg.questions.length < 2 ^ 16 &&
        msg.answers.length < 2 ^ 16 && msg.authorities.length < 2 ^ 16 &&
        msg.additionals.length < 2 ^ 16 &&
        (msg.flags.val / 2 ^ 11 % 16 != 0 || msg.questions.length ≤ 1)) = true ↔
      (m.header.z.val < 4 ∧ Dns.CountsFit m ∧ (m.header.opcode.val = 0 → m.question.length ≤ 1)) := by
  obtain ⟨_, hzz, hop, _⟩ := header_facts msg m hhdr hf
  have lq := hq.length_eq
  have la := ha.length_eq
  have lau := hau.length_eq
  have ladd := hadd.length_eq
  unfold Dns.CountsFit
  simp only [Slice.length] at *
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
    hzz, hop, lq, la, lau, ladd]
  omega

/-- The spec's conditions, split by what `accepts` checks (RFC 1035 4.1.1-4.1.3,
RFC 2181 8, RFC 6891 6.1.1, RFC 8945 4.1 and 4.2, RFC 9619 4). -/
theorem spec_split (m : Dns.Message) (hqv : ∀ q ∈ m.question, q.qname.Valid) :
    (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) ↔
      ((m.header.z.val < 4 ∧ Dns.CountsFit m ∧ (m.header.opcode.val = 0 → m.question.length ≤ 1)) ∧
        ((∀ x ∈ m.answer, Pass12 x) ∧ (∀ x ∈ m.authority, Pass12 x) ∧
          Ok3 false false m.additional ∧
          (m.rcode ≤ Dns.Rcode.baseLimit m.header.qr ∨
            (m.header.qr = true ∧ m.rcode = 9) ∨
            (m.header.qr = true ∧ m.rcode = Dns.Rcode.badVers ∧ m.opt?.isSome)))) := by
  constructor
  · rintro ⟨⟨_, hans, hauth, hadd, hopt, hcnt⟩, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9,
      hS10, hS11, hS12⟩
    refine ⟨⟨hS1, hcnt, hS12⟩, ?_, ?_, ?_, hS2⟩
    · intro x hx
      exact ⟨hans x hx, hS3 x (mem_records_ans m hx), hS4 x (mem_records_ans m hx),
        hS8 x (List.mem_append_left _ hx), hS7 x (List.mem_append_left _ hx)⟩
    · intro x hx
      exact ⟨hauth x hx, hS3 x (mem_records_auth m hx), hS4 x (mem_records_auth m hx),
        hS8 x (List.mem_append_right _ hx), hS7 x (List.mem_append_right _ hx)⟩
    · rw [additionalPasses_start]
      refine ⟨?_, hS11, hopt⟩
      intro a ha
      cases a with
      | rr x =>
        have hr := hadd (.rr x) ha
        have hm3 := (mem_additionalRRs m x).mpr ha
        refine ⟨hr, hS3 x (mem_records_add m hm3), hS4 x (mem_records_add m hm3),
          fun h250 => hS9 x hm3 h250, ?_⟩
        intro hnt hc
        have h' := hS6 (.rr x) ha x rfl hc
        simp_all
      | opt o =>
        have hmo : m.opt? = some o := by
          rw [opt?_eq]
          exact findSome_opt_of_mem m.additional o ha hopt
        exact ⟨hadd (.opt o) ha, (hS10 o hmo).1, (hS10 o hmo).2⟩
  · rintro ⟨⟨hz, hcnt, hop⟩, hans, hauth, hadd, hrc⟩
    obtain ⟨hPA, hML, hOC⟩ := (additionalPasses_start m.additional).mp hadd
    refine ⟨⟨hqv, fun x hx => (hans x hx).1, fun x hx => (hauth x hx).1,
      fun a ha => ?_, hOC, hcnt⟩, hz, hrc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hML, hop⟩
    · cases a with
      | rr x => exact (hPA (.rr x) ha).1
      | opt o => exact (hPA (.opt o) ha).1
    · intro r hr
      rcases mem_records_cases m hr with h | h | h
      · exact (hans r h).2.1
      · exact (hauth r h).2.1
      · exact (hPA (.rr r) ((mem_additionalRRs m r).mp h)).2.1
    · intro r hr
      rcases mem_records_cases m hr with h | h | h
      · exact (hans r h).2.2.1
      · exact (hauth r h).2.2.1
      · exact (hPA (.rr r) ((mem_additionalRRs m r).mp h)).2.2.1
    · intro r hr ht hc
      rcases mem_records_cases m hr with h | h | h
      · exact srv_of_fits (hans r h).1 ht hc
      · exact srv_of_fits (hauth r h).1 ht hc
      · exact srv_of_fits (hPA (.rr r) ((mem_additionalRRs m r).mp h)).1 ht hc
    · intro r hr x hrx hc
      subst hrx
      cases htsig : Dns.isTsigOrSig0 (Dns.AdditionalRecord.rr x) with
      | false => exact absurd hc ((hPA (.rr x) hr).2.2.2.2 htsig)
      | true => rfl
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact (hans r h).2.2.2.2
      · exact (hauth r h).2.2.2.2
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact (hans r h).2.2.2.1
      · exact (hauth r h).2.2.2.1
    · intro r hr h250
      exact (hPA (.rr r) ((mem_additionalRRs m r).mp hr)).2.2.2.1 h250
    · intro o ho
      have hmem := findSome_mem m.additional o (by rw [← opt?_eq m]; exact ho)
      exact (hPA (.opt o) hmem).2

/-- What `Message::emitter` accepts beyond names and RDATA is exactly the RFCs'
field limits and sender rules, for the borrowed fields that stand for `m`. -/
theorem accepts_iff (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hm : Mean msg bytes m) :
    accepts msg bytes = true ↔ Dns.Wire.MessageFits m ∧ Dns.SenderRules m := by
  have _hmax := hmax
  have hf : msg.flags.val < 2 ^ 16 := msg.flags.hBounds
  obtain ⟨hh, hq, ha, hau, hadd⟩ := hm
  have hqv : ∀ q ∈ m.question, q.qname.Valid := qvalid_all hq
  rw [accepts_split, spec_split m hqv,
    chain_iff msg bytes m ⟨hh, hq, ha, hau, hadd⟩,
    bool_iff msg bytes m hh hf hq ha hau hadd]

end DnsEncAccept
