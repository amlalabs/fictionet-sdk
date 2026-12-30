import DnsMessage.RecordStep
import DnsMessage.SectionSpec

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


/-! ## Whole-message driver & section loops -/

abbrev ParseState :=
  Usize × RM × List dns_message.Event × Option dns_message.Error × Bool


/-- Helper for `ReadMessage::next` clearing `out`. -/
theorem next_some (p : RM) (v : core.result.Result (fictionet_codec.parse.Fed dns_message.Event) dns_message.Error)
    (ho : p.out = some v) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next p =
      ok (some v, { p with out := none }) := by
  simp only [DnsMessage.next_eq]
  simp [ho, core.option.Option.take]

theorem next_none (p : RM) (ho : p.out = none) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next p =
      ok (none, p) := by
  simp only [DnsMessage.next_eq]
  cases p; simp at ho; subst ho; rfl

theorem end_cut (p : RM) (hoff : p.offset ≠ 0#usize)
    (hst : p.stage = .Header ∨ p.stage = .Name ∨ p.stage = .Question ∨ p.stage = .Record ∨ p.stage = .Data) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p =
      ok (.Err (.Shape .Cut), { p with stage := .Done }) := by
  simp only [DnsMessage.end_eq]
  rcases hst with h | h | h | h | h <;>
    simp [hoff, h]

/-- Invariant describing an active parser state ready to read the next item
at `(sec, c0, c1, c2, c3)` with `sec ∈ {0, 1, 2, 3}` (or `stage = .Done` when all remaining counts are 0). -/
def Ready (msg : Slice U8) (m : RM) (tbl : Dns.Table) (pos : Usize) (sec : Nat)
    (c0 c1 c2 c3 : Nat) (optSeen : Bool) : Prop :=
  m.offset = pos ∧
  12 ≤ pos.val ∧ pos.val ≤ msg.val.length ∧
  DnsRData.TableRep m.lengths tbl ∧
  DnsRData.Prior tbl pos.val ∧
  Placed wire(msg.val) tbl pos.val ∧
  m.counts.val = [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] ∧
  c0 < 2 ^ 16 ∧ c1 < 2 ^ 16 ∧ c2 < 2 ^ 16 ∧ c3 < 2 ^ 16 ∧
  m.opt_seen = optSeen ∧
  m.have = 0#usize ∧
  m.out = none ∧
  m.section.val = sec ∧
  (if sec = 4 then m.stage = .Done
   else sec < 4 ∧ m.stage = .Name ∧ (m.counts.val[sec]!).val ≠ 0 ∧
     m.scan = ⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)

theorem Ready.next_stage {msg : Slice U8} {m : RM} {tbl : Dns.Table} {pos : Usize}
    {sec c0 c1 c2 c3 : Nat} {optSeen : Bool} (ready : Ready msg m tbl pos sec c0 c1 c2 c3 optSeen) :
    if sec = 4 then m.stage = .Done
    else sec < 4 ∧ m.stage = .Name ∧ (m.counts.val[sec]!).val ≠ 0 ∧
      m.scan = ⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ := by
  unfold Ready at ready
  iterate 15 (replace ready := ready.2)
  exact ready

theorem Ready.counts_eq {msg : Slice U8} {m : RM} {tbl : Dns.Table} {pos : Usize}
    {sec c0 c1 c2 c3 : Nat} {optSeen : Bool} (ready : Ready msg m tbl pos sec c0 c1 c2 c3 optSeen) :
    m.counts.val = [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] := by
  obtain ⟨_, _, _, _, _, _, counts, _⟩ := ready
  exact counts

theorem mkU16_val (n : Nat) (h : n < 2 ^ 16) : (DnsRData.mkU16 n).val = n := by
  unfold DnsRData.mkU16
  simp [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 65536)]

/-- Predicate matching the events emitted for questions against `List Dns.Question`. -/
def QuestionsMatch (msg : Slice U8) : List dns_message.Event → List Dns.Question → Prop
  | [], [] => True
  | .Question qev :: evs, q :: qs =>
      qev.kind.val = q.qtype.val ∧ qev.class.val = q.qclass.val ∧
      qev.name.wire.start.val < qev.name.wire.end.val ∧
      qev.name.wire.end.val + 4 ≤ msg.val.length ∧
      (∃ tbl tbl', Placed wire(msg.val) tbl qev.name.wire.start.val ∧
        Dns.decodeQuestion wire(msg.val) tbl qev.name.wire.start.val =
          .ok (q, qev.name.wire.end.val + 4, tbl')) ∧
      QuestionsMatch msg evs qs
  | _, _ => False


theorem questionsMatch_append (msg : Slice U8) : ∀ evs1 qs1 evs2 qs2,
    QuestionsMatch msg evs1 qs1 → QuestionsMatch msg evs2 qs2 →
    QuestionsMatch msg (evs1 ++ evs2) (qs1 ++ qs2) := by
  intro evs1; induction evs1 with
  | nil => intro qs1 _ _ h1 h2; cases qs1 <;> simp [QuestionsMatch] at h1 ⊢; exact h2
  | cons e es ih =>
    intro qs1 evs2 qs2 h1 h2
    cases e <;> cases qs1 <;> simp [QuestionsMatch] at h1 ⊢
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ih _ _ _ h1.2.2.2.2.2 h2⟩

theorem questionsMatch_length (msg : Slice U8) :
    ∀ evsQ qs, QuestionsMatch msg evsQ qs → evsQ.length = qs.length := by
  intro evsQ; induction evsQ with
  | nil => intro qs hm; cases qs <;> simp [QuestionsMatch] at hm ⊢
  | cons e es ih =>
    intro qs hm
    cases e <;> cases qs <;> simp [QuestionsMatch] at hm
    exact congrArg Nat.succ (ih _ hm.2.2.2.2.2)

theorem firstOptRec_mem (msg : Slice U8) (evs : List dns_message.Event) (o : Dns.Opt)
    (h : FirstOptRec msg evs o) : ∃ rec, .Record .Additional rec ∈ evs ∧ OptRecMatches msg rec o := by
  obtain ⟨pre, rec, post, rfl, -, hm⟩ := h
  exact ⟨rec, by simp, hm⟩

/-- Question events are no OPT record. -/
theorem questionsMatch_notAdditionalOpt (msg : Slice U8) :
    ∀ evsQ qs, QuestionsMatch msg evsQ qs → ∀ e ∈ evsQ, NotAdditionalOpt e := by
  intro evsQ; induction evsQ with
  | nil => intro _ _ _ h; cases h
  | cons e es ih =>
    intro qs hm e' he'
    cases e with
    | Header _ | Record _ _ => cases qs <;> simp [QuestionsMatch] at hm
    | Question qev =>
      cases qs with
      | nil => simp [QuestionsMatch] at hm
      | cons q qs' =>
        simp only [QuestionsMatch] at hm
        rcases List.mem_cons.mp he' with rfl | hmem
        · trivial
        · exact ih _ hm.2.2.2.2.2 e' hmem

local instance : DecidableEq dns_message.Stage := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- From `DnsRData.Completed`, unpack the post-`next` state into `Ready` (or stopped). -/
theorem completed_to_next (msg : Slice U8) (m m' : RM) (ev : dns_message.Event)
    (tbl' : Dns.Table) (pos' : Usize) (c0 c1 c2 c3 : Nat) (optSeen : Bool)
    (hc0 : c0 < 2 ^ 16) (hc1 : c1 < 2 ^ 16) (hc2 : c2 < 2 ^ 16) (hc3 : c3 < 2 ^ 16)
    (hcs : m.counts.val = [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3])
    (h12 : 12 ≤ pos'.val) (hle : pos'.val ≤ msg.val.length)
    (_hmax : msg.val.length + 65600 ≤ Usize.max)
    (hrep' : DnsRData.TableRep m'.lengths tbl') (hprior' : DnsRData.Prior tbl' pos'.val)
    (hplaced' : Placed wire(msg.val) tbl' pos'.val)
    (hcomp : DnsRData.Completed { m with lengths := m'.lengths, offset := pos', opt_seen := optSeen } m' ev)
    (hsec_lt : m.section.val < 4)
    (hcnt_pos : (m.counts.val[m.section.val]!).val ≠ 0) :
    let m2 := { m' with out := none }
    let c0' := if m.section.val = 0 then c0 - 1 else c0
    let c1' := if m.section.val = 1 then c1 - 1 else c1
    let c2' := if m.section.val = 2 then c2 - 1 else c2
    let c3' := if m.section.val = 3 then c3 - 1 else c3
    let rem0 := (m.section.val ≤ 0 ∧ c0' ≠ 0) ∨ (m.section.val ≤ 1 ∧ c1' ≠ 0) ∨
      (m.section.val ≤ 2 ∧ c2' ≠ 0) ∨ (m.section.val ≤ 3 ∧ c3' ≠ 0)
    (dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next m' =
      ok (some (.Ok (if m'.stage = .Done then .Last ev else .More ev)), m2)) ∧
    (m'.stage = .Done ↔ ¬ rem0) ∧
    (m'.stage = .Done → m2.opt_seen = optSeen ∧ m2.have = 0#usize ∧ m2.offset = pos' ∧
      dns_message.ReadMessage.opt_present m2 = ok optSeen) ∧
    (m'.stage ≠ .Done →
      Ready msg m2 tbl' pos' m2.section.val c0' c1' c2' c3' optSeen ∧
      (m.section.val ≤ m2.section.val) ∧
      (∀ k, m.section.val ≤ k → k < m2.section.val →
        (if k = 0 then c0' else if k = 1 then c1' else if k = 2 then c2' else c3') = 0)) := by
  obtain ⟨z, s', hz, hcs', hsz, hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
  simp only at hz hcs' hsz hsec' hst' hl' ho' hsc' hhv' hopt' hout'
  have hnext0 := next_some m' _ hout'
  have hstage_iff : m'.stage = .Done ↔ 4 ≤ s'.val := by
    rw [hst']; by_cases h4 : 4 ≤ s'.val <;> simp [h4]
  have hnext : dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next m' =
      ok (some (.Ok (if m'.stage = .Done then .Last ev else .More ev)), { m' with out := none }) := by
    rw [hnext0]; by_cases h4 : 4 ≤ s'.val <;> simp [h4, hstage_iff]
  have hcs_new : m'.counts.val =
      [DnsRData.mkU16 (if m.section.val = 0 then c0 - 1 else c0),
       DnsRData.mkU16 (if m.section.val = 1 then c1 - 1 else c1),
       DnsRData.mkU16 (if m.section.val = 2 then c2 - 1 else c2),
       DnsRData.mkU16 (if m.section.val = 3 then c3 - 1 else c3)] := by
    rw [hcs', hcs]
    have hsec_cases : m.section.val = 0 ∨ m.section.val = 1 ∨ m.section.val = 2 ∨ m.section.val = 3 := by omega
    rcases hsec_cases with hs0 | hs1 | hs2 | hs3
    · rw [hs0] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c0 hc0] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c0 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c0 - 1) (by omega)])
      simp [hz_eq]
    · rw [hs1] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c1 hc1] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c1 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c1 - 1) (by omega)])
      simp [hz_eq]
    · rw [hs2] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c2 hc2] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c2 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c2 - 1) (by omega)])
      simp [hz_eq]
    · rw [hs3] at hz hcnt_pos ⊢; simp [hcs, mkU16_val c3 hc3] at hz hcnt_pos
      have hz_eq : z = DnsRData.mkU16 (c3 - 1) :=
        UScalar.eq_of_val_eq (by rw [hz, mkU16_val (c3 - 1) (by omega)])
      simp [hz_eq]
  have hge := DnsRData.nextSection_ge m'.counts m.section.val
  have hall0 := DnsRData.nextSection_zero_between m'.counts m.section.val
  have hnz_sec := DnsRData.nextSection_nz m'.counts m.section.val
  have hc0' : (if m.section.val = 0 then c0 - 1 else c0) < 2 ^ 16 := by split_ifs <;> omega
  have hc1' : (if m.section.val = 1 then c1 - 1 else c1) < 2 ^ 16 := by split_ifs <;> omega
  have hc2' : (if m.section.val = 2 then c2 - 1 else c2) < 2 ^ 16 := by split_ifs <;> omega
  have hc3' : (if m.section.val = 3 then c3 - 1 else c3) < 2 ^ 16 := by split_ifs <;> omega
  have hrem_iff : (m'.stage = .Done) ↔
      ¬ ((m.section.val ≤ 0 ∧ (if m.section.val = 0 then c0 - 1 else c0) ≠ 0) ∨
         (m.section.val ≤ 1 ∧ (if m.section.val = 1 then c1 - 1 else c1) ≠ 0) ∨
         (m.section.val ≤ 2 ∧ (if m.section.val = 2 then c2 - 1 else c2) ≠ 0) ∨
         (m.section.val ≤ 3 ∧ (if m.section.val = 3 then c3 - 1 else c3) ≠ 0)) := by
    rw [hstage_iff, hsz]
    constructor
    · intro h4
      rintro (⟨h0, hne⟩ | ⟨h1, hne⟩ | ⟨h2, hne⟩ | ⟨h3, hne⟩)
      · have := hall0 0 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc0'] at this; exact hne this
      · have := hall0 1 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc1'] at this; exact hne this
      · have := hall0 2 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc2'] at this; exact hne this
      · have := hall0 3 (by omega) (by omega); rw [hcs_new] at this
        have := congrArg UScalar.val this; simp [mkU16_val _ hc3'] at this; exact hne this
    · intro hnone
      by_contra hlt
      have hlt4 : DnsRData.nextSection m'.counts m.section.val < 4 := by omega
      have hnz := hnz_sec hlt4
      rw [hcs_new] at hnz
      have hcases : DnsRData.nextSection m'.counts m.section.val = 0 ∨
          DnsRData.nextSection m'.counts m.section.val = 1 ∨
          DnsRData.nextSection m'.counts m.section.val = 2 ∨
          DnsRData.nextSection m'.counts m.section.val = 3 := by omega
      apply hnone
      rcases hcases with heq | heq | heq | heq
      · rw [heq] at hnz hge; left; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
      · rw [heq] at hnz hge; right; left; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
      · rw [heq] at hnz hge; right; right; left; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
      · rw [heq] at hnz hge; right; right; right; refine ⟨by omega, fun h0 => hnz ?_⟩
        apply UScalar.eq_of_val_eq; simp [h0, mkU16_val 0 (by decide)]
  refine ⟨hnext, hrem_iff, ?_, ?_⟩
  · intro hdone
    refine ⟨hopt', hhv', ho', ?_⟩
    rw [opt_present_eq]; simp [hopt', hhv']
  · intro hndone
    have hlt4 : s'.val < 4 := by
      have : ¬ (4 ≤ s'.val) := fun h => hndone (hstage_iff.mpr h)
      omega
    have hsn : m'.stage = .Name := by rw [hst']; simp [show ¬ (4 ≤ s'.val) by omega]
    have hnz : (m'.counts.val[s'.val]!).val ≠ 0 := by
      have := hnz_sec (by rw [← hsz]; exact hlt4)
      rw [← hsz] at this
      intro h0; exact this (UScalar.eq_of_val_eq (by simpa using h0))
    refine ⟨⟨ho', h12, hle, hrep', hprior', hplaced', hcs_new, hc0', hc1', hc2', hc3',
      hopt', hhv', rfl, rfl, ?_⟩, by simp [hsec', hsz]; exact hge, ?_⟩
    · simp only [show m'.section.val ≠ 4 by rw [hsec']; omega, ↓reduceIte]
      exact ⟨by rw [hsec']; exact hlt4, hsn, by rw [hsec']; exact hnz, by rw [hsc']⟩
    · intro k hk1 hk2
      have h0 := hall0 k hk1 (by simp only [hsec', hsz] at hk2; exact hk2)
      rw [hcs_new] at h0
      have h0v := congrArg UScalar.val h0
      have hk_lt4 : k < 4 := by simp only [hsec'] at hk2; omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · simpa [mkU16_val _ hc0'] using h0v
      · simpa [mkU16_val _ hc1'] using h0v
      · simpa [mkU16_val _ hc2'] using h0v
      · simpa [mkU16_val _ hc3'] using h0v


namespace DnsMessageInternal

def parseStep (msg : Slice U8) (st : ParseState) (_ : Nat) : Result ParseState :=
  if st.2.2.2.2 then ok st
  else do
    let (t, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      st.2.1 (Slice.drop msg st.1)
    let pos1 := core.num.Usize.saturating_add st.1 t
    let (ev, p2) ←
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next p1
    match ev with
    | some (.Ok (.More e)) => ok (pos1, p2, st.2.2.1 ++ [e], none, false)
    | some (.Ok (.Last e)) => ok (pos1, p2, st.2.2.1 ++ [e], none, true)
    | some (.Err err) => ok (pos1, p2, st.2.2.1, some err, true)
    | none =>
      let (rEnd, p3) ←
        dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
      match rEnd with
      | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
      | .Err err => ok (pos1, p3, st.2.2.1, some err, true)

theorem fold_stopped (msg : Slice U8) : ∀ (l : List Nat) (st : ParseState),
    st.2.2.2.2 = true → List.foldlM (parseStep msg) st l = ok st := by
  intro l; induction l with
  | nil => intro st _; rfl
  | cons _ ls ih =>
    intro st hst
    rw [List.foldlM_cons, parseStep, ite_eq_left hst, bind_tc_ok]
    exact ih st hst

theorem fold_step_cons (msg : Slice U8) (x : Nat) (xs : List Nat) (st st1 : ParseState)
    (hstep : parseStep msg st x = ok st1) :
    List.foldlM (parseStep msg) st (x :: xs) = List.foldlM (parseStep msg) st1 xs := by
  rw [List.foldlM_cons, hstep, bind_tc_ok]


/-- Predicate matching the events emitted for records in section `sec` against `List Dns.AdditionalRecord`. -/
def RecordsMatch (msg : Slice U8) (sec : dns_message.Section) :
    List dns_message.Event → List Dns.AdditionalRecord → Prop
  | [], [] => True
  | .Record s rec :: evs, .rr r :: rs =>
      s = sec ∧ rec.kind ≠ 41#u16 ∧
      rec.kind.val = r.type.val ∧ rec.class.val = r.rclass.val ∧ rec.ttl.val = r.ttlRaw.val ∧
      Located msg rec r ∧
      RecordsMatch msg sec evs rs
  | .Record s rec :: evs, .opt o :: rs =>
      s = sec ∧ sec = .Additional ∧ rec.kind = 41#u16 ∧
      rec.class.val = o.udpPayloadSize.val ∧
      rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
      rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
      (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
      rec.ttl.val % 2 ^ 15 = o.z.val ∧
      Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options ∧
      RecordsMatch msg sec evs rs
  | _, _ => False



theorem recordsMatch_append (msg : Slice U8) (sec : dns_message.Section) : ∀ evs1 rs1 evs2 rs2,
    RecordsMatch msg sec evs1 rs1 → RecordsMatch msg sec evs2 rs2 →
    RecordsMatch msg sec (evs1 ++ evs2) (rs1 ++ rs2) := by
  intro evs1; induction evs1 with
  | nil => intro rs1 _ _ h1 h2; cases rs1 <;> simp [RecordsMatch] at h1 ⊢; exact h2
  | cons e es ih =>
    intro rs1 evs2 rs2 h1 h2
    cases e <;> cases rs1 <;> simp [RecordsMatch] at h1 ⊢
    rename_i s rec r rs
    cases r with
    | rr rr =>
      simp [RecordsMatch] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        ih _ _ _ h1.2.2.2.2.2.2 h2⟩
    | opt o =>
      simp [RecordsMatch] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, ih _ _ _ h1.2.2.2.2.2.2.2.2.2 h2⟩


theorem recordsMatch_all_rec (msg : Slice U8) (sec : dns_message.Section) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs →
      ∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False := by
  intro evsR; induction evsR with
  | nil => intro _ _ _ h; cases h
  | cons e es ih =>
    intro rs hm e' he'
    cases e with
    | Header _ | Question _ => cases rs <;> simp [RecordsMatch] at hm
    | Record s rec =>
      cases rs with
      | nil => simp [RecordsMatch] at hm
      | cons r' rs' =>
        rcases List.mem_cons.mp he' with rfl | hmem
        · trivial
        · cases r' <;> simp [RecordsMatch] at hm
          · exact ih _ hm.2.2.2.2.2.2 e' hmem
          · exact ih _ hm.2.2.2.2.2.2.2.2.2 e' hmem

theorem recordsMatch_length (msg : Slice U8) (sec : dns_message.Section) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs → evsR.length = rs.length := by
  intro evsR; induction evsR with
  | nil => intro rs hm; cases rs <;> simp [RecordsMatch] at hm ⊢
  | cons e es ih =>
    intro rs hm
    cases e with
    | Header _ | Question _ => cases rs <;> simp [RecordsMatch] at hm
    | Record s rec =>
      cases rs with
      | nil => simp [RecordsMatch] at hm
      | cons r' rs' =>
        cases r' <;> simp [RecordsMatch] at hm
        · exact congrArg Nat.succ (ih _ hm.2.2.2.2.2.2)
        · exact congrArg Nat.succ (ih _ hm.2.2.2.2.2.2.2.2.2)

/-- The events of records of the answer or authority section hold no OPT
record of the additional section. -/
theorem recordsMatch_notAdditionalOpt (msg : Slice U8) (sec : dns_message.Section)
    (hsec : sec ≠ .Additional) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs → ∀ e ∈ evsR, NotAdditionalOpt e := by
  intro evsR; induction evsR with
  | nil => intro _ _ _ h; cases h
  | cons e es ih =>
    intro rs hm e' he'
    cases e with
    | Header _ | Question _ => cases rs <;> simp [RecordsMatch] at hm
    | Record s rec =>
      cases rs with
      | nil => simp [RecordsMatch] at hm
      | cons r' rs' =>
        cases r' with
        | rr r =>
          simp only [RecordsMatch] at hm
          rcases List.mem_cons.mp he' with rfl | hmem
          · cases s <;> simp [NotAdditionalOpt, hm.2.1]
          · exact ih _ hm.2.2.2.2.2.2 e' hmem
        | opt o =>
          simp only [RecordsMatch] at hm
          exact absurd hm.2.1 hsec

/-- Question-section loop: runs `k` questions from `sec = 0`, matching `Dns.decodeQuestions`. -/
theorem questions_loop (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    ∀ (k : Nat) (l : List Nat) (pos : Usize) (m : RM) (tbl : Dns.Table) (evs : List dns_message.Event)
      (c1 c2 c3 : Nat),
      k < 2 ^ 16 → c1 < 2 ^ 16 → c2 < 2 ^ 16 → c3 < 2 ^ 16 →
      msg.val.length - pos.val + 1 ≤ l.length →
      (k > 0 → Ready msg m tbl pos 0 k c1 c2 c3 false) →
      match Dns.decodeQuestions wire(msg.val) k tbl pos.val with
      | .error _ =>
        k > 0 →
        ∃ posF pF evsF errF,
          List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
            ok (posF, pF, evs ++ evsF, some errF, true) ∧
          dns_message.ReadMessage.opt_present pF = ok false ∧
          (∀ e ∈ evsF, match e with
            | .Question q => q.name.wire.end.val + 4 ≤ msg.val.length | _ => False) ∧
          evsF.length < k
      | .ok (qs, e, tbl') =>
        (k = 0 → qs = [] ∧ e = pos.val ∧ tbl' = tbl) ∧
        (k > 0 →
          pos.val + 5 * k ≤ e ∧ e ≤ msg.val.length ∧
          ∃ lRem evsQ posE mE,
            evsQ.length = k ∧ QuestionsMatch msg evsQ qs ∧
            (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = pos.val) ∧
            posE.val = e ∧
            ((c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧
              List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                ok (posE, mE, evs ++ evsQ, none, true) ∧
              dns_message.ReadMessage.opt_present mE = ok false) ∨
             ((c1 > 0 ∨ c2 > 0 ∨ c3 > 0) ∧
              msg.val.length - e + 1 ≤ lRem.length ∧
              List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                List.foldlM (parseStep msg) (posE, mE, evs ++ evsQ, none, false) lRem ∧
              ∃ secNext, 1 ≤ secNext ∧ secNext ≤ 3 ∧
                (c1 > 0 → secNext = 1) ∧
                (c1 = 0 → c2 > 0 → secNext = 2) ∧
                (c1 = 0 → c2 = 0 → c3 > 0 → secNext = 3) ∧
                Ready msg mE tbl' posE secNext 0 c1 c2 c3 false))) := by
  intro k; induction k with
  | zero =>
    intro l pos m tbl evs c1 c2 c3 _ _ _ _ _ _
    simp [Dns.decodeQuestions, pure, Except.pure]
  | succ k ih =>
    intro l pos m tbl evs c1 c2 c3 hk hc1 hc2 hc3 hfuel hready_pos
    have hready := hready_pos (by omega)
    obtain ⟨hoff, h12, hle, hrep, hprior, hplaced, hcs, -, -, -, -, hopt, hhv, ho, hsec0, hstage⟩ := hready
    simp only [show (0 : Nat) ≠ 4 by decide, ↓reduceIte] at hstage
    obtain ⟨-, hstN, hcnt0, hscan⟩ := hstage
    have hsecU : m.section = 0#usize := UScalar.eq_of_val_eq hsec0
    have hcntU : m.counts.val[0]! ≠ 0#u16 := fun h => hcnt0 (by rw [h]; rfl)
    cases l with
    | nil => simp at hfuel
    | cons x ls =>
      obtain ⟨tq, m1, hrun, hstep⟩ := question_step msg m tbl hrep (by rw [hoff]; exact hprior)
        (by rw [hoff]; exact h12) (by rw [hoff]; exact hle) hmax hstN hsecU hcntU
        (by rw [hoff]; exact hscan) hhv hopt ho
      rw [hoff] at hrun hstep
      unfold Dns.decodeQuestions
      revert hstep
      cases hdq : Dns.decodeQuestion wire(msg.val) tbl pos.val with
      | error errQ =>
        rintro ⟨hopt1, hsec1, hfail⟩
        simp only [Bind.bind, Except.bind]
        intro _
        rcases hfail with ⟨err, hout1, hst1⟩ | ⟨hout1, hstage1, hoff1_ne0, hpos1_eq⟩
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tq, { m1 with out := none }, evs, some err, true) := by
            simp [parseStep, hrun, bind_tc_ok, next_some m1 (.Err err) hout1]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tq, { m1 with out := none }, [], err, by simp, ?_, (fun _ h => by cases h), by simp⟩
          rw [opt_present_eq]; simp [hopt1, hsec1]
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tq, { m1 with stage := .Done }, evs, some (.Shape .Cut), true) := by
            simp [parseStep, hrun, bind_tc_ok, next_none m1 hout1,
              end_cut m1 hoff1_ne0 (by rcases hstage1 with h | h <;> simp [h])]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tq, { m1 with stage := .Done }, [], .Shape .Cut, by simp, ?_, (fun _ h => by cases h), by simp⟩
          rw [opt_present_eq]; simp [hopt1, hsec1]
      | ok rq =>
        obtain ⟨q, e1, tbl1⟩ := rq
        rintro ⟨he1, he1_le, hrep1, hprior1, hopt1, hhv1, qev, hqk, hqc, hqs, hqe, hcomp⟩
        have hpos1_val : (core.num.Usize.saturating_add pos tq).val = e1 := by
          simp [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; omega
        have hpos1_eq : core.num.Usize.saturating_add pos tq = DnsRData.mkUsize e1 :=
          UScalar.eq_of_val_eq (by rw [hpos1_val, DnsRData.mkUsize_val _ (by omega)])
        have he1_ge : pos.val + 5 ≤ e1 := by
          unfold Dns.decodeQuestion at hdq; simp only [List.length_map] at hdq
          cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
          | error _ => rw [hdn] at hdq; simp [Bind.bind, Except.bind] at hdq
          | ok rdn =>
            obtain ⟨nN, eN, tblN⟩ := rdn
            rw [hdn] at hdq
            simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdq
            by_cases h4 : eN + 4 > msg.val.length
            · rw [ite_eq_left h4] at hdq; cases hdq
            · rw [ite_eq_right h4] at hdq; simp only [Except.ok.injEq, Prod.mk.injEq] at hdq
              obtain ⟨-, heq_e1, -⟩ := hdq
              obtain ⟨hlt_dn, -, -⟩ := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length pos.val h12 hprior nN eN tblN hdn
              omega
        have hfuel_ls : msg.val.length - e1 + 1 ≤ ls.length := by
          simp only [List.length_cons] at hfuel; omega
        obtain ⟨hnext, hdone_iff, hdone_props, hcont_props⟩ :=
          completed_to_next msg m m1 (.Question qev) tbl1 (DnsRData.mkUsize e1) (k + 1) c1 c2 c3 false
            hk hc1 hc2 hc3 hcs (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
            (by rw [DnsRData.mkUsize_val _ (by omega)]; exact he1_le) hmax hrep1
            (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hprior1)
            (by rw [DnsRData.mkUsize_val _ (by omega)]; exact decodeQuestion_placed hplaced hdq)
            (by simpa [hopt] using hcomp) (by omega) (by rw [hsec0]; exact hcnt0)
        simp only [hsec0, ↓reduceIte, Nat.add_sub_cancel, show (0 : Nat) ≠ 1 by decide,
          show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide] at hdone_iff hcont_props
        have hhead1 : ∀ (qev' : dns_message.Question) (rest tail : List dns_message.Event),
            dns_message.Event.Question qev :: tail = .Question qev' :: rest →
              qev'.name.wire.start.val = pos.val := by
          intro qev' rest tail h2
          simp only [List.cons.injEq, dns_message.Event.Question.injEq] at h2
          rw [← h2.1, hqs]
        have hqmatch1 : QuestionsMatch msg [.Question qev] [q] := by
          refine ⟨hqk, hqc, ?_, ?_, ⟨tbl, tbl1, hqs ▸ hplaced, ?_⟩, trivial⟩
          · rw [hqs]; omega
          · omega
          · rw [hqs, hqe]; exact hdq
        simp only [Bind.bind, Except.bind]
        cases hdqs : Dns.decodeQuestions wire(msg.val) k tbl1 e1 with
        | error errRest =>
          intro _
          have hk_pos : k > 0 := by
            cases k with
            | zero => simp [Dns.decodeQuestions, pure, Except.pure] at hdqs
            | succ _ => omega
          have hndone : m1.stage ≠ .Done := fun h => hdone_iff.mp h (Or.inl ⟨le_refl _, by omega⟩)
          have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, false) := by
            simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
          obtain ⟨hready1, -, hzeros⟩ := hcont_props hndone
          have hsec_next0 : ({ m1 with out := none } : RM).section.val = 0 := by
            by_contra hne0
            have hpos_s : 0 < ({ m1 with out := none } : RM).section.val := Nat.pos_of_ne_zero hne0
            have h0 := hzeros 0 (le_refl _) hpos_s
            simp at h0; omega
          rw [hsec_next0] at hready1
          have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1 (evs ++ [.Question qev])
            c1 c2 c3 (by omega) hc1 hc2 hc3 (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls)
            (fun _ => hready1)
          rw [DnsRData.mkUsize_val _ (by omega), hdqs] at hih
          obtain ⟨posF, pF, evsF, errF, hfoldF, hoptF, hevsF, hlenF⟩ := hih hk_pos
          refine ⟨posF, pF, .Question qev :: evsF, errF, ?_, hoptF, ?_, by simp; omega⟩
          · rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl
          · intro e he; rcases List.mem_cons.mp he with rfl | he'
            · dsimp only; omega
            · exact hevsF e he'
        | ok rqs =>
          obtain ⟨qs, eF, tblF⟩ := rqs
          simp only [pure, Except.pure]
          refine ⟨fun h => by omega, fun _ => ?_⟩
          cases k with
          | zero =>
            simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdqs
            obtain ⟨rfl, rfl, rfl⟩ := hdqs
            refine ⟨by omega, he1_le, ?_⟩
            by_cases hall0 : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
            · have hdone : m1.stage = .Done := hdone_iff.mpr (by omega)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, true) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hdone]
              refine ⟨ls, [.Question qev], DnsRData.mkUsize e1, { m1 with out := none },
                rfl, hqmatch1, fun qev' rest h => hhead1 qev' rest [] h,
                DnsRData.mkUsize_val _ (by omega), Or.inl ?_⟩
              refine ⟨hall0.1, hall0.2.1, hall0.2.2, ?_, (hdone_props hdone).2.2.2⟩
              rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
            · have hposC : c1 > 0 ∨ c2 > 0 ∨ c3 > 0 := by omega
              have hndone : m1.stage ≠ .Done := fun h => hdone_iff.mp h (by omega)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, false) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
              obtain ⟨hready1, -, hzeros⟩ := hcont_props hndone
              have hsec_pos : 1 ≤ m1.section.val := by
                by_contra h0
                have hs0' : m1.section.val = 0 := by omega
                have hst1 := hready1.next_stage
                rw [hs0'] at hst1; simp [hready1.counts_eq, mkU16_val 0 (by decide)] at hst1
              have hsec_le3 : m1.section.val ≤ 3 := by
                have hst1 := hready1.next_stage
                by_cases h4 : m1.section.val = 4
                · rw [h4] at hst1; simp at hst1; exact absurd hst1 hndone
                · simp [h4] at hst1; omega
              refine ⟨ls, [.Question qev], DnsRData.mkUsize e1, { m1 with out := none },
                rfl, hqmatch1, fun qev' rest h => hhead1 qev' rest [] h,
                DnsRData.mkUsize_val _ (by omega), Or.inr ⟨hposC, hfuel_ls,
                fold_step_cons msg x ls _ _ hstep0, m1.section.val, hsec_pos, hsec_le3, ?_, ?_, ?_, hready1⟩⟩
              · intro hc1p; by_contra hne1
                have hgt1 : 1 < ({ m1 with out := none } : RM).section.val := by simp; omega
                have := hzeros 1 (by omega) hgt1; simp at this; omega
              · intro hc10 hc2p
                have hne1 : m1.section.val ≠ 1 := by
                  intro h1; have hst1 := hready1.next_stage
                  rw [h1] at hst1; simp [hready1.counts_eq, hc10, mkU16_val 0 (by decide)] at hst1
                by_contra hne2
                have hgt2 : 2 < ({ m1 with out := none } : RM).section.val := by simp; omega
                have := hzeros 2 (by omega) hgt2; simp at this; omega
              · intro hc10 hc20 hc3p
                have hne1 : m1.section.val ≠ 1 := by
                  intro h1; have hst1 := hready1.next_stage
                  rw [h1] at hst1; simp [hready1.counts_eq, hc10, mkU16_val 0 (by decide)] at hst1
                have hne2 : m1.section.val ≠ 2 := by
                  intro h2; have hst1 := hready1.next_stage
                  rw [h2] at hst1; simp [hready1.counts_eq, hc20, mkU16_val 0 (by decide)] at hst1
                omega
          | succ k' =>
            have hndone : m1.stage ≠ .Done := fun h => hdone_iff.mp h (Or.inl ⟨le_refl _, by omega⟩)
            have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Question qev], none, false) := by
              simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
            obtain ⟨hready1, -, hzeros⟩ := hcont_props hndone
            have hsec_next0 : ({ m1 with out := none } : RM).section.val = 0 := by
              by_contra hne0
              have hpos_s : 0 < ({ m1 with out := none } : RM).section.val := Nat.pos_of_ne_zero hne0
              have := hzeros 0 (le_refl _) hpos_s; simp at this
            rw [hsec_next0] at hready1
            have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1 (evs ++ [.Question qev])
              c1 c2 c3 (by omega) hc1 hc2 hc3 (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls)
              (fun _ => hready1)
            rw [DnsRData.mkUsize_val _ (by omega), hdqs] at hih
            obtain ⟨heF_ge, heF_le, lRem, evsQ', posE, mE, hlenQ', hqm', -, hposE, hcases⟩ := hih.2 (by omega)
            refine ⟨by omega, heF_le, lRem, .Question qev :: evsQ', posE, mE, by simp [hlenQ'],
              questionsMatch_append msg [.Question qev] [q] evsQ' qs hqmatch1 hqm',
              fun qev' rest h => hhead1 qev' rest evsQ' h, hposE, ?_⟩
            rcases hcases with ⟨hc10, hc20, hc30, hfoldE, hoptE⟩ | ⟨hposC, hfl, hfoldE, secN, hs1, hs3, h1, h2, h3, hrN⟩
            · left; refine ⟨hc10, hc20, hc30, ?_, hoptE⟩
              rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl
            · right; refine ⟨hposC, hfl, ?_, secN, hs1, hs3, h1, h2, h3, hrN⟩
              rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl


end DnsMessageInternal

end DnsMessage
