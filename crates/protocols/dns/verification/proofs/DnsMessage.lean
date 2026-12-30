import DnsMessage.RecordSections

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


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

private def listNilMatch : List dns_message.Event → List Dns.Question → Prop
  | [], [] => True
  | _, _ => False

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


private theorem parseStep_eq : parseStep = DnsMessageInternal.parseStep := by
  funext msg st n
  unfold parseStep DnsMessageInternal.parseStep
  rfl

private theorem recordsMatch_eq : RecordsMatch = DnsMessageInternal.RecordsMatch := by
  funext msg sec evs rs
  induction evs generalizing rs with
  | nil => cases rs <;> rfl
  | cons e es ih =>
    cases e <;> cases rs <;> try rfl
    rename_i s rec r rs
    cases r <;> simp only [RecordsMatch, DnsMessageInternal.RecordsMatch, ih]

theorem fold_stopped (msg : Slice U8) : ∀ (l : List Nat) (st : ParseState),
    st.2.2.2.2 = true → List.foldlM (parseStep msg) st l = ok st := by
  rw [parseStep_eq]; exact DnsMessageInternal.fold_stopped msg

theorem fold_step_cons (msg : Slice U8) (x : Nat) (xs : List Nat) (st st1 : ParseState)
    (hstep : parseStep msg st x = ok st1) :
    List.foldlM (parseStep msg) st (x :: xs) = List.foldlM (parseStep msg) st1 xs := by
  rw [parseStep_eq] at hstep ⊢; exact DnsMessageInternal.fold_step_cons msg x xs st st1 hstep

theorem recordsMatch_length (msg : Slice U8) (sec : dns_message.Section) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs → evsR.length = rs.length := by
  rw [recordsMatch_eq]; exact DnsMessageInternal.recordsMatch_length msg sec

theorem recordsMatch_notAdditionalOpt (msg : Slice U8) (sec : dns_message.Section)
    (hsec : sec ≠ .Additional) :
    ∀ evsR rs, RecordsMatch msg sec evsR rs → ∀ e ∈ evsR, NotAdditionalOpt e := by
  rw [recordsMatch_eq]; exact DnsMessageInternal.recordsMatch_notAdditionalOpt msg sec hsec

/-! ## Master whole-message parsing theorem (`parse_message_full`) -/

/-- Master whole-message characterization of `Message::parser` + `ReadMessage::{run, next, end, opt_present}`
across ALL byte slices `msg` with `msg.val.length + 65600 ≤ Usize.max`. -/
theorem parse_message_full (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    ∃ p0 posF pF evs errOpt,
      dns_message.Message.parser = ok p0 ∧
      List.foldlM (parseStep msg) (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, errOpt, true) ∧
      -- (1) Exact `opt_present` equivalence against `Dns.optScan true` on 100% of inputs:
      dns_message.ReadMessage.opt_present pF =
        ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
      -- (2) Exact acceptance iff `Dns.decodeLenient` succeeds (with full field match):
      (match Dns.decodeLenient wire(msg.val) with
       | .ok m =>
         errOpt = none ∧ posF.val = msg.val.length ∧
         ∃ h evsQ evsAn evsNs evsAr,
           evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
           Dns.decodeHeader wire(msg.val) = m.header ∧
           QuestionsMatch msg evsQ m.question ∧
           (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
           RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
           RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
           RecordsMatch msg .Additional evsAr m.additional ∧
           Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
           Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
           Dns.optCount m.additional ≤ 1
       | .error _ =>
         errOpt.isSome = true ∨ posF.val ≠ msg.val.length ∨ evs = []) ∧
      -- (3) Questions match `Dns.receivedQuestions`:
      (12 ≤ msg.val.length →
        match Dns.receivedQuestions wire(msg.val) with
        | some qs =>
          ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧
            evsQ.length = qs.length ∧ QuestionsMatch msg evsQ qs ∧
            (∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12) ∧
            (∀ e ∈ rest, match e with | .Record _ _ => True | _ => False)
        | none =>
          errOpt.isSome = true ∧
          (∀ e ∈ evs, match e with | .Record _ _ => False | _ => True) ∧
          (∀ q, .Question q ∈ evs → q.name.wire.end.val + 4 ≤ msg.val.length) ∧
          ∃ h evsQ, evs = .Header h :: evsQ ∧ evsQ.length < Dns.be16 wire(msg.val) 4) ∧
      -- (4) Recovered OPT matches `Dns.recoveredOpt`, the first OPT event of the additional section:
      (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
        dns_message.ReadMessage.opt_present pF = ok true ∧
        FirstOptRec msg evs o) := by
  have hrange_cons : ∀ n, ∃ x xs, List.range (n + 1) = x :: xs ∧ xs.length = n := by
    intro n; cases h : List.range (n + 1) with
    | nil => have := congrArg List.length h; simp at this
    | cons x xs =>
      have := congrArg List.length h; simp at this
      exact ⟨x, xs, rfl, this.symm⟩
  -- Case A: Empty slice (`msg.val.length = 0`)
  by_cases h0 : msg.val.length = 0
  · obtain ⟨p0, hp0, hrun, hnext, hend, hopt⟩ := header_stage_empty msg h0
    obtain ⟨x, xs, hrg, -⟩ := hrange_cons (msg.val.length + 1)
    have hdrop0 : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
    have hsat0_0 : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have hstep0 : parseStep msg (0#usize, p0, [], none, false) x = ok (0#usize, p0, [], none, true) := by
      simp [parseStep, hdrop0, hrun, bind_tc_ok, hsat0_0, hnext, hend]
    refine ⟨p0, 0#usize, p0, [], none, hp0, by rw [hrg, fold_step_cons msg x xs _ _ hstep0, fold_stopped msg xs _ rfl],
      ?_, ?_, fun h12 => by omega, fun o ho => ?_⟩
    · simp [Dns.optScan, h0, hopt]
    · simp [Dns.decodeLenient, Dns.decodeWith, h0, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp [Dns.recoveredOpt, h0] at ho
  -- Case B: Short header (`1 ≤ msg.val.length < 12`)
  by_cases h12 : msg.val.length < 12
  · obtain ⟨p0, tf, p1, hp0, hrun, htfv, hnext, hend, hopt⟩ := header_stage_short msg (by omega) h12
    obtain ⟨x, xs, hrg, -⟩ := hrange_cons (msg.val.length + 1)
    have hdrop0 : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
    have hstep0 : parseStep msg (0#usize, p0, [], none, false) x =
        ok (core.num.Usize.saturating_add 0#usize tf, { p1 with stage := .Done }, [], some (.Shape .Cut), true) := by
      simp [parseStep, hdrop0, hrun, bind_tc_ok, hnext, hend]
    refine ⟨p0, core.num.Usize.saturating_add 0#usize tf, { p1 with stage := .Done }, [], some (.Shape .Cut), hp0,
      by rw [hrg, fold_step_cons msg x xs _ _ hstep0, fold_stopped msg xs _ rfl],
      ?_, ?_, fun h => by omega, fun o ho => ?_⟩
    · simp [Dns.optScan, h12, hopt]
    · simp [Dns.decodeLenient, Dns.decodeWith, h12, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp [Dns.recoveredOpt, h12] at ho
  -- Case C: Full header (`12 ≤ msg.val.length`)
  have h12le : 12 ≤ msg.val.length := by omega
  obtain ⟨p0, hp0, hdr, s', c, p1, hrunH, hdh, hid, hcs_map, hs'_adv,
    hoff1, hcs1, hsec1, hst1, hscan1, hhv1, hopt1, hrep1, hout1⟩ :=
    header_stage_full msg h12le (by omega)
  obtain ⟨xH, xsH, hrgH, hlenH⟩ := hrange_cons (msg.val.length + 1)
  have hdrop0 : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
  have hsat0_12 : core.num.Usize.saturating_add 0#usize 12#usize = 12#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
  let c0 := Dns.be16 wire(msg.val) 4
  let c1 := Dns.be16 wire(msg.val) 6
  let c2 := Dns.be16 wire(msg.val) 8
  let c3 := Dns.be16 wire(msg.val) 10
  have hc0_lt : c0 < 2 ^ 16 := be16_lt wire(msg.val) 4
  have hc1_lt : c1 < 2 ^ 16 := be16_lt wire(msg.val) 6
  have hc2_lt : c2 < 2 ^ 16 := be16_lt wire(msg.val) 8
  have hc3_lt : c3 < 2 ^ 16 := be16_lt wire(msg.val) 10
  have hcs1_eq : p1.counts.val =
      [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] := by
    rw [hcs1]
    have hmap := hcs_map
    simp only [List.map_cons, List.map_nil] at hmap
    cases hc_val : c.val with
    | nil => rw [hc_val] at hmap; simp at hmap
    | cons u0 r0 =>
      cases r0 with
      | nil => rw [hc_val] at hmap; simp at hmap
      | cons u1 r1 =>
        cases r1 with
        | nil => rw [hc_val] at hmap; simp at hmap
        | cons u2 r2 =>
          cases r2 with
          | nil => rw [hc_val] at hmap; simp at hmap
          | cons u3 r3 =>
            cases r3 with
            | cons _ _ => rw [hc_val] at hmap; simp at hmap
            | nil =>
              rw [hc_val] at hmap; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
              obtain ⟨hu0, hu1, hu2, hu3, -⟩ := hmap
              simp only [List.cons.injEq]
              exact ⟨UScalar.eq_of_val_eq (by rw [hu0, mkU16_val c0 hc0_lt]),
                UScalar.eq_of_val_eq (by rw [hu1, mkU16_val c1 hc1_lt]),
                UScalar.eq_of_val_eq (by rw [hu2, mkU16_val c2 hc2_lt]),
                UScalar.eq_of_val_eq (by rw [hu3, mkU16_val c3 hc3_lt]), trivial⟩
  have hc_val_eq : c.val =
      [DnsRData.mkU16 c0, DnsRData.mkU16 c1, DnsRData.mkU16 c2, DnsRData.mkU16 c3] := by
    rw [← hcs1]; exact hcs1_eq
  have hnextH := next_some p1 _ hout1
  -- Case C1: All four counts are 0 (`4 ≤ s'.val`)!
  by_cases hall0 : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  · obtain ⟨hc00, hc10, hc20, hc30⟩ := hall0
    have hs'_ge4 : 4 ≤ s'.val := by
      rw [hs'_adv]
      by_contra hlt4
      have hnz := DnsRData.nextSection_nz c 0 (by omega)
      rw [hc_val_eq] at hnz
      have : DnsRData.nextSection c 0 = 0 ∨ DnsRData.nextSection c 0 = 1 ∨
          DnsRData.nextSection c 0 = 2 ∨ DnsRData.nextSection c 0 = 3 := by omega
      rcases this with h | h | h | h
      · rw [h, hc00] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
      · rw [h, hc10] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
      · rw [h, hc20] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
      · rw [h, hc30] at hnz
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hnz
        exact hnz (by decide)
    have hstepH : parseStep msg (0#usize, p0, [], none, false) xH =
        ok (12#usize, { p1 with out := none }, [.Header hdr], none, true) := by
      simp [parseStep, hdrop0, hrunH, bind_tc_ok, hsat0_12, hnextH, hs'_ge4]
    refine ⟨p0, 12#usize, { p1 with out := none }, [.Header hdr], none, hp0,
      by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH, fold_stopped msg xsH _ rfl],
      ?_, ?_, ?_, ?_⟩
    · rw [opt_present_eq]; simp [hopt1, hhv1, Dns.optScan, show ¬ msg.val.length < 12 by omega,
        show Dns.be16 wire(msg.val) 4 = 0 from hc00, show Dns.be16 wire(msg.val) 6 = 0 from hc10,
        show Dns.be16 wire(msg.val) 8 = 0 from hc20, show Dns.be16 wire(msg.val) 10 = 0 from hc30,
        Dns.decodeQuestions, Dns.scanSection, pure, Except.pure]
    · unfold Dns.decodeLenient Dns.decodeWith
      simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = 0 from hc00, show Dns.be16 wire(msg.val) 6 = 0 from hc10,
        show Dns.be16 wire(msg.val) 8 = 0 from hc20, show Dns.be16 wire(msg.val) 10 = 0 from hc30,
        Dns.decodeQuestions, Dns.decodeRecords, Dns.plainRRs, Dns.optCount,
        List.filter_nil, List.length_nil, show ¬ (0 > 1) by decide,
        Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      by_cases h12eq : 12 = msg.val.length
      · rw [ite_eq_right (not_not.mpr h12eq)]
        exact ⟨by simp, by simp [h12eq], hdr, [], [], [], [], rfl, rfl, trivial, (fun _ _ h => by cases h), trivial, trivial, trivial, rfl, rfl, by simp [Dns.optCount]⟩
      · rw [ite_eq_left h12eq]
        right; left; exact h12eq
    · intro _
      simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = 0 from hc00,
        Dns.decodeQuestions, pure, Except.pure]
      exact ⟨hdr, [], [], rfl, rfl, trivial, (fun _ _ h => by cases h), fun _ h => by cases h⟩
    · intro o ho
      simp only [Dns.recoveredOpt, List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = 0 from hc00, show Dns.be16 wire(msg.val) 6 = 0 from hc10,
        show Dns.be16 wire(msg.val) 8 = 0 from hc20, show Dns.be16 wire(msg.val) 10 = 0 from hc30,
        Dns.decodeQuestions, Dns.decodeRecords, Dns.optScan, Dns.scanSection, pure, Except.pure] at ho
      cases ho
  -- Case C2: At least one count is non-zero (`s'.val < 4`)!
  · have hsome_pos : c0 > 0 ∨ c1 > 0 ∨ c2 > 0 ∨ c3 > 0 := by omega
    have hallz := DnsRData.nextSection_zero_between c 0
    have hlt4 : s'.val < 4 := by
      rw [hs'_adv]
      by_contra hge4
      rcases hsome_pos with hp | hp | hp | hp
      · have h0 := hallz 0 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c0 hc0_lt] at this; omega
      · have h0 := hallz 1 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c1 hc1_lt] at this; omega
      · have h0 := hallz 2 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c2 hc2_lt] at this; omega
      · have h0 := hallz 3 (by omega) (by omega); rw [hc_val_eq] at h0
        have := congrArg UScalar.val h0; simp [mkU16_val c3 hc3_lt] at this; omega
    have hnot4 : ¬ (4 ≤ s'.val) := by omega
    have hstepH : parseStep msg (0#usize, p0, [], none, false) xH =
        ok (12#usize, { p1 with out := none }, [.Header hdr], none, false) := by
      simp [parseStep, hdrop0, hrunH, bind_tc_ok, hsat0_12, hnextH, hnot4]
    have hnz_sec : (p1.counts.val[p1.section.val]!).val ≠ 0 := by
      have hnz := DnsRData.nextSection_nz c 0 (by rw [← hs'_adv]; exact hlt4)
      rw [hcs1, hsec1, hs'_adv]
      intro h0; exact hnz (UScalar.eq_of_val_eq (by simpa using h0))
    have hreadyH : Ready msg { p1 with out := none } [] 12#usize p1.section.val c0 c1 c2 c3 false := by
      refine ⟨hoff1, by decide, h12le, hrep1, (fun _ h => by cases h), placed_nil _, hcs1_eq,
        hc0_lt, hc1_lt, hc2_lt, hc3_lt, hopt1, hhv1, rfl, rfl, ?_⟩
      simp only [show p1.section.val ≠ 4 by rw [hsec1]; omega, ↓reduceIte]
      exact ⟨by rw [hsec1]; exact hlt4, by rw [hst1]; simp [hnot4], hnz_sec, hscan1⟩
    have hrun_sections := DnsMessageInternal.parse_record_sections msg hmax h12 hdr
    dsimp only at hrun_sections
    rw [← parseStep_eq, ← recordsMatch_eq] at hrun_sections
    -- Dispatch Question section (`c0 = 0` vs `c0 > 0`)!
    by_cases hc00 : c0 = 0
    · have hposR : c1 > 0 ∨ c2 > 0 ∨ c3 > 0 := by omega
      have hsec_pos : 1 ≤ p1.section.val := by
        by_contra h0
        have hs0' : p1.section.val = 0 := by omega
        have hnz := hnz_sec
        rw [hcs1_eq, hs0'] at hnz; simp [hc00, mkU16_val 0 (by decide)] at hnz
      have hsec_le3 : p1.section.val ≤ 3 := by rw [hsec1]; omega
      have h1S : c1 > 0 → p1.section.val = 1 := by
        intro hc1p; by_contra hne1
        have h0 := hallz 1 (by omega) (by rw [← hs'_adv, ← hsec1]; omega)
        rw [hc_val_eq] at h0; have := congrArg UScalar.val h0; simp [mkU16_val c1 hc1_lt] at this; omega
      have h2S : c1 = 0 → c2 > 0 → p1.section.val = 2 := by
        intro hc10 hc2p
        have hne1 : p1.section.val ≠ 1 := by
          intro h1; have hnz := hnz_sec
          rw [hcs1_eq, h1] at hnz; simp [hc10, mkU16_val 0 (by decide)] at hnz
        by_contra hne2
        have h0 := hallz 2 (by omega) (by rw [← hs'_adv, ← hsec1]; omega)
        rw [hc_val_eq] at h0; have := congrArg UScalar.val h0; simp [mkU16_val c2 hc2_lt] at this; omega
      have h3S : c1 = 0 → c2 = 0 → c3 > 0 → p1.section.val = 3 := by
        intro hc10 hc20 _
        have hne1 : p1.section.val ≠ 1 := by
          intro h1; have hnz := hnz_sec
          rw [hcs1_eq, h1] at hnz; simp [hc10, mkU16_val 0 (by decide)] at hnz
        have hne2 : p1.section.val ≠ 2 := by
          intro h2; have hnz := hnz_sec
          rw [hcs1_eq, h2] at hnz; simp [hc20, mkU16_val 0 (by decide)] at hnz
        omega
      have hready0 : Ready msg { p1 with out := none } [] 12#usize p1.section.val 0 c1 c2 c3 false := by
        simpa [hc00] using hreadyH
      obtain ⟨posF, pF, evsR, errOpt, hfoldR, hallR, hoptR, hdecR, hrecR⟩ :=
        hrun_sections xsH 12#usize { p1 with out := none } [] [] [] p1.section.val hposR hsec_pos hsec_le3
          h1S h2S h3S (by rw [hlenH]; omega)
          (by simp [show Dns.be16 wire(msg.val) 4 = 0 from hc00, Dns.decodeQuestions, pure, Except.pure])
          rfl trivial hready0
      refine ⟨p0, posF, pF, .Header hdr :: evsR, errOpt, hp0,
        by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH]; simpa using hfoldR, hoptR, ?_, ?_, ?_⟩
      · cases hd : Dns.decodeLenient wire(msg.val) with
        | error _ =>
          rw [hd] at hdecR
          rcases hdecR with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        | ok m =>
          rw [hd] at hdecR
          obtain ⟨he, hp, evsAn, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdecR
          have hm_q : m.question = [] ∧ Dns.decodeHeader wire(msg.val) = m.header := by
            unfold Dns.decodeLenient Dns.decodeWith at hd
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, hc00, Dns.decodeQuestions,
              Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
            cases han : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 6) [] 12 <;>
              rw [han] at hd <;> simp at hd
            cases hpan : Dns.plainRRs _ <;> rw [hpan] at hd <;> simp at hd
            cases hns : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 8) _ _ <;>
              rw [hns] at hd <;> simp at hd
            cases hpns : Dns.plainRRs _ <;> rw [hpns] at hd <;> simp at hd
            cases har : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 10) _ _ with
            | error _ => rw [har] at hd; simp at hd
            | ok ar =>
              rw [har] at hd; simp at hd
              by_cases hoc : 1 < Dns.optCount ar.1
              · rw [ite_eq_left hoc] at hd; cases hd
              rw [ite_eq_right hoc] at hd
              by_cases htr : ar.2.1 = msg.val.length
              · rw [ite_eq_left htr] at hd; simp only [Except.ok.injEq] at hd; cases hd; exact ⟨rfl, rfl⟩
              rw [ite_eq_right htr] at hd; cases hd
          exact ⟨he, hp, hdr, [], evsAn, evsNs, evsAr, by simpa using hevs, hm_q.2,
            by rw [hm_q.1]; trivial, (fun _ _ h => by cases h), h1, h2, h3, h4, h5, h6⟩
      · intro _
        simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hc00,
          Dns.decodeQuestions, pure, Except.pure]
        exact ⟨hdr, [], evsR, rfl, rfl, trivial, (fun _ _ h => by cases h), hallR⟩
      · intro o ho
        obtain ⟨hoptT, hfirst⟩ := hrecR o ho
        exact ⟨hoptT, firstOptRec_cons msg _ evsR o trivial hfirst⟩
    · have hc0p : c0 > 0 := by omega
      have hsec0 : p1.section.val = 0 := by
        by_contra hne0
        have h0 := hallz 0 (le_refl _) (by rw [← hs'_adv, ← hsec1]; omega)
        rw [hc_val_eq] at h0; have := congrArg UScalar.val h0; simp [mkU16_val c0 hc0_lt] at this; omega
      have hready0 : Ready msg { p1 with out := none } [] 12#usize 0 c0 c1 c2 c3 false := by
        simpa [hsec0] using hreadyH
      have hqloop := DnsMessageInternal.questions_loop msg hmax c0 xsH 12#usize { p1 with out := none } [] [.Header hdr]
        c1 c2 c3 hc0_lt hc1_lt hc2_lt hc3_lt (by rw [hlenH]; omega) (fun _ => hready0)
      rw [← parseStep_eq] at hqloop
      cases hdq : Dns.decodeQuestions wire(msg.val) c0 [] 12 with
      | error errQ =>
        rw [show (12#usize : Usize).val = 12 from rfl, hdq] at hqloop
        obtain ⟨posF, pF, evsF, errF, hfoldF, hoptF, hallQ, hlenF⟩ := hqloop hc0p
        refine ⟨p0, posF, pF, .Header hdr :: evsF, some errF, hp0,
          by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH]; simpa using hfoldF, ?_, ?_, ?_, ?_⟩
        · unfold Dns.optScan
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
          simpa using hoptF
        · unfold Dns.decodeLenient Dns.decodeWith
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq, Bind.bind, Except.bind]
          left; rfl
        · intro _
          simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
          refine ⟨rfl, fun e he => ?_, fun q hq => hallQ _ (by simpa using hq), hdr, evsF, rfl, hlenF⟩
          rcases List.mem_cons.mp he with rfl | hm
          · trivial
          · have hq := hallQ e hm; cases e <;> simp at hq ⊢
        · intro o ho
          unfold Dns.recoveredOpt at ho
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq] at ho
          cases ho
      | ok rq =>
        obtain ⟨qs, eQ, tblQ⟩ := rq
        rw [show (12#usize : Usize).val = 12 from rfl, hdq] at hqloop
        obtain ⟨heQ_ge, heQ_le, lRem, evsQ, posE, mE, hlenQ, hqm, hhead, hposE, hcases⟩ := hqloop.2 hc0p
        rcases hcases with ⟨hc10, hc20, hc30, hfoldE, hoptE⟩ | ⟨hposR, hfuelR, hfoldE, secNext, hs1N, hs3N, h1N, h2N, h3N, hreadyN⟩
        · refine ⟨p0, posE, mE, .Header hdr :: evsQ, none, hp0,
            by rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH]; simpa using hfoldE, ?_, ?_, ?_, ?_⟩
          · unfold Dns.optScan
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdq, hc10, hc20, hc30, Dns.scanSection]
            simpa using hoptE
          · unfold Dns.decodeLenient Dns.decodeWith
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdq, hc10, hc20, hc30, Dns.decodeRecords, Dns.plainRRs, Dns.optCount, List.filter_nil,
              List.length_nil, show ¬ (0 > 1) by decide, Bind.bind, Except.bind, pure, Except.pure,
              throw, throwThe, MonadExceptOf.throw]
            by_cases htr : eQ = msg.val.length
            · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
              exact ⟨by simp, by rw [hposE, htr], hdr, evsQ, [], [], [], by simp, by simp, hqm, hhead, trivial, trivial, trivial, rfl, rfl, by decide⟩
            · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
              right; left; rw [hposE]; exact htr
          · intro _
            simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
            exact ⟨hdr, evsQ, [], by simp, by rw [questionsMatch_length msg evsQ qs hqm], hqm, hhead, fun _ h => by cases h⟩
          · intro o ho
            unfold Dns.recoveredOpt at ho
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdq, hc10, hc20, hc30, Dns.decodeRecords, Dns.recoverAdditionalOpt, pure, Except.pure] at ho
            simp at ho
        · obtain ⟨posF, pF, evsR, errOpt, hfoldR, hallR, hoptR, hdecR, hrecR⟩ :=
            hrun_sections lRem posE mE tblQ evsQ qs secNext hposR hs1N hs3N h1N h2N h3N
              (by rw [hposE]; exact hfuelR) (by rw [hposE]; exact hdq)
              (questionsMatch_length msg evsQ qs hqm) hqm hreadyN
          refine ⟨p0, posF, pF, .Header hdr :: (evsQ ++ evsR), errOpt, hp0, ?_, hoptR, ?_, ?_, ?_⟩
          · rw [hrgH, fold_step_cons msg xH xsH _ _ hstepH, hfoldE]; simpa using hfoldR
          · cases hd : Dns.decodeLenient wire(msg.val) with
            | error _ =>
              rw [hd] at hdecR
              rcases hdecR with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            | ok m =>
              rw [hd] at hdecR
              obtain ⟨he, hp, evsAn, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdecR
              have hm_q : m.question = qs ∧ Dns.decodeHeader wire(msg.val) = m.header := by
                unfold Dns.decodeLenient Dns.decodeWith at hd
                simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                  show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq,
                  Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
                cases han : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 6) tblQ eQ <;>
                  rw [han] at hd <;> simp at hd
                cases hpan : Dns.plainRRs _ <;> rw [hpan] at hd <;> simp at hd
                cases hns : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 8) _ _ <;>
                  rw [hns] at hd <;> simp at hd
                cases hpns : Dns.plainRRs _ <;> rw [hpns] at hd <;> simp at hd
                cases har : Dns.decodeRecords wire(msg.val) true (Dns.be16 wire(msg.val) 10) _ _ with
                | error _ => rw [har] at hd; simp at hd
                | ok ar =>
                  rw [har] at hd; simp at hd
                  by_cases hoc : 1 < Dns.optCount ar.1
                  · rw [ite_eq_left hoc] at hd; cases hd
                  rw [ite_eq_right hoc] at hd
                  by_cases htr : ar.2.1 = msg.val.length
                  · rw [ite_eq_left htr] at hd; simp only [Except.ok.injEq] at hd; cases hd; exact ⟨rfl, rfl⟩
                  rw [ite_eq_right htr] at hd; cases hd
              exact ⟨he, hp, hdr, evsQ, evsAn, evsNs, evsAr, by rw [hevs]; simp [List.append_assoc],
                hm_q.2, by rw [hm_q.1]; exact hqm, hhead, h1, h2, h3, h4, h5, h6⟩
          · intro _
            simp only [Dns.receivedQuestions, show Dns.be16 wire(msg.val) 4 = c0 from rfl, hdq]
            exact ⟨hdr, evsQ, evsR, rfl, questionsMatch_length msg evsQ qs hqm, hqm, hhead, hallR⟩
          · intro o ho
            obtain ⟨hoptT, hfirst⟩ := hrecR o ho
            exact ⟨hoptT, firstOptRec_cons msg _ _ o trivial
              (firstOptRec_append msg evsQ evsR o (questionsMatch_notAdditionalOpt msg evsQ qs hqm) hfirst)⟩

/-! ## Self-contained RFC acceptance theorem (`read_message_rfc`) -/

/-- Whole-message RFC acceptance theorem for `Message::parser` and `ReadMessage`
(`run`, `next`, `end`, `opt_present`). Its statement uses only Lean core, Aeneas,
`FictionetProtoDns`, and `DnsProtoSpec` (zero local helper definitions). -/
theorem read_message_rfc (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    ∃ (p0 : dns_message.ReadMessage) (posF : Usize) (pF : dns_message.ReadMessage)
      (evs : List dns_message.Event) (errOpt : Option dns_message.Error),
      dns_message.Message.parser = ok p0 ∧
      List.foldlM
        (fun (st : Usize × dns_message.ReadMessage × List dns_message.Event ×
              Option dns_message.Error × Bool) (_ : Nat) =>
          if st.2.2.2.2 then ok st
          else do
            let (n, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
              st.2.1 (Slice.drop msg st.1)
            let pos1 := core.num.Usize.saturating_add st.1 n
            let (out, p2) ←
              dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next p1
            match out with
            | some (.Ok (.More ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, false)
            | some (.Ok (.Last ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, true)
            | some (.Err e) =>
              ok (pos1, p2, st.2.2.1, some e, true)
            | none =>
              let (e, p3) ←
                dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
              match e with
              | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
              | .Err err => ok (pos1, p3, st.2.2.1, some err, true))
        (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, errOpt, true) ∧
      dns_message.ReadMessage.opt_present pF =
        ok (decide ((Dns.optScan true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val)).count > 0)) ∧
      Dns.ReceiverDecompressionRecommended true ∧
      (∃ res, Dns.ReceiverDecodes true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) res ∧
        res = Dns.decodeLenient (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) ∧
        match res with
        | .ok m =>
          errOpt = none ∧ posF.val = msg.val.length ∧
          ∃ h evsQ evsAn evsNs evsAr,
            evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
            Dns.decodeHeader (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) = m.header ∧
            evsQ.length = m.question.length ∧
            evsAn.length = m.answer.length ∧
            evsNs.length = m.authority.length ∧
            evsAr.length = m.additional.length ∧
            Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
            Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
            Dns.optCount m.additional ≤ 1
        | .error _ =>
          errOpt.isSome = true ∨ posF.val ≠ msg.val.length ∨ evs = []) ∧
      (Dns.Valid (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) →
        errOpt = none ∧ posF.val = msg.val.length ∧
        ∃ m, Dns.decode (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) = .ok m ∧
          ∀ r ∈ m.records, r.RDataValid) ∧
      (12 ≤ msg.val.length →
        match Dns.receivedQuestions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) with
        | some qs =>
          ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧ evsQ.length = qs.length ∧
            ∀ e ∈ rest, match e with | .Record _ _ => True | _ => False
        | none =>
          errOpt.isSome = true ∧
          ∀ e ∈ evs, match e with | .Record _ _ => False | _ => True) ∧
      (∀ o, Dns.recoveredOpt true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val) = some o →
        dns_message.ReadMessage.opt_present pF = ok true ∧
        ∃ rec, .Record .Additional rec ∈ evs ∧
          rec.kind = 41#u16 ∧
          rec.class.val = o.udpPayloadSize.val ∧
          rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
          rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
          (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
          rec.ttl.val % 2 ^ 15 = o.z.val ∧
          Dns.decodeOptions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val)
            rec.data.end.val rec.data.start.val = .ok o.options) := by
  obtain ⟨p0, posF, pF, evs, errOpt, hp0, hfold, hopt, hdec, hqs, hrec⟩ :=
    parse_message_full msg hmax
  refine ⟨p0, posF, pF, evs, errOpt, hp0, hfold, hopt, rfl,
    ⟨Dns.decodeLenient wire(msg.val), rfl, rfl, ?_⟩, ?_, ?_,
    fun o ho => ⟨(hrec o ho).1, firstOptRec_mem msg evs o (hrec o ho).2⟩⟩
  · cases hd : Dns.decodeLenient wire(msg.val) with
    | error _ => rw [hd] at hdec; exact hdec
    | ok m =>
      rw [hd] at hdec
      obtain ⟨he, hp, h, evsQ, evsAn, evsNs, evsAr, hevs, hdh, hqm, -, hrmAn, hrmNs, hrmAr, hpan, hpns, hoc⟩ := hdec
      refine ⟨he, hp, h, evsQ, evsAn, evsNs, evsAr, hevs, hdh,
        questionsMatch_length msg evsQ m.question hqm, ?_, ?_,
        recordsMatch_length msg .Additional evsAr m.additional hrmAr, hpan, hpns, hoc⟩
      · simpa using recordsMatch_length msg .Answer evsAn (m.answer.map .rr) hrmAn
      · simpa using recordsMatch_length msg .Authority evsNs (m.authority.map .rr) hrmNs
  · rintro ⟨m, hm⟩
    have hlen := Dns.Profiles.decodeLenient_of_decode hm
    rw [hlen] at hdec
    exact ⟨hdec.1, hdec.2.1, m, hm, decode_rr_rdataValid wire(msg.val) m hm⟩
  · intro h12
    have h := hqs h12
    cases hq : Dns.receivedQuestions wire(msg.val) with
    | none => rw [hq] at h; exact ⟨h.1, h.2.1⟩
    | some qs =>
      rw [hq] at h
      obtain ⟨h', evsQ, rest, hevs, hlen, -, -, hrest⟩ := h
      exact ⟨h', evsQ, rest, hevs, hlen, hrest⟩

end DnsMessage

