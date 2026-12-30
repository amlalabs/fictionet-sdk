import DnsMessage.QuestionLoop

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


namespace DnsMessageInternal

/-- Record-section loop for sections `sec ∈ {1, 2, 3}` (Answer, Authority, Additional). -/
theorem records_loop (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) (sec : Nat)
    (hs1 : 1 ≤ sec) (hs3 : sec ≤ 3) :
    ∀ (k : Nat) (l : List Nat) (pos : Usize) (m : RM) (tbl : Dns.Table)
      (evs : List dns_message.Event) (c1 c2 c3 : Nat) (optSeen : Bool),
      k < 2 ^ 16 → c1 < 2 ^ 16 → c2 < 2 ^ 16 → c3 < 2 ^ 16 →
      (if sec = 1 then c1 else if sec = 2 then c2 else c3) = k →
      (sec > 1 → c1 = 0) → (sec > 2 → c2 = 0) →
      (sec < 3 → optSeen = false) →
      msg.val.length - pos.val + 1 ≤ l.length →
      (k > 0 → Ready msg m tbl pos sec 0 c1 c2 c3 optSeen) →
      let sc := Dns.scanSection wire(msg.val) true (sec == 3) k tbl pos.val
      (k > 0 →
        match Dns.decodeRecords wire(msg.val) true k tbl pos.val with
        | .ok (rs, e, tbl') =>
          if (sec < 3 ∧ Dns.optCount rs > 0) ∨
             (sec = 3 ∧ (if optSeen then 1 else 0) + Dns.optCount rs > 1) then
            ∃ posF pF evsR errF,
              List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                ok (posF, pF, evs ++ evsR, some errF, true) ∧
              dns_message.ReadMessage.opt_present pF = ok true ∧
              (∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False)
          else
            e ≤ msg.val.length ∧
            let optSeen' := optSeen || decide (Dns.optCount rs > 0)
            ∃ lRem evsR posE mE,
              RecordsMatch msg (DnsRData.secOf sec) evsR rs ∧
              posE.val = e ∧
              (sec = 3 → optSeen = false → ∀ o,
                Dns.recoverAdditionalOpt wire(msg.val) true k tbl pos.val = some o →
                FirstOptRec msg evsR o) ∧
              (((sec = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (sec = 2 ∧ c3 = 0) ∨ sec = 3) ∧
                List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                  ok (posE, mE, evs ++ evsR, none, true) ∧
                dns_message.ReadMessage.opt_present mE = ok optSeen' ∨
               (((sec = 1 ∧ (c2 > 0 ∨ c3 > 0)) ∨ (sec = 2 ∧ c3 > 0)) ∧
                msg.val.length - e + 1 ≤ lRem.length ∧
                List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
                  List.foldlM (parseStep msg) (posE, mE, evs ++ evsR, none, false) lRem ∧
                ∃ secNext, sec < secNext ∧ secNext ≤ 3 ∧
                  (sec = 1 → c2 > 0 → secNext = 2) ∧
                  (sec = 1 → c2 = 0 → c3 > 0 → secNext = 3) ∧
                  (sec = 2 → c3 > 0 → secNext = 3) ∧
                  Ready msg mE tbl' posE secNext 0 0 (if sec = 1 then c2 else 0) c3 optSeen'))
        | .error _ =>
          ∃ posF pF evsR errF,
            List.foldlM (parseStep msg) (pos, m, evs, none, false) l =
              ok (posF, pF, evs ++ evsR, some errF, true) ∧
            dns_message.ReadMessage.opt_present pF = ok (optSeen || decide (sc.1 > 0)) ∧
            (sec = 3 → optSeen = false → sc.1 = 1 → ∀ o,
              Dns.recoverAdditionalOpt wire(msg.val) true k tbl pos.val = some o →
              FirstOptRec msg evsR o) ∧
            (∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False)) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro l pos m tbl evs c1 c2 c3 optSeen hk hc1 hc2 hc3 hsec_k hc10 hc20 hopt_lt hfuel hready_pos sc _
    have hready := hready_pos (by omega)
    obtain ⟨hoff, h12, hle, hrep, hprior, hplaced, hcs, -, -, -, -, hopt, hhv, ho, hsec_eq, hstage⟩ := hready
    simp only [show sec ≠ 4 by omega, ↓reduceIte] at hstage
    obtain ⟨-, hstN, hcnt_nz, hscan⟩ := hstage
    have hcntU : m.counts.val[m.section.val]! ≠ 0#u16 := fun h => by
      rw [hsec_eq] at h; exact hcnt_nz (by rw [h]; rfl)
    cases l with
    | nil => simp at hfuel
    | cons x ls =>
      obtain ⟨tr, m1, hrun, hstep⟩ := record_step msg m tbl hrep (by rw [hoff]; exact hprior)
        (by rw [hoff]; exact hplaced)
        (by rw [hoff]; exact h12) (by rw [hoff]; exact hle) hmax hstN
        (by rw [hsec_eq]; exact hs1) (by rw [hsec_eq]; exact hs3) hcntU
        (by rw [hoff]; exact hscan) hhv ho
      rw [hoff] at hrun hstep
      simp only [Dns.decodeRecords, Dns.scanSection, Dns.recoverAdditionalOpt, Bind.bind, Except.bind]
      revert hstep
      cases hdr : Dns.decodeRecord wire(msg.val) true tbl pos.val with
      | error errR =>
        rintro ⟨hfail, hoptP⟩
        dsimp only [sc]
        simp only [Dns.scanSection, hdr]
        have hoptP_eq :
            (m1.opt_seen ||
              (m1.section != 0#usize && decide (2 ≤ m1.have.val) &&
                decide (m1.fixed.val[0]! = 0#u8) && decide (m1.fixed.val[1]! = 41#u8))) =
            (optSeen || decide ((if errR.isOptProblem ||
              match Dns.decodeName wire(msg.val) tbl (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val).length pos.val with
              | .ok (_, e, _) => decide (e + 2 ≤ (List.map (fun b : U8 => UInt8.ofBitVec b.bv) msg.val).length) &&
                  (Dns.be16 wire(msg.val) e == Dns.RRType.opt)
              | .error _ => false then (1 : Nat) else 0) > 0)) := by
          have h1 := hoptP
          rw [opt_present_eq] at h1
          simp only [ok.injEq] at h1
          rw [h1, hopt, List.length_map]
          cases optSeen <;> cases errR.isOptProblem
          · cases Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
            | error _ => rfl
            | ok v =>
              by_cases ha : v.2.1 + 2 ≤ msg.val.length <;>
                by_cases hb : Dns.be16 wire(msg.val) v.2.1 = 41 <;>
                simp [ha, hb, Dns.RRType.opt]
          · simp
          · simp
          · simp
        rcases hfail with ⟨err', hout1, hst1⟩ | ⟨hout1, hst1, hoff1_ne0, hpos1⟩
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tr, { m1 with out := none }, evs, some err', true) := by
            simp [parseStep, hrun, bind_tc_ok, next_some m1 (.Err err') hout1]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tr, { m1 with out := none }, [], err', by simp, ?_, (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
          rw [opt_present_eq]; exact congrArg ok hoptP_eq
        · have hstep0 : parseStep msg (pos, m, evs, none, false) x =
              ok (core.num.Usize.saturating_add pos tr, { m1 with stage := .Done }, evs, some (.Shape .Cut), true) := by
            simp [parseStep, hrun, bind_tc_ok, next_none m1 hout1,
              end_cut m1 hoff1_ne0 (by rcases hst1 with h | h | h <;> simp [h])]
          rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
          refine ⟨core.num.Usize.saturating_add pos tr, { m1 with stage := .Done }, [], .Shape .Cut, by simp, ?_, (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
          rw [opt_present_eq]; exact congrArg ok hoptP_eq
      | ok rrec =>
        obtain ⟨rec1, e1, tbl1⟩ := rrec
        cases rec1 with
        | opt o =>
          rintro ⟨hout_add, hmult, hok_opt⟩
          dsimp only [sc]
          simp only [Dns.scanSection, hdr]
          have hbad_cond : ∀ (rs2 : List Dns.AdditionalRecord),
              (sec < 3 ∨ optSeen = true) →
              (sec < 3 ∧ Dns.optCount (.opt o :: rs2) > 0) ∨
              (sec = 3 ∧ (if optSeen then 1 else 0) + Dns.optCount (.opt o :: rs2) > 1) := by
            intro rs2 hbad
            simp only [Dns.optCount, List.filter_cons, ↓reduceIte, List.length_cons]
            rcases hbad with hlt | ht
            · left; exact ⟨hlt, by omega⟩
            · by_cases hs3e : sec = 3
              · right; exact ⟨hs3e, by simp [ht]⟩
              · left; exact ⟨by omega, by omega⟩
          -- Check if `sec ≠ 3` or `optSeen = true`: immediate OPT fault, `opt_present = ok true`!
          by_cases hbad : sec < 3 ∨ optSeen = true
          · obtain ⟨err', hout1, hst1, hopt1⟩ :
                ∃ err', m1.out = some (.Err err') ∧ m1.stage = .Done ∧
                  dns_message.ReadMessage.opt_present m1 = ok true := by
              rcases hbad with hlt | ht
              · exact hout_add (by rw [hsec_eq]; omega)
              · by_cases hs3e : sec = 3
                · exact hmult (by rw [hsec_eq, hs3e]) (by rw [hopt, ht])
                · exact hout_add (by rw [hsec_eq]; omega)
            have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                ok (core.num.Usize.saturating_add pos tr, { m1 with out := none }, evs, some err', true) := by
              simp [parseStep, hrun, bind_tc_ok, next_some m1 (.Err err') hout1]
            have hoptT : dns_message.ReadMessage.opt_present { m1 with out := none } = ok true := by
              rw [opt_present_eq]; rw [opt_present_eq] at hopt1; exact hopt1
            cases hdrest : Dns.decodeRecords wire(msg.val) true k tbl1 e1 with
            | error _ =>
              dsimp only
              rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
              refine ⟨core.num.Usize.saturating_add pos tr, { m1 with out := none }, [], err', by simp, by rw [hoptT]; simp,
                (fun hs3' hf' => False.elim (hbad.elim (fun h => by omega) (fun h => absurd (hf'.symm.trans h) (by decide)))),
                (fun _ h => by cases h)⟩
            | ok rrest =>
              obtain ⟨rs2, e2, tbl2⟩ := rrest
              dsimp only
              simp only [pure, Except.pure, ite_eq_left (hbad_cond rs2 hbad)]
              rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl]
              exact ⟨core.num.Usize.saturating_add pos tr, { m1 with out := none }, [], err', by simp, hoptT, fun _ h => by cases h⟩
          · -- Valid first OPT in Additional (`sec = 3, optSeen = false`)!
            have hs3e : sec = 3 := by omega
            have hoptF : optSeen = false := by
              cases ho_b : optSeen
              · rfl
              · exact absurd (Or.inr ho_b) hbad
            obtain ⟨he1, he1_le, hrep1, hprior1, hopt1, hhv1, rec, hk41, hcls_o, hrc_o, hv_o, hdo_o, hz_o, hopt_o, hcomp⟩ :=
              hok_opt (by rw [hsec_eq, hs3e]) (by rw [hopt, hoptF])
            have hpos1_val : (core.num.Usize.saturating_add pos tr).val = e1 := by
              rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, he1]; exact Nat.min_eq_right (by omega)
            have hpos1_eq : core.num.Usize.saturating_add pos tr = DnsRData.mkUsize e1 :=
              UScalar.eq_of_val_eq (by rw [hpos1_val, DnsRData.mkUsize_val _ (by omega)])
            have he1_ge : pos.val + 11 ≤ e1 := by
              unfold Dns.decodeRecord at hdr; simp only [List.length_map] at hdr
              cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
              | error _ => rw [hdn] at hdr; simp [Bind.bind, Except.bind] at hdr
              | ok rdn =>
                obtain ⟨nN, eN, tblN⟩ := rdn
                rw [hdn] at hdr; simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdr
                by_cases h10 : eN + 10 > msg.val.length
                · rw [ite_eq_left h10] at hdr; cases hdr
                rw [ite_eq_right h10] at hdr
                by_cases hrend : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
                · rw [ite_eq_left hrend] at hdr; cases hdr
                rw [ite_eq_right hrend] at hdr
                by_cases hoptk : Dns.be16 wire(msg.val) eN = Dns.RRType.opt
                · rw [ite_eq_left (by simp [hoptk])] at hdr
                  by_cases hrt : Dns.octet wire(msg.val) pos.val = 0
                  · rw [ite_eq_right (by simp [hrt])] at hdr
                    cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + Dns.be16 wire(msg.val) (eN + 8)) (eN + 10) with
                    | error _ => rw [hdo] at hdr; simp at hdr
                    | ok _ =>
                      rw [hdo] at hdr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdr
                      obtain ⟨-, rfl, -⟩ := hdr
                      obtain ⟨hlt_dn, -, -⟩ := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length pos.val h12 hprior nN eN tblN hdn
                      omega
                  · rw [ite_eq_left (by simp [hrt])] at hdr; cases hdr
                · rw [ite_eq_right (by simp [hoptk])] at hdr
                  cases hdrd : Dns.decodeRData wire(msg.val) true tblN _ _ _ with
                  | error _ => rw [hdrd] at hdr; simp at hdr
                  | ok _ => rw [hdrd] at hdr; simp [pure, Except.pure] at hdr
            have hc3_eq : c3 = k + 1 := by simp [hs3e] at hsec_k; exact hsec_k
            have hc1_0 : c1 = 0 := hc10 (by omega)
            have hc2_0 : c2 = 0 := hc20 (by omega)
            obtain ⟨hnext, hdone_iff, hdone_props, hcont_props⟩ :=
              completed_to_next msg m m1 (.Record .Additional rec) tbl1 (DnsRData.mkUsize e1) 0 c1 c2 c3 true
                (by decide) hc1 hc2 hc3 hcs (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact he1_le) hmax hrep1
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hprior1)
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact decodeRecord_placed hplaced hdr)
                hcomp (by omega) (by rw [hsec_eq]; exact hcnt_nz)
            simp only [hsec_eq, hs3e, hc1_0, hc2_0, hc3_eq, ↓reduceIte, Nat.add_sub_cancel,
              show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
              show (3 : Nat) ≠ 2 by decide] at hdone_iff hcont_props
            have horm : OptRecMatches msg rec o := ⟨hk41, hcls_o, hrc_o, hv_o, hdo_o, hz_o, hopt_o⟩
            have hrm1 : RecordsMatch msg (DnsRData.secOf sec) [.Record .Additional rec] [.opt o] := by
              simp only [DnsRData.secOf, hs3e, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
                ↓reduceIte, RecordsMatch, hk41, hcls_o, hrc_o, hv_o, hdo_o, hz_o, hopt_o, and_self]
            cases k with
            | zero =>
              simp only [Dns.decodeRecords, Dns.scanSection, pure, Except.pure, Dns.optCount,
                List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons, List.length_nil,
                hs3e, hoptF, show ¬ (3 < 3) by decide, false_and, false_or, show ¬ (0 + 1 > 1) by decide,
                Bool.false_or]
              have hdone : m1.stage = .Done := hdone_iff.mpr (by omega)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Record .Additional rec], none, true) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hdone]
              refine ⟨he1_le, ls, [.Record .Additional rec], DnsRData.mkUsize e1, { m1 with out := none },
                by rwa [← hs3e], DnsRData.mkUsize_val _ (by omega),
                (fun _ _ o' ho' => by cases ho'; exact firstOptRec_head msg rec _ _ horm),
                Or.inl ⟨Or.inr (Or.inr trivial), by rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl],
                  by simpa using (hdone_props hdone).2.2.2⟩⟩
            | succ k' =>
              have hndone : m1.stage ≠ .Done := by simp only [ne_eq, hdone_iff]; omega
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none }, evs ++ [.Record .Additional rec], none, false) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
              obtain ⟨hready1, hge1, hzeros⟩ := hcont_props hndone
              have hsec_next3 : ({ m1 with out := none } : RM).section.val = 3 := by
                have hst1 := hready1.next_stage
                by_cases h4 : ({ m1 with out := none } : RM).section.val = 4
                · rw [h4] at hst1; simp at hst1; exact absurd hst1 hndone
                · simp only [h4, ↓reduceIte] at hst1
                  have hlt4' : m1.section.val < 4 := hst1.1
                  have hge3' : 3 ≤ m1.section.val := hge1
                  change m1.section.val = 3; omega
              rw [hsec_next3] at hready1
              have hfuel_ls : msg.val.length - e1 + 1 ≤ ls.length := by
                simp only [List.length_cons] at hfuel; omega
              have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1
                (evs ++ [.Record .Additional rec]) 0 0 (k' + 1) true (by omega) (by decide) (by decide)
                (by omega) (by simp [hs3e]) (fun _ => rfl) (fun _ => rfl) (fun h => by omega)
                (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls)
                (fun _ => by rw [hs3e]; simpa [Nat.add_sub_cancel] using hready1) (by omega)
              rw [DnsRData.mkUsize_val _ (by omega)] at hih
              cases hdrest : Dns.decodeRecords wire(msg.val) true (k' + 1) tbl1 e1 with
              | error errRest =>
                rw [hdrest] at hih
                obtain ⟨posF, pF, evsR, errF, hfoldF, hoptF', -, hallRec⟩ := hih
                refine ⟨posF, pF, .Record .Additional rec :: evsR, errF,
                  by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl,
                  by rw [hoptF]; simpa using hoptF',
                  (fun _ _ _ o' ho' => by cases ho'; exact firstOptRec_head msg rec _ _ horm),
                  (fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e))⟩
              | ok rrest =>
                obtain ⟨rs2, e2, tbl2⟩ := rrest
                rw [hdrest] at hih
                have hoc_cons : Dns.optCount (.opt o :: rs2) = Dns.optCount rs2 + 1 := by
                  simp [Dns.optCount]
                simp only [pure, Except.pure, hs3e, hoptF, hoc_cons, show ¬ (3 < 3) by decide,
                  false_and, false_or, true_and, Bool.false_eq_true, ↓reduceIte, ite_true, ite_false] at hih ⊢
                by_cases hopt2 : Dns.optCount rs2 > 0
                · rw [ite_eq_left (by omega : 1 + Dns.optCount rs2 > 1)] at hih
                  rw [ite_eq_left (by omega : 0 + (Dns.optCount rs2 + 1) > 1)]
                  obtain ⟨posF, pF, evsR, errF, hfoldF, hoptT, hallRec⟩ := hih
                  exact ⟨posF, pF, .Record .Additional rec :: evsR, errF,
                    by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl, hoptT,
                    fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e)⟩
                · rw [ite_eq_right (by omega : ¬ (1 + Dns.optCount rs2 > 1))] at hih
                  rw [ite_eq_right (by omega : ¬ (0 + (Dns.optCount rs2 + 1) > 1))]
                  obtain ⟨he2_le, lRem, evsR, posE, mE, hrm2, hposE, -, hcases⟩ := hih
                  rcases hcases with ⟨-, hfoldE, hoptE⟩ | ⟨himp, -⟩
                  · refine ⟨he2_le, lRem, .Record .Additional rec :: evsR, posE, mE,
                      by rw [← hs3e]; exact recordsMatch_append msg (DnsRData.secOf sec) [.Record .Additional rec] [.opt o] evsR rs2 hrm1 (by rwa [hs3e]),
                      hposE, (fun _ _ o' ho' => by cases ho'; exact firstOptRec_head msg rec _ _ horm),
                      Or.inl ⟨Or.inr (Or.inr trivial),
                        by rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl,
                        by simpa using hoptE⟩⟩
                  · simp at himp
        | rr r =>
          rintro ⟨he1, he1_le, hrep1, hprior1, hopt1, hhv1, rec, hkr, hcr, htr, hne41, hlocated, hcomp⟩
          dsimp only [sc]
          simp only [Dns.scanSection, hdr]
          have hpos1_val : (core.num.Usize.saturating_add pos tr).val = e1 := by
            rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, he1]; exact Nat.min_eq_right (by omega)
          have hpos1_eq : core.num.Usize.saturating_add pos tr = DnsRData.mkUsize e1 :=
            UScalar.eq_of_val_eq (by rw [hpos1_val, DnsRData.mkUsize_val _ (by omega)])
          have he1_ge : pos.val + 11 ≤ e1 := by
            unfold Dns.decodeRecord at hdr; simp only [List.length_map] at hdr
            cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos.val with
            | error _ => rw [hdn] at hdr; simp [Bind.bind, Except.bind] at hdr
            | ok rdn =>
              obtain ⟨nN, eN, tblN⟩ := rdn
              rw [hdn] at hdr; simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdr
              by_cases h10 : eN + 10 > msg.val.length
              · rw [ite_eq_left h10] at hdr; cases hdr
              rw [ite_eq_right h10] at hdr
              by_cases hrend : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
              · rw [ite_eq_left hrend] at hdr; cases hdr
              rw [ite_eq_right hrend] at hdr
              by_cases hoptk : Dns.be16 wire(msg.val) eN = Dns.RRType.opt
              · rw [ite_eq_left (by simp [hoptk])] at hdr
                by_cases hrt : Dns.octet wire(msg.val) pos.val = 0
                · rw [ite_eq_right (by simp [hrt])] at hdr
                  cases hdo : Dns.decodeOptions wire(msg.val) _ _ <;> rw [hdo] at hdr <;> simp [pure, Except.pure] at hdr
                · rw [ite_eq_left (by simp [hrt])] at hdr; cases hdr
              · rw [ite_eq_right (by simp [hoptk])] at hdr
                cases hdrd : Dns.decodeRData wire(msg.val) true tblN _ _ _ with
                | error _ => rw [hdrd] at hdr; simp at hdr
                | ok _ =>
                  rw [hdrd] at hdr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdr
                  obtain ⟨-, rfl, -⟩ := hdr
                  obtain ⟨hlt_dn, -, -⟩ := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length pos.val h12 hprior nN eN tblN hdn
                  omega
          have hfuel_ls_rr : msg.val.length - e1 + 1 ≤ ls.length := by
            have hfl : msg.val.length - pos.val + 1 ≤ ls.length + 1 := hfuel
            omega
          obtain ⟨hnext, hdone_iff, hdone_props, hcont_props⟩ :=
            completed_to_next msg m m1 (.Record (DnsRData.secOf m.section.val) rec) tbl1
              (DnsRData.mkUsize e1) 0 c1 c2 c3 optSeen (by decide) hc1 hc2 hc3 hcs
              (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact he1_le) hmax hrep1
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hprior1)
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact decodeRecord_placed hplaced hdr)
              (by simpa [hopt] using hcomp) (by omega) (by rw [hsec_eq]; exact hcnt_nz)
          have hrm1 : RecordsMatch msg (DnsRData.secOf sec) [.Record (DnsRData.secOf sec) rec] [.rr r] := by
            simp [RecordsMatch, hne41, hkr, hcr, htr, hlocated]
          have hsec_rec : DnsRData.secOf m.section.val = DnsRData.secOf sec := by rw [hsec_eq]
          rw [hsec_rec] at hnext
          let c1' := if sec = 1 then c1 - 1 else c1
          let c2' := if sec = 2 then c2 - 1 else c2
          let c3' := if sec = 3 then c3 - 1 else c3
          have hc_eqs : (if sec = 1 then c1' else if sec = 2 then c2' else c3') = k ∧
              (sec > 1 → c1' = 0) ∧ (sec > 2 → c2' = 0) := by
            have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
            rcases hs_cases with rfl | rfl | rfl
            · simp only [c1', c2', c3', ↓reduceIte] at hsec_k ⊢
              exact ⟨by omega, fun h => by omega, fun h => by omega⟩
            · simp only [c1', c2', c3', show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hsec_k ⊢
              exact ⟨by omega, fun _ => hc10 (by decide), fun h => by omega⟩
            · simp only [c1', c2', c3', show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] at hsec_k ⊢
              exact ⟨by omega, fun _ => hc10 (by decide), fun _ => hc20 (by decide)⟩
          cases k with
          | zero =>
            simp only [Dns.decodeRecords, Dns.scanSection, pure, Except.pure, Dns.optCount,
              List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil,
              show ¬ (0 > 0) by decide, and_false, false_or,
              show ¬ ((if optSeen then 1 else 0) + 0 > 1) by cases optSeen <;> decide,
              Bool.or_false]
            have hrem_zero : (sec = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (sec = 2 ∧ c3 = 0) ∨ sec = 3 ↔
                ¬ ((sec ≤ 0 ∧ (if sec = 0 then 0 - 1 else 0) ≠ 0) ∨
                   (sec ≤ 1 ∧ c1' ≠ 0) ∨ (sec ≤ 2 ∧ c2' ≠ 0) ∨ (sec ≤ 3 ∧ c3' ≠ 0)) := by
              have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> simp [c1', c2', c3'] at hc_eqs ⊢ <;> omega
            by_cases hall0 : (sec = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (sec = 2 ∧ c3 = 0) ∨ sec = 3
            · have hdone : m1.stage = .Done := hdone_iff.mpr (by rw [hsec_eq]; exact hrem_zero.mp hall0)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none },
                    evs ++ [.Record (DnsRData.secOf sec) rec], none, true) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hdone]
              refine ⟨he1_le, ls, [.Record (DnsRData.secOf sec) rec], DnsRData.mkUsize e1,
                { m1 with out := none }, hrm1, DnsRData.mkUsize_val _ (by omega),
                (fun _ _ _ h => by simp [Dns.recoverAdditionalOpt] at h),
                Or.inl ⟨hall0, by rw [fold_step_cons msg x ls _ _ hstep0, fold_stopped msg ls _ rfl],
                  by simpa using (hdone_props hdone).2.2.2⟩⟩
            · have hmore : (sec = 1 ∧ (c2 > 0 ∨ c3 > 0)) ∨ (sec = 2 ∧ c3 > 0) := by
                have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
                rcases hs_cases with rfl | rfl | rfl <;> simp at hall0 ⊢ <;> omega
              have hndone : m1.stage ≠ .Done := by
                simp only [ne_eq, hdone_iff, hsec_eq]; intro h; exact hall0 (hrem_zero.mpr h)
              have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                  ok (DnsRData.mkUsize e1, { m1 with out := none },
                    evs ++ [.Record (DnsRData.secOf sec) rec], none, false) := by
                simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
              obtain ⟨hready1, hge1, hzeros⟩ := hcont_props hndone
              rw [hsec_eq] at hge1 hzeros
              change sec ≤ m1.section.val at hge1
              have hsec_gt : sec < m1.section.val := by
                by_contra hle_s
                have heq_s : ({ m1 with out := none } : RM).section.val = sec := by change m1.section.val = sec; omega
                have hst1 := hready1.next_stage
                rw [heq_s] at hst1
                simp only [show sec ≠ 4 by omega, ↓reduceIte] at hst1
                have hc_zero : (({ m1 with out := none } : RM).counts.val[sec]!).val = 0 := by
                  rw [hready1.counts_eq]
                  have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
                  rcases hs_cases with rfl | rfl | rfl
                  · simp [hsec_eq, mkU16_val _ (by omega : c1 - 1 < 2 ^ 16)]; simp [c1'] at hc_eqs; omega
                  · simp [hsec_eq, mkU16_val _ (by omega : c2 - 1 < 2 ^ 16)]; simp [c2'] at hc_eqs; omega
                  · simp [hsec_eq, mkU16_val _ (by omega : c3 - 1 < 2 ^ 16)]; simp [c3'] at hc_eqs; omega
                exact hst1.2.2.1 hc_zero
              have hsec_le3 : m1.section.val ≤ 3 := by
                have hst1 := hready1.next_stage
                by_cases h4 : ({ m1 with out := none } : RM).section.val = 4
                · rw [h4] at hst1; simp at hst1; exact absurd hst1 hndone
                · simp only [h4, ↓reduceIte] at hst1
                  have hlt4' : m1.section.val < 4 := hst1.1
                  omega
              have hready1' : Ready msg { m1 with out := none } tbl1 (DnsRData.mkUsize e1)
                  m1.section.val 0 0 (if sec = 1 then c2 else 0) c3 optSeen := by
                have hs_cases : sec = 1 ∨ sec = 2 := by rcases hmore with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                have heq0 : (if m.section.val = 0 then 0 - 1 else 0) = 0 := by rw [hsec_eq]; simp [show sec ≠ 0 by omega]
                rcases hs_cases with rfl | rfl
                · have heq1 : (if m.section.val = 1 then c1 - 1 else c1) = 0 := by rw [hsec_eq]; exact hc_eqs.1
                  have heq2 : (if m.section.val = 2 then c2 - 1 else c2) = c2 := by rw [hsec_eq]; simp
                  have heq3 : (if m.section.val = 3 then c3 - 1 else c3) = c3 := by rw [hsec_eq]; simp
                  rw [heq0, heq1, heq2, heq3] at hready1
                  simp only [↓reduceIte]; exact hready1
                · have heq1 : (if m.section.val = 1 then c1 - 1 else c1) = 0 := by rw [hsec_eq]; simp [hc10 (by omega)]
                  have heq2 : (if m.section.val = 2 then c2 - 1 else c2) = 0 := by rw [hsec_eq]; exact hc_eqs.1
                  have heq3 : (if m.section.val = 3 then c3 - 1 else c3) = c3 := by rw [hsec_eq]; simp
                  rw [heq0, heq1, heq2, heq3] at hready1
                  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; exact hready1
              refine ⟨he1_le, ls, [.Record (DnsRData.secOf sec) rec], DnsRData.mkUsize e1,
                { m1 with out := none }, hrm1, DnsRData.mkUsize_val _ (by omega),
                (fun _ _ _ h => by simp [Dns.recoverAdditionalOpt] at h),
                Or.inr ⟨hmore, hfuel_ls_rr, fold_step_cons msg x ls _ _ hstep0, m1.section.val, hsec_gt, hsec_le3,
                  ?_, ?_, ?_, by simpa using hready1'⟩⟩
              · intro hs1' hc2p; by_contra hne2
                have := hzeros 2 (by omega) (by simp; omega); simp [hs1'] at this; omega
              · intro hs1' hc20 hc3p
                have hne2 : m1.section.val ≠ 2 := by
                  intro h2; have hst1 := hready1'.next_stage
                  rw [h2] at hst1; simp [hready1'.counts_eq, hs1', hc20, mkU16_val 0 (by decide)] at hst1
                omega
              · intro hs2' _; omega
          | succ k' =>
            have hndone : m1.stage ≠ .Done := by
              simp only [ne_eq, hdone_iff, hsec_eq]
              have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> simp [c1', c2', c3'] at hc_eqs ⊢ <;> omega
            have hstep0 : parseStep msg (pos, m, evs, none, false) x =
                ok (DnsRData.mkUsize e1, { m1 with out := none },
                  evs ++ [.Record (DnsRData.secOf sec) rec], none, false) := by
              simp [parseStep, hrun, bind_tc_ok, hpos1_eq, hnext, hndone]
            obtain ⟨hready1, hge1, hzeros⟩ := hcont_props hndone
            rw [hsec_eq] at hge1 hzeros
            have hsec_same : ({ m1 with out := none } : RM).section.val = sec := by
              by_contra hne
              have := hzeros sec (le_refl _) (by omega)
              have hs_cases : sec = 1 ∨ sec = 2 ∨ sec = 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> simp [c1', c2', c3'] at hc_eqs this <;> omega
            rw [hsec_same] at hready1
            have hready1' : Ready msg { m1 with out := none } tbl1 (DnsRData.mkUsize e1)
                sec 0 c1' c2' c3' optSeen := by
              have heq0 : (if m.section.val = 0 then 0 - 1 else 0) = 0 := by rw [hsec_eq]; simp [show sec ≠ 0 by omega]
              have heq1 : (if m.section.val = 1 then c1 - 1 else c1) = c1' := by rw [hsec_eq]
              have heq2 : (if m.section.val = 2 then c2 - 1 else c2) = c2' := by rw [hsec_eq]
              have heq3 : (if m.section.val = 3 then c3 - 1 else c3) = c3' := by rw [hsec_eq]
              rw [heq0, heq1, heq2, heq3] at hready1; exact hready1
            have hih := ih ls (DnsRData.mkUsize e1) { m1 with out := none } tbl1
              (evs ++ [.Record (DnsRData.secOf sec) rec]) c1' c2' c3' optSeen
              (by omega) (by dsimp only [c1']; split_ifs <;> omega)
              (by dsimp only [c2']; split_ifs <;> omega) (by dsimp only [c3']; split_ifs <;> omega)
              hc_eqs.1 hc_eqs.2.1 hc_eqs.2.2 hopt_lt
              (by rw [DnsRData.mkUsize_val _ (by omega)]; exact hfuel_ls_rr) (fun _ => hready1') (by omega)
            rw [DnsRData.mkUsize_val _ (by omega)] at hih
            cases hdrest : Dns.decodeRecords wire(msg.val) true (k' + 1) tbl1 e1 with
            | error errRest =>
              rw [hdrest] at hih
              obtain ⟨posF, pF, evsR, errF, hfoldF, hoptF', hrecOpt, hallRec⟩ := hih
              refine ⟨posF, pF, .Record (DnsRData.secOf sec) rec :: evsR, errF,
                by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl,
                hoptF',
                fun hs3' hoptF'' hsc1 o ho => ?_,
                fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e)⟩
              exact firstOptRec_cons msg _ evsR o (notAdditionalOpt_of_kind _ rec hne41)
                (hrecOpt hs3' hoptF'' hsc1 o ho)
            | ok rrest =>
              obtain ⟨rs2, e2, tbl2⟩ := rrest
              rw [hdrest] at hih
              have hoc_rr : Dns.optCount (.rr r :: rs2) = Dns.optCount rs2 := by
                simp [Dns.optCount]
              simp only [pure, Except.pure, hoc_rr] at hih ⊢
              by_cases hopt_err : (sec < 3 ∧ Dns.optCount rs2 > 0) ∨
                  (sec = 3 ∧ (if optSeen then 1 else 0) + Dns.optCount rs2 > 1)
              · rw [ite_eq_left hopt_err] at hih ⊢
                obtain ⟨posF, pF, evsR, errF, hfoldF, hoptT, hallRec⟩ := hih
                exact ⟨posF, pF, .Record (DnsRData.secOf sec) rec :: evsR, errF,
                  by rw [fold_step_cons msg x ls _ _ hstep0, hfoldF, List.append_assoc]; rfl, hoptT,
                  fun e he => Or.elim (List.mem_cons.mp he) (fun h => by rw [h]; trivial) (hallRec e)⟩
              · rw [ite_eq_right hopt_err] at hih ⊢
                obtain ⟨he2_le, lRem, evsR, posE, mE, hrm2, hposE, hrecOpt, hcases⟩ := hih
                refine ⟨he2_le, lRem, .Record (DnsRData.secOf sec) rec :: evsR, posE, mE,
                  recordsMatch_append msg (DnsRData.secOf sec) [.Record (DnsRData.secOf sec) rec] [.rr r] evsR rs2 hrm1 hrm2,
                  hposE,
                  fun hs3' hoptF'' o ho =>
                    firstOptRec_cons msg _ evsR o (notAdditionalOpt_of_kind _ rec hne41)
                      (hrecOpt hs3' hoptF'' o ho),
                  ?_⟩
                rcases hcases with ⟨hall0, hfoldE, hoptE⟩ | ⟨hmore, hfl, hfoldE, secN, hgt, hle3, h12', h13', h23', hrN⟩
                · left
                  refine ⟨by
                      rcases hall0 with ⟨rfl, h2, h3⟩ | ⟨rfl, h3⟩ | rfl
                      · left; simp [c2', c3'] at h2 h3; exact ⟨rfl, h2, h3⟩
                      · right; left; simp [c3'] at h3; exact ⟨rfl, h3⟩
                      · right; right; rfl,
                    by rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl, hoptE⟩
                · right
                  refine ⟨by
                      rcases hmore with ⟨rfl, h23⟩ | ⟨rfl, h3⟩
                      · left; simp [c2', c3'] at h23; exact ⟨rfl, h23⟩
                      · right; simp [c3'] at h3; exact ⟨rfl, h3⟩,
                    hfl, by rw [fold_step_cons msg x ls _ _ hstep0, hfoldE, List.append_assoc]; rfl,
                    secN, hgt, hle3,
                    fun hs1' hc2p => h12' hs1' (by simp [c2', hs1', hc2p]),
                    fun hs1' hc20 hc3p => h13' hs1' (by simp [c2', hs1', hc20]) (by simp [c3', hs1', hc3p]),
                    fun hs2' hc3p => h23' hs2' (by simp [c3', hs2', hc3p]),
                    by
                      rcases hmore with ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · have hc2e : c2' = c2 := by simp [c2']
                        have hc3e : c3' = c3 := by simp [c3']
                        rw [hc2e, hc3e] at hrN; exact hrN
                      · have hc3e : c3' = c3 := by simp [c3']
                        rw [hc3e] at hrN; exact hrN⟩


end DnsMessageInternal

end DnsMessage
