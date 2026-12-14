import DnsMessage.Question

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


/-! ## Short and empty headers (`msg.val.length < 12`) -/

theorem header_stage_empty (msg : Slice U8) (h0 : msg.val.length = 0) :
    ∃ p0, dns_message.Message.parser = ok p0 ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (0#usize, p0) ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next p0 = ok (none, p0) ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p0 = ok (.Ok (), p0) ∧
      dns_message.ReadMessage.opt_present p0 = ok false := by
  obtain ⟨p0, hp0, hp0_eq⟩ : ∃ p0 : RM, dns_message.Message.parser = ok p0 ∧
      p0.offset = 0#usize ∧ p0.stage = .Header ∧ p0.section = 0#usize ∧
      p0.have = 0#usize ∧ p0.opt_seen = false ∧ p0.out = none := by
    unfold dns_message.Message.parser dns_message.NameScan.new
    simp only [bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hoff, hst, hsec, hhv, hopt, hout⟩ := hp0_eq
  have hnil : msg.val = [] := List.eq_nil_of_length_eq_zero h0
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full p0 = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hst, hout]
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      msg { start := 0#usize } = ok (some msg) := by
    have := DnsData.get_from msg 0#usize (by simp)
    have hd : Slice.drop msg 0#usize = msg := by apply Slice.ext; simp [Slice.drop]
    rwa [hd] at this
  have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) msg 0#usize = ok none := by
    simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hnil]
  have hrf0 : dns_message.ReadMessage.run_fixed p0 msg = ok (0#usize, p0) := by
    unfold dns_message.ReadMessage.run_fixed
    have hgt : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        msg { «end» := 12#usize } = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Slice.length, h0]
    simp [dns_message.ReadMessage.fixed_size, hst, hhv, hgt]
  have hrun : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (0#usize, p0) := by
    unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    simp [hfull, hget0, dns_message.ReadMessage.run_stage, hst, hrf0, hg0, lift]
    have hsat : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    rw [hsat, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
  refine ⟨p0, hp0, hrun, ?_, ?_, ?_⟩
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next
    cases p0; simp at hout; subst hout; rfl
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
    simp [hoff]
  · rw [opt_present_eq]; simp [hopt, hsec]

theorem header_stage_short (msg : Slice U8) (hpos : 0 < msg.val.length) (h12 : msg.val.length < 12) :
    ∃ p0 tf p1, dns_message.Message.parser = ok p0 ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (tf, p1) ∧
      tf.val = msg.val.length ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next p1 = ok (none, p1) ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p1 =
        ok (.Err (.Shape .Cut), { p1 with stage := .Done }) ∧
      dns_message.ReadMessage.opt_present { p1 with stage := .Done } = ok false := by
  obtain ⟨p0, hp0, hp0_eq⟩ : ∃ p0 : RM, dns_message.Message.parser = ok p0 ∧
      p0.offset = 0#usize ∧ p0.stage = .Header ∧ p0.section = 0#usize ∧
      p0.have = 0#usize ∧ p0.opt_seen = false ∧ p0.out = none := by
    unfold dns_message.Message.parser dns_message.NameScan.new
    simp only [bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hoff, hst, hsec, hhv, hopt, hout⟩ := hp0_eq
  obtain ⟨tf, of, hf, fxf, htfv, hofv, -, -, -, hloop⟩ :=
    fixed_short_loop msg 12 msg.val p0 0#usize (Or.inl ⟨hst, rfl⟩) hout
      (by rw [hhv]; simp; omega) (by rw [hoff]; simp)
      (by simp) (by simp)
  let p1 : RM := { p0 with offset := of, fixed := fxf, «have» := hf }
  have hof_ne0 : of ≠ 0#usize := fun h => by
    have := congrArg UScalar.val h; rw [hofv, hoff] at this
    change 0 + msg.val.length = 0 at this; omega
  refine ⟨p0, tf, p1, hp0, ?_, by simpa using htfv, ?_, ?_, ?_⟩
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run; exact hloop
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next
    simp [p1, hout, core.option.Option.take]
  · unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
    simp [p1, hof_ne0, hst, core.convert.IntoFrom.into,
      dns_message.Error.Insts.CoreConvertFromFlaw.from]
  · rw [opt_present_eq]; simp [p1, hopt, hsec]


namespace DnsMessageInternal

theorem decodeName_err_not_opt_problem (msg : Slice U8) (tbl : Dns.Table) (pos : Nat)
    (errN : Dns.DecodeError)
    (hdn : Dns.decodeName wire(msg.val) tbl msg.val.length pos = .error errN) :
    errN.isOptProblem = false := by
  have hrl : ∀ n p' e', msg.val.length - p' = n → Dns.readLabels wire(msg.val) tbl msg.val.length p' = .error e' → e'.isOptProblem = false := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p' e' hn hr
    by_cases hlt : p' < msg.val.length
    · generalize hb : Dns.octet wire(msg.val) p' = b
      by_cases h0 : b = 0
      · rw [DnsName.rl_root wire(msg.val) tbl msg.val.length p' hlt (by rw [hb, h0])] at hr; cases hr
      · by_cases h64 : b < 64
        · rw [DnsName.rl_label wire(msg.val) tbl msg.val.length p' b hlt hb h0 h64] at hr
          by_cases hfit : p' + 1 + b ≤ msg.val.length
          · rw [ite_eq_left hfit] at hr
            cases hr2 : Dns.readLabels wire(msg.val) tbl msg.val.length (p' + 1 + b) with
            | ok _ => rw [hr2] at hr; simp [Bind.bind, Except.bind, pure, Except.pure] at hr
            | error e2 =>
              rw [hr2] at hr; simp [Bind.bind, Except.bind] at hr; subst hr
              exact ih (msg.val.length - (p' + 1 + b)) (by omega) (p' + 1 + b) e2 rfl hr2
          · rw [ite_eq_right hfit] at hr; cases hr; rfl
        · by_cases h192 : 192 ≤ b
          · rw [DnsName.rl_ptr wire(msg.val) tbl msg.val.length p' b hlt hb h192] at hr
            by_cases hfit : p' + 2 ≤ msg.val.length
            · rw [ite_eq_left hfit] at hr
              cases hlu : List.lookup ((b - 192) * 256 + Dns.octet wire(msg.val) (p' + 1)) tbl with
              | none => rw [hlu] at hr; cases hr; rfl
              | some _ => rw [hlu] at hr; cases hr
            · rw [ite_eq_right hfit] at hr; cases hr; rfl
          · obtain ⟨e0, he0⟩ := DnsName.rl_ext wire(msg.val) tbl msg.val.length p' b hlt hb (by omega) (by omega)
            rw [he0] at hr; cases hr
            unfold Dns.readLabels at he0
            simp only [hlt, ↓reduceDIte, hb, h0, show ¬ b < 64 by omega, show ¬ 192 ≤ b by omega,
              ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at he0
            split_ifs at he0 <;> (cases he0; rfl)
    · rw [Dns.readLabels] at hr; simp [hlt, throw, throwThe, MonadExceptOf.throw] at hr; subst hr; rfl
  rw [DnsName.decodeName_eq] at hdn
  cases hr : Dns.readLabels wire(msg.val) tbl msg.val.length pos with
  | error e0 => rw [hr] at hdn; simp [Bind.bind, Except.bind] at hdn; subst hdn; exact hrl _ _ e0 rfl hr
  | ok r =>
    rw [hr] at hdn; simp [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdn
    split_ifs at hdn; cases hdn; rfl

theorem record_step_name_err_open (msg : Slice U8) (m : RM)
    (hs : m.stage = .Name) (ho : m.out = none) (hhv : m.have = 0#usize)
    (rest : Slice U8) (hrest_val : rest.val = (msg.val.drop m.offset.val).take (msg.val.length - m.offset.val))
    (hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false)
    (hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rest { start := 0#usize } = ok (some rest))
    (st : DnsName.St) (tn : Usize)
    (hnr' : dns_message.NameScan.run m.scan rest m.offset m.lengths m.labels =
      ok (tn, st.1, st.2.1, st.2.2.1))
    (htn_le : tn.val ≤ rest.val.length)
    (ho1_val : (core.num.Usize.saturating_add m.offset tn).val = m.offset.val + tn.val)
    (hsat0_tn : core.num.Usize.saturating_add 0#usize tn = tn)
    (hres : st.1.result = .Ok false)
    (htn_all : tn.val = rest.val.length)
    (hle : m.offset.val ≤ msg.val.length)
    (h12 : 12 ≤ m.offset.val) :
    ∃ (t : Usize) (m' : RM),
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (t, m') ∧
      (m'.out = none ∧ (m'.stage = .Name ∨ m'.stage = .Record ∨ m'.stage = .Data) ∧
        m'.offset ≠ 0#usize ∧ m.offset.val + t.val = msg.val.length) ∧
      dns_message.ReadMessage.opt_present m' = ok m.opt_seen := by
  have hrest_len : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
  let m1 : RM := { m with
    lengths := st.2.1,
    offset := core.num.Usize.saturating_add m.offset tn,
    scan := st.1,
    labels := st.2.2.1 }
  have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
    unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
    simp [hnr', lift, hres, Library.result_branch_ok, dns_message.ReadMessage.settle, m1]
  refine ⟨tn, m1, ?_, ⟨ho, Or.inl hs,
    fun h => by have := congrArg UScalar.val h; simp [m1, ho1_val] at this; omega, by omega⟩, ?_⟩
  · change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
    unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    by_cases htn0 : tn = 0#usize
    · have hnil : rest.val = [] := by
        rw [← List.length_eq_zero_iff]; rw [htn0] at htn_all; simpa using htn_all.symm
      have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
          rest 0#usize = ok none := by
        simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hnil]
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn0, hg0, lift]
      rw [htn0] at hsat0_tn; rw [hsat0_tn]
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
    · have htn_val_nz : tn.val ≠ 0 := fun h => htn0 (UScalar.eq_of_val_eq h)
      have hget_end := DnsData.get_from rest tn htn_le
      have hdrop_nil : (Slice.drop rest tn).val = [] := by simp [Slice.drop, htn_all]
      have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
          (Slice.drop rest tn) 0#usize = ok none := by
        simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hdrop_nil]
      have hnr0 : dns_message.NameScan.run m1.scan (Slice.drop rest tn) m1.offset m1.lengths m1.labels =
          ok (0#usize, m1.scan, m1.lengths, m1.labels) := by
        rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]; simp [m1, hres, hg0]
        cases hst1 : st.1; rw [hst1] at hres; simp at hres; subst hres; rfl
      have hsat_o1 : core.num.Usize.saturating_add m1.offset 0#usize = m1.offset := by
        apply UScalar.eq_of_val_eq
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
      have hrn0 : dns_message.ReadMessage.run_name m1 (Slice.drop rest tn) = ok (0#usize, m1) := by
        unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
        simp [hnr0, lift, hsat_o1, m1, hres, Library.result_branch_ok, dns_message.ReadMessage.settle]
      have hfull1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m1 = ok false := by
        simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, m1, hs, ho]
      have hsat_tn0 : core.num.Usize.saturating_add tn 0#usize = tn := by
        apply UScalar.eq_of_val_eq
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
      have htn_ne0 : (tn != 0#usize) = true := by simp [htn0]
      have hm1_st : m1.stage = .Name := hs
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn0, htn_val_nz, htn_ne0, lift, hsat0_tn]
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull1, hget_end, dns_message.ReadMessage.run_stage, hm1_st, hrn0, hg0, lift, hsat_tn0]
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]; simp
  · rw [opt_present_eq]; simp [m1, hhv]

theorem record_step_name_err_fail (msg : Slice U8) (m : RM)
    (hs : m.stage = .Name) (_ho : m.out = none) (hhv : m.have = 0#usize)
    (rest : Slice U8) (hrest_val : rest.val = (msg.val.drop m.offset.val).take (msg.val.length - m.offset.val))
    (hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false)
    (hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) rest { start := 0#usize } = ok (some rest))
    (hmax_rest : m.offset.val + rest.val.length ≤ Usize.max)
    (st : DnsName.St) (hfold : List.foldlM DnsName.step (m.scan, m.lengths, m.labels, m.offset)
      ((msg.val.drop m.offset.val).take (msg.val.length - m.offset.val)) = ok st)
    (tn : Usize)
    (hnr' : dns_message.NameScan.run m.scan rest m.offset m.lengths m.labels =
      ok (tn, st.1, st.2.1, st.2.2.1))
    (htn_eq_off : st.2.2.2.val = m.offset.val + tn.val)
    (hsat0_tn : core.num.Usize.saturating_add 0#usize tn = tn)
    (hscan : m.scan = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)
    (e : dns_message.Error) (hres : st.1.result = .Err e) :
    ∃ (t : Usize) (m' : RM),
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (t, m') ∧
      (∃ err, m'.stage = .Done ∧ m'.out = some (.Err err)) ∧
      dns_message.ReadMessage.opt_present m' = ok m.opt_seen := by
  let m1 : RM := { m with
    lengths := st.2.1,
    offset := core.num.Usize.saturating_add m.offset tn,
    stage := .Done,
    scan := st.1,
    labels := st.2.2.1,
    out := some (.Err e) }
  have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
    unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
    simp [hnr', lift, hres, Library.result_branch_err,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      dns_message.ReadMessage.settle, m1]
  have htn_pos : 0 < tn.val := by
    have hlt_off := (DnsRData.nameScan_fold_props rest.val _ st hmax_rest (by rw [hrest_val]; exact hfold)).2.2 (by simp [hscan])
      (by intro hnil; rw [← hrest_val, hnil] at hfold; simp only [List.foldlM_nil, pure, ok.injEq] at hfold; rw [← hfold] at hres; simp [hscan] at hres)
    simp only at hlt_off; omega
  have htn_val_nz : tn.val ≠ 0 := by omega
  have htn_ne0 : tn != 0#usize := by
    simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
  refine ⟨tn, m1, ?_, ⟨e, rfl, rfl⟩, ?_⟩
  · change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
    unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift, hsat0_tn]
    exact DnsData.loop_out m1 rest tn (.Err e) rfl
  · rw [opt_present_eq]; simp [m1, hhv]

end DnsMessageInternal

end DnsMessage
