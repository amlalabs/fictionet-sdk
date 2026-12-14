import DnsMessage.Header

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


/-! ## Question step (Section 0) -/

/-- One question step from `Stage.Name, section = 0, out = none, have = 0, opt_seen = false`. -/
theorem question_step (msg : Slice U8) (m : RM) (tbl : Dns.Table)
    (hrep : DnsRData.TableRep m.lengths tbl) (hprior : DnsRData.Prior tbl m.offset.val)
    (h12 : 12 ≤ m.offset.val) (hle : m.offset.val ≤ msg.val.length)
    (hmax : msg.val.length + 65600 ≤ Usize.max)
    (hs : m.stage = .Name) (hsec : m.section = 0#usize)
    (hcnt : m.counts.val[0]! ≠ 0#u16)
    (hscan : m.scan = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)
    (hhv : m.have = 0#usize) (hopt : m.opt_seen = false) (ho : m.out = none) :
    ∃ t m', dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m (Slice.drop msg m.offset) =
        ok (t, m') ∧
      match Dns.decodeQuestion wire(msg.val) tbl m.offset.val with
      | .ok (q, e, tbl') =>
        m.offset.val + t.val = e ∧ e ≤ msg.val.length ∧
        DnsRData.TableRep m'.lengths tbl' ∧
        DnsRData.Prior tbl' e ∧
        m'.opt_seen = false ∧ m'.have = 0#usize ∧
        ∃ qev : dns_message.Question,
          qev.kind.val = q.qtype.val ∧ qev.class.val = q.qclass.val ∧
          qev.name.wire.start = m.offset ∧ qev.name.wire.end.val + 4 = e ∧
          DnsRData.Completed
            { m with lengths := m'.lengths, offset := DnsRData.mkUsize e } m' (.Question qev)
      | .error _ =>
        m'.opt_seen = false ∧ m'.section = 0#usize ∧
        ((∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done) ∨
         (m'.out = none ∧ (m'.stage = .Name ∨ m'.stage = .Question) ∧
          m'.offset ≠ 0#usize ∧ m.offset.val + t.val = msg.val.length)) := by
  let rest := Slice.drop msg m.offset
  have hrest_val : rest.val = (msg.val.drop m.offset.val).take (msg.val.length - m.offset.val) := by
    simp [rest, Slice.drop]
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      rest { start := 0#usize } = ok (some rest) := by
    have := DnsData.get_from rest 0#usize (by simp)
    have hd : Slice.drop rest 0#usize = rest := by apply Slice.ext; simp [Slice.drop]
    rwa [hd] at this
  -- Run `NameScan::run` on `rest` via `DnsName.name_field_gen` + `DnsNameRun.run_fold`.
  obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg.val m.offset msg.val.length .Allowed
    tbl m.lengths m.labels hrep hprior (le_refl _) (by omega)
  have hmax_rest : m.offset.val + rest.val.length ≤ Usize.max := by
    rw [hrest_val]; simp; omega
  obtain ⟨tn, hnr, hst_off, htn_le, hopen_all⟩ := DnsNameRun.run_fold _ rest m.offset
    m.lengths m.labels hmax_rest st (by rw [hrest_val]; exact hfold)
  have hnr' : dns_message.NameScan.run m.scan rest m.offset m.lengths m.labels =
      ok (tn, st.1, st.2.1, st.2.2.1) := by
    rw [hscan]; exact hnr
  have ho1_val : (core.num.Usize.saturating_add m.offset tn).val = m.offset.val + tn.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
    exact Nat.min_eq_right (by omega)
  have hsat0_tn : core.num.Usize.saturating_add 0#usize tn = tn := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
  -- Split on `Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val`.
  simp only [DnsName.tblRead, DnsName.extra, List.append_nil] at hout
  unfold Dns.decodeQuestion
  simp only [List.length_map]
  revert hout
  cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val with
  | error errN =>
    intro hne_ok
    simp only [Bind.bind, Except.bind]
    -- `st.1.result ≠ .Ok true`, so either `.Err e` or `.Ok false`.
    rcases hres : st.1.result with (_ | _) | e
    · -- Still open (`Ok false`): consumed all of `rest`, stays in `Stage.Name, out = none`.
      have htn_all : tn.val = rest.val.length := hopen_all hres
      have hrest_len : rest.val.length = msg.val.length - m.offset.val := by rw [hrest_val]; simp
      let m1 : RM := { m with
        lengths := st.2.1,
        offset := core.num.Usize.saturating_add m.offset tn,
        scan := st.1,
        labels := st.2.2.1 }
      have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, m1) := by
        unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
        simp [hnr', lift, hres, Library.result_branch_ok, dns_message.ReadMessage.settle, m1]
      refine ⟨tn, m1, ?_, hopt, hsec, Or.inr ⟨ho, Or.inl hs,
        fun h => by have := congrArg UScalar.val h; simp [m1, ho1_val] at this; omega, by omega⟩⟩
      change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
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
        have hget_end : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            rest { start := tn } = ok (some (Slice.drop rest tn)) :=
          DnsData.get_from rest tn htn_le
        have hdrop_nil : (Slice.drop rest tn).val = [] := by
          simp [Slice.drop, htn_all]
        have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
            (Slice.drop rest tn) 0#usize = ok none := by
          simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hdrop_nil]
        have hnr0 : dns_message.NameScan.run m1.scan (Slice.drop rest tn) m1.offset m1.lengths m1.labels =
            ok (0#usize, m1.scan, m1.lengths, m1.labels) := by
          rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]
          simp [m1, hres, hg0]; cases hst1 : st.1; rw [hst1] at hres; simp at hres; subst hres; rfl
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
    · exact absurd hres hne_ok
    · -- Name error (`Err e`): settles to `Stage.Done, out = some (.Err e)`.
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
        have hlt_off := (DnsRData.nameScan_fold_props rest.val _ st hmax_rest (by rw [hrest_val]; exact hfold)).2.2 rfl
          (by intro hnil; rw [← hrest_val, hnil] at hfold; simp only [List.foldlM_nil, pure, ok.injEq] at hfold; rw [← hfold] at hres; simp at hres)
        simp only at hlt_off; omega
      have htn_val_nz : tn.val ≠ 0 := by omega
      have htn_ne0 : tn != 0#usize := by
        simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
      refine ⟨tn, m1, ?_, hopt, hsec, Or.inl ⟨e, rfl, rfl⟩⟩
      change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest = ok (tn, m1)
      unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift, hsat0_tn]
      exact DnsData.loop_out m1 rest tn (.Err e) rfl
  | ok rdn =>
    obtain ⟨qname, eN, tbl'⟩ := rdn
    rintro ⟨hres, heN, hrep'⟩
    have hbounds := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length m.offset.val h12 hprior qname eN tbl' hdn
    have htn_eq : m.offset.val + tn.val = eN := by omega
    have htn_pos : 0 < tn.val := by omega
    have htn_val_nz : tn.val ≠ 0 := by omega
    have htn_ne0 : tn != 0#usize := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
    let oN := core.num.Usize.saturating_add m.offset tn
    have hoN_val : oN.val = eN := by rw [ho1_val, htn_eq]
    have hscan_start : st.1.start = m.offset :=
      nameScan_fold_start _ _ st (by rw [← hrest_val]; exact hmax_rest) hfold
    let mQ : RM := { m with
      lengths := st.2.1,
      offset := oN,
      stage := .Question,
      «name» := { wire := { start := st.1.start, «end» := oN } },
      scan := st.1,
      labels := st.2.2.1 }
    have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, mQ) := by
      unfold dns_message.ReadMessage.run_name dns_message.ReadMessage.name_step
      simp [hnr', lift, hres, Library.result_branch_ok, hsec, dns_message.ReadMessage.settle, mQ, oN]
    have hstep1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest =
        DnsData.runLoop mQ rest tn true := by
      unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget0, dns_message.ReadMessage.run_stage, hs, hrn, htn_ne0, htn_val_nz, lift, hsat0_tn,
        DnsData.runLoop]
    have hdropQ : rest.val.drop tn.val = msg.val.drop eN := by
      simp [rest, Slice.drop, List.drop_drop, htn_eq]
    -- Now check whether 4 bytes remain after `eN` for QTYPE and QCLASS.
    by_cases h4 : eN + 4 > msg.val.length
    · simp only [Bind.bind, Except.bind, h4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      obtain ⟨tf, of, hf, fxf, htfv, hofv, -, -, -, hloopQ⟩ :=
        fixed_short_loop rest 4 (msg.val.drop eN) mQ tn (Or.inr (Or.inl ⟨rfl, rfl⟩)) ho
          (by simp [mQ, hhv]; omega) (by simp [mQ, hoN_val]; omega) hdropQ htn_le
      refine ⟨tf, { mQ with offset := of, fixed := fxf, «have» := hf },
        by rw [hstep1, hloopQ], hopt, hsec, Or.inr ⟨ho, Or.inr rfl,
          fun h => by have := congrArg UScalar.val h; simp [mQ, hoN_val] at hofv; simp at this; omega,
          by simp [htfv, htn_eq]; omega⟩⟩
    · simp only [Bind.bind, Except.bind, h4, ↓reduceIte, pure, Except.pure]
      have h4le : eN + 4 ≤ msg.val.length := by omega
      have hfullQ : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full mQ = ok false := by
        simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, mQ, ho]
      have hget_remQ := DnsData.get_from rest tn htn_le
      have hremQ_val : (Slice.drop rest tn).val = msg.val.drop eN := by simpa [Slice.drop] using hdropQ
      obtain ⟨fx4, hget_fx4, hfx4_val⟩ := DnsData.get_to (Slice.drop rest tn) 4#usize
        (by rw [hremQ_val]; simp; omega)
      have hfx4_eq : fx4.val = (msg.val.drop eN).take 4 := by rw [hfx4_val, hremQ_val]; rfl
      have hfx4_len : fx4.length = 4 := by simp [Slice.length, hfx4_eq]; omega
      have hfx4_at : ∀ i < 4, fx4.val[i]! = msg.val[eN + i]! := by
        intro i hi; rw [hfx4_eq, List.getElem!_eq_getElem?_getD, List.getElem?_take,
          ite_eq_left hi, List.getElem?_drop, List.getElem!_eq_getElem?_getD]
      have hlt0 : (0#usize).val < fx4.val.length := by rw [hfx4_eq]; simp; omega
      have hlt1 : (1#usize).val < fx4.val.length := by rw [hfx4_eq]; simp; omega
      obtain ⟨a1, ha1, _⟩ := Library.ok_of_spec (Array.update_spec mQ.fixed 0#usize (fx4.val[0]'hlt0) (by simp))
      obtain ⟨a2, ha2, _⟩ := Library.ok_of_spec (Array.update_spec a1 1#usize (fx4.val[1]'hlt1) (by simp))
      let oEnd := core.num.Usize.saturating_add oN 4#usize
      have hoEnd_val : oEnd.val = eN + 4 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hoN_val]; simp; omega
      let b0 := msg.val[eN]!
      let b1 := msg.val[eN + 1]!
      let b2 := msg.val[eN + 2]!
      let b3 := msg.val[eN + 3]!
      let qkind := core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1])
      let qcls := core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3])
      let qev : dns_message.Question := { «name» := mQ.name, kind := qkind, «class» := qcls }
      have hqkind_v : qkind.val = Dns.be16 wire(msg.val) eN := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val eN (by omega)]
      have hqcls_v : qcls.val = Dns.be16 wire(msg.val) (eN + 2) := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val (eN + 2) (by omega)]
      have hsplit4 : ∃ (arr4 : Std.Array U8 4#usize) (rest4 : Slice U8),
          fictionet_pz.split 4#usize fx4 = ok (some (arr4, rest4)) ∧
          arr4.val = [b0, b1, b2, b3] := by
        rw [Pz.split_eq, dite_eq_right (by simp [hfx4_len])]
        refine ⟨_, _, rfl, ?_⟩
        rw [Pz.headOf_val, hfx4_eq, List.take_take, show (4#usize : Usize).val = 4 by rfl, Nat.min_self]
        have h0 : eN < msg.val.length := by omega
        have h1 : eN + 1 < msg.val.length := by omega
        have h2 : eN + 2 < msg.val.length := by omega
        have h3 : eN + 3 < msg.val.length := by omega
        rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
            List.drop_eq_getElem_cons h1, List.take_succ_cons,
            List.drop_eq_getElem_cons h2, List.take_succ_cons,
            List.drop_eq_getElem_cons h3, List.take_succ_cons, List.take_zero]
        simp only [b0, b1, b2, b3, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]
      obtain ⟨arr4, rest4, hsp4, harr4⟩ := hsplit4
      have hidx : ∀ (i : Usize) (v : U8), arr4.val[i.val]? = some v →
          Array.index_usize arr4 i = ok v := by
        intro i v hi
        have hlt : i.val < arr4.val.length := by
          cases h : arr4.val[i.val]? <;> simp [h] at hi
          exact (List.getElem?_eq_some_iff.mp h).1
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec arr4 i (by simpa using hlt))
        rw [hx]; congr 1
        have := List.getElem?_eq_getElem hlt
        rw [hi] at this; simp at this; rw [hxv, this]
      have hi0 : Array.index_usize arr4 0#usize = ok b0 := hidx 0#usize b0 (by rw [harr4]; rfl)
      have hi1 : Array.index_usize arr4 1#usize = ok b1 := hidx 1#usize b1 (by rw [harr4]; rfl)
      have hi2 : Array.index_usize arr4 2#usize = ok b2 := hidx 2#usize b2 (by rw [harr4]; rfl)
      have hi3 : Array.index_usize arr4 3#usize = ok b3 := hidx 3#usize b3 (by rw [harr4]; rfl)
      let mPre : RM := { mQ with offset := oEnd, fixed := a2, «have» := 4#usize }
      obtain ⟨mFin, hcomp_call, hcomp⟩ := DnsRData.complete_spec mPre (.Question qev)
        (by simp [mPre, mQ, hsec]) (by simpa [mPre, mQ, hsec] using hcnt)
      have hrfQ : dns_message.ReadMessage.run_fixed mQ (Slice.drop rest tn) = ok (4#usize, mFin) := by
        unfold dns_message.ReadMessage.run_fixed
        simp only [dns_message.ReadMessage.fixed_size, mQ, hhv, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hget_fx4, bind_ok]
        have ha1' : Array.update m.fixed 0#usize (fx4.val[0]'hlt0) = ok a1 := ha1
        simp only [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt0,
          List.getElem?_eq_getElem hlt1, lift, bind_ok]
        unfold dns_message.ReadMessage.fixed_done
        simp [ha1', ha2, hsp4, hi0, hi1, hi2, hi3, lift]
        change (do
          let (result, self1) ← dns_message.ReadMessage.complete mPre (.Question qev)
          let self2 ← dns_message.ReadMessage.settle self1 result
          ok (4#usize, self2)) = ok (4#usize, mFin)
        rw [hcomp_call, bind_ok]; simp [dns_message.ReadMessage.settle]
      let tkF := core.num.Usize.saturating_add tn 4#usize
      have htkF_val : tkF.val = tn.val + 4 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
      obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
      have hrunF : DnsData.runLoop mQ rest tn true = ok (tkF, mFin) := by
        rw [DnsData.runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfullQ, hget_remQ, dns_message.ReadMessage.run_stage, mQ, hrfQ, lift, tkF]
        exact DnsData.loop_out mFin rest tkF _ hout'
      have hmkE : oEnd = DnsRData.mkUsize (eN + 4) :=
        UScalar.eq_of_val_eq (by rw [hoEnd_val, DnsRData.mkUsize_val _ (by omega)])
      have hcomp' : DnsRData.Completed { m with lengths := mFin.lengths, offset := DnsRData.mkUsize (eN + 4) }
          mFin (.Question qev) :=
        ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mPre, hmkE],
          by simp [hsc', mPre, hmkE], hhv', hopt', hout'⟩
      refine ⟨tkF, mFin, by rw [hstep1, hrunF], by omega, h4le,
        by rw [hl']; exact hrep',
        fun p hp => by have := hbounds.2.2 p hp; omega,
        by rw [hopt']; exact hopt,
        hhv',
        qev, ?_, ?_, ?_, ?_, hcomp'⟩
      · simp [qev, hqkind_v, Dns.bits]
        have : Dns.be16 wire(msg.val) eN < 2 ^ 16 := by
          rw [← hqkind_v]; scalar_tac
        omega
      · simp [qev, hqcls_v, Dns.bits]
        have : Dns.be16 wire(msg.val) (eN + 2) < 2 ^ 16 := by
          rw [← hqcls_v]; scalar_tac
        omega
      · simp [qev, mQ, hscan_start]
      · simp [qev, mQ, hoN_val]

/-! ## Record step (Sections 1, 2, 3) -/

theorem decodeRData_not_opt_err (M : Dns.Bytes) (opq : Bool) (tbl : Dns.Table)
    (fmt : Dns.RDataFormat) (s e : Nat) (err : Dns.DecodeError)
    (h : Dns.decodeRData M opq tbl fmt s e = .error err) :
    err.isOptProblem = false := by
  have hdn : ∀ t l p err', Dns.decodeName M t l p = .error err' → err'.isOptProblem = false := by
    intro t l p err' hd
    have hrl : ∀ n p' err'', l - p' = n → Dns.readLabels M t l p' = .error err'' → err''.isOptProblem = false := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro p' err'' hn hr
      by_cases hlt : p' < l
      · generalize hb : Dns.octet M p' = b
        by_cases h0 : b = 0
        · rw [DnsName.rl_root M t l p' hlt (by rw [hb, h0])] at hr; cases hr
        · by_cases h64 : b < 64
          · rw [DnsName.rl_label M t l p' b hlt hb h0 h64] at hr
            by_cases hfit : p' + 1 + b ≤ l
            · rw [ite_eq_left hfit] at hr
              cases hr2 : Dns.readLabels M t l (p' + 1 + b) with
              | ok _ => rw [hr2] at hr; simp [Bind.bind, Except.bind, pure, Except.pure] at hr
              | error e2 =>
                rw [hr2] at hr; simp [Bind.bind, Except.bind] at hr; subst hr
                exact ih (l - (p' + 1 + b)) (by omega) (p' + 1 + b) e2 rfl hr2
            · rw [ite_eq_right hfit] at hr; cases hr; rfl
          · by_cases h192 : 192 ≤ b
            · rw [DnsName.rl_ptr M t l p' b hlt hb h192] at hr
              by_cases hfit : p' + 2 ≤ l
              · rw [ite_eq_left hfit] at hr
                cases hlu : List.lookup ((b - 192) * 256 + Dns.octet M (p' + 1)) t with
                | none => rw [hlu] at hr; cases hr; rfl
                | some _ => rw [hlu] at hr; cases hr
              · rw [ite_eq_right hfit] at hr; cases hr; rfl
            · obtain ⟨e0, he0⟩ := DnsName.rl_ext M t l p' b hlt hb (by omega) (by omega)
              rw [he0] at hr; cases hr
              unfold Dns.readLabels at he0
              simp only [hlt, ↓reduceDIte, hb, h0, show ¬ b < 64 by omega, show ¬ 192 ≤ b by omega,
                ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at he0
              split_ifs at he0 <;> (cases he0; rfl)
      · rw [Dns.readLabels] at hr; simp [hlt, throw, throwThe, MonadExceptOf.throw] at hr; subst hr; rfl
    rw [DnsName.decodeName_eq] at hd
    cases hr : Dns.readLabels M t l p with
    | error e0 => rw [hr] at hd; simp [Bind.bind, Except.bind] at hd; subst hd; exact hrl _ p e0 rfl hr
    | ok r =>
      rw [hr] at hd; simp [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
      split_ifs at hd; cases hd; rfl
  have hcs : ∀ l p err', Dns.decodeCharString M l p = .error err' → err'.isOptProblem = false := by
    intro l p err' hc; unfold Dns.decodeCharString at hc
    split_ifs at hc; cases hc; rfl
  have hcss : ∀ n p err', e - p = n → Dns.decodeCharStrings M e p = .error err' → err'.isOptProblem = false := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p err' hn hc
    rw [Dns.decodeCharStrings] at hc
    by_cases hpe : p < e
    · rw [dite_eq_left hpe] at hc
      by_cases hfit : p + 1 + Dns.octet M p ≤ e
      · rw [ite_eq_left hfit] at hc
        cases hc2 : Dns.decodeCharStrings M e (p + 1 + Dns.octet M p) with
        | ok _ => rw [hc2] at hc; cases hc
        | error e2 =>
          rw [hc2] at hc; simp only [Except.error.injEq] at hc; subst hc
          exact ih (e - (p + 1 + Dns.octet M p)) (by omega) _ e2 rfl hc2
      · rw [ite_eq_right hfit] at hc; cases hc; rfl
    · rw [dite_eq_right hpe] at hc; cases hc
  have hdn_n : ∀ comp k p t err', Dns.decodeRDataNames M comp e k p t = .error err' → err'.isOptProblem = false := by
    intro comp k; induction k with
    | zero => intro p t err' h'; simp [Dns.decodeRDataNames, pure, Except.pure] at h'
    | succ k ih =>
      intro p t err' h'
      simp only [Dns.decodeRDataNames, Bind.bind, Except.bind] at h'
      cases h1 : Dns.decodeName M (if comp then t else []) e p with
      | error e1 => rw [h1] at h'; simp at h'; subst h'; exact hdn _ e p e1 h1
      | ok r1 =>
        obtain ⟨_, p1, t1⟩ := r1
        rw [h1] at h'; simp only at h'
        cases h2 : Dns.decodeRDataNames M comp e k p1 (if comp then t1 else t1 ++ t) with
        | ok _ => rw [h2] at h'; simp [pure, Except.pure] at h'
        | error e2 => rw [h2] at h'; simp at h'; subst h'; exact ih _ _ e2 h2
  have hext_lay : ∀ err', Dns.extensionLayout M fmt s e = .error err' → err'.isOptProblem = false := by
    intro err' hlay
    unfold Dns.extensionLayout at hlay
    cases fmt with
    | caa | a6 =>
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hlay
      split_ifs at hlay; cases hlay; rfl
    | naptr =>
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hlay
      split_ifs at hlay
      · cases hlay; rfl
      · cases h1 : Dns.decodeCharString M e (s + 4) with
        | error e1 => rw [h1] at hlay; simp at hlay; subst hlay; exact hcs e (s + 4) e1 h1
        | ok r1 =>
          rw [h1] at hlay; simp only at hlay
          cases h2 : Dns.decodeCharString M e r1.2 with
          | error e2 => rw [h2] at hlay; simp at hlay; subst hlay; exact hcs e r1.2 e2 h2
          | ok r2 =>
            rw [h2] at hlay; simp only at hlay
            cases h3 : Dns.decodeCharString M e r2.2 with
            | error e3 => rw [h3] at hlay; simp at hlay; subst hlay; exact hcs e r2.2 e3 h3
            | ok _ => rw [h3] at hlay; simp at hlay
    | _ =>
      simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hlay
      cases hlay <;> rfl
  have hext : ∀ leg err', Dns.decodeExtension M leg tbl fmt s e = .error err' → err'.isOptProblem = false := by
    intro leg err' he
    unfold Dns.decodeExtension at he
    cases hlay : Dns.extensionLayout M fmt s e with
    | error e0 =>
      rw [hlay] at he; simp [Bind.bind, Except.bind] at he; subst he
      exact hext_lay e0 hlay
    | ok lay =>
      obtain ⟨pref, ncnt⟩ := lay
      rw [hlay] at he
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
      by_cases hgt : s + pref > e
      · rw [ite_eq_left hgt] at he; cases he; rfl
      · rw [ite_eq_right hgt] at he
        cases h1 : Dns.decodeRDataNames M (leg && fmt.legacy) e ncnt (s + pref) tbl with
        | error e1 => rw [h1] at he; simp at he; subst he; exact hdn_n _ _ _ _ e1 h1
        | ok r1 =>
          rw [h1] at he; simp only at he
          cases fmt <;> (
            simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
            repeat split_ifs at he
            all_goals (try (cases he; try rfl)))
  cases fmt with
  | a | aaaa | wks =>
    simp only [Dns.decodeRData, Dns.expectEnd, Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h; cases h; rfl
  | null | unknown =>
    simp [Dns.decodeRData, pure, Except.pure] at h
  | ns | md | mf | cname | mb | mg | mr | ptr =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e s e1 h1
    | ok r1 =>
      rw [h1] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split_ifs at h; cases h; rfl
  | mx =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h
    · cases h; rfl
    · cases h1 : Dns.decodeName M tbl e (s + 2) with
      | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e (s + 2) e1 h1
      | ok r1 =>
        rw [h1] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | minfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e s e1 h1
    | ok r1 =>
      obtain ⟨_, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeName M t1 e p1 with
      | error e2 => rw [h2] at h; simp at h; subst h; exact hdn _ e p1 e2 h2
      | ok r2 =>
        rw [h2] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | soa =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hdn _ e s e1 h1
    | ok r1 =>
      obtain ⟨_, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeName M t1 e p1 with
      | error e2 => rw [h2] at h; simp at h; subst h; exact hdn _ e p1 e2 h2
      | ok r2 =>
        rw [h2] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | hinfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeCharString M e s with
    | error e1 => rw [h1] at h; simp at h; subst h; exact hcs e s e1 h1
    | ok r1 =>
      obtain ⟨_, p1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeCharString M e p1 with
      | error e2 => rw [h2] at h; simp at h; subst h; exact hcs e p1 e2 h2
      | ok r2 =>
        rw [h2] at h; simp [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        split_ifs at h; cases h; rfl
  | txt =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h
    · cases h; rfl
    · cases h1 : Dns.decodeCharStrings M e s with
      | ok _ => rw [h1] at h; simp at h
      | error e1 => rw [h1] at h; simp at h; subst h; exact hcss (e - s) s e1 rfl h1
  | _ => exact hext _ err h

theorem decodeRData_prior (M : Dns.Bytes) (opq : Bool) (tbl : Dns.Table)
    (fmt : Dns.RDataFormat) (s e : Nat) (h12 : 12 ≤ s) (hle_se : s ≤ e)
    (hprior : DnsRData.Prior tbl s)
    (rd : Dns.RData) (tbl' : Dns.Table)
    (h : Dns.decodeRData M opq tbl fmt s e = .ok (rd, tbl')) :
    DnsRData.Prior tbl' e := by
  have hdn_n : ∀ comp k p t ns q t', 12 ≤ p → p ≤ e → DnsRData.Prior t p →
      Dns.decodeRDataNames M comp e k p t = .ok (ns, q, t') →
      p ≤ q ∧ q ≤ e ∧ DnsRData.Prior t' q := by
    intro comp k; induction k with
    | zero =>
      intro p t ns q t' _ hpe hpr h'
      simp [Dns.decodeRDataNames, pure, Except.pure] at h'
      obtain ⟨-, rfl, rfl⟩ := h'
      exact ⟨le_refl _, hpe, hpr⟩
    | succ k ih =>
      intro p t ns q t' h12p _ hpr h'
      simp only [Dns.decodeRDataNames, Bind.bind, Except.bind] at h'
      cases h1 : Dns.decodeName M (if comp then t else []) e p with
      | error _ => rw [h1] at h'; simp at h'
      | ok r1 =>
        obtain ⟨n1, p1, t1⟩ := r1
        rw [h1] at h'; simp only at h'
        have hb1 := DnsRData.decodeName_bounds M (if comp then t else []) e p h12p
          (fun x hx => by cases comp <;> simp at hx; exact hpr x hx) n1 p1 t1 h1
        have hpr1 : DnsRData.Prior (if comp then t1 else t1 ++ t) p1 := by
          intro x hx; cases comp with
          | true => exact hb1.2.2 x hx
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hx
            rcases hx with hx | hx
            · exact hb1.2.2 x hx
            · have := hpr x hx; omega
        cases h2 : Dns.decodeRDataNames M comp e k p1 (if comp then t1 else t1 ++ t) with
        | error _ => rw [h2] at h'; simp at h'
        | ok r2 =>
          obtain ⟨ns2, q2, t2⟩ := r2
          rw [h2] at h'; simp [pure, Except.pure] at h'
          obtain ⟨-, rfl, rfl⟩ := h'
          have hb2 := ih p1 (if comp then t1 else t1 ++ t) ns2 q2 t2 (by omega) hb1.2.1 hpr1 h2
          exact ⟨by omega, hb2.2.1, hb2.2.2⟩
  have hext_prior : ∀ leg, Dns.decodeExtension M leg tbl fmt s e = .ok (rd, tbl') →
      DnsRData.Prior tbl' e := by
    intro leg he
    unfold Dns.decodeExtension at he
    cases hlay : Dns.extensionLayout M fmt s e with
    | error _ => rw [hlay] at he; simp [Bind.bind, Except.bind] at he
    | ok lay =>
      obtain ⟨pref, ncnt⟩ := lay
      rw [hlay] at he
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
      by_cases hgt : s + pref > e
      · rw [ite_eq_left hgt] at he; cases he
      · rw [ite_eq_right hgt] at he
        cases h1 : Dns.decodeRDataNames M (leg && fmt.legacy) e ncnt (s + pref) tbl with
        | error _ => rw [h1] at he; simp at he
        | ok r1 =>
          obtain ⟨ns, q, t1⟩ := r1
          rw [h1] at he; simp only at he
          have htbl : t1 = tbl' := by
            cases fmt <;> (
              simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at he
              repeat split_ifs at he
              all_goals first | rfl | (cases he; rfl))
          subst htbl
          have hb := hdn_n (leg && fmt.legacy) ncnt (s + pref) tbl ns q t1
            (by omega) (by omega) (fun p hp => by have := hprior p hp; omega) h1
          exact fun p hp => by have := hb.2.2 p hp; omega
  cases fmt with
  | a =>
    simp only [Dns.decodeRData, Dns.expectEnd, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he4 : s + 4 = e
    · rw [ite_eq_left he4] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
    · rw [ite_eq_right he4] at h; cases h
  | aaaa =>
    simp only [Dns.decodeRData, Dns.expectEnd, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he16 : s + 16 = e
    · rw [ite_eq_left he16] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
    · rw [ite_eq_right he16] at h; cases h
  | wks =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases he5 : s + 5 > e
    · rw [ite_eq_left he5] at h; cases h
    · rw [ite_eq_right he5] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
  | null | unknown =>
    simp only [Dns.decodeRData, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
  | hinfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeCharString M e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeCharString M e r1.2 with
      | error _ => rw [h2] at h; simp at h
      | ok r2 =>
        rw [h2] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : r2.2 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
        · rw [ite_eq_right hpe] at h; cases h
  | txt =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hse : s = e
    · rw [ite_eq_left hse] at h; cases h
    · rw [ite_eq_right hse] at h
      cases h1 : Dns.decodeCharStrings M e s with
      | error _ => rw [h1] at h; simp at h
      | ok r1 =>
        rw [h1] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact fun p hp => by have := hprior p hp; omega
  | ns | md | mf | cname | mb | mg | mr | ptr =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      obtain ⟨n1, p1, t1⟩ := r1
      rw [h1] at h
      simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      by_cases hpe : p1 = e
      · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rw [← hpe]; exact (DnsRData.decodeName_bounds M tbl e s h12 hprior n1 p1 t1 h1).2.2
      · rw [ite_eq_right hpe] at h; cases h
  | mx =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    by_cases hs2 : s + 2 > e
    · rw [ite_eq_left hs2] at h; cases h
    · rw [ite_eq_right hs2] at h
      cases h1 : Dns.decodeName M tbl e (s + 2) with
      | error _ => rw [h1] at h; simp at h
      | ok r1 =>
        obtain ⟨n1, p1, t1⟩ := r1
        rw [h1] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : p1 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [← hpe]
          exact (DnsRData.decodeName_bounds M tbl e (s + 2) (by omega)
            (fun p hp => by have := hprior p hp; omega) n1 p1 t1 h1).2.2
        · rw [ite_eq_right hpe] at h; cases h
  | minfo =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      obtain ⟨n1, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      have hb1 := DnsRData.decodeName_bounds M tbl e s h12 hprior n1 p1 t1 h1
      cases h2 : Dns.decodeName M t1 e p1 with
      | error _ => rw [h2] at h; simp at h
      | ok r2 =>
        obtain ⟨n2, p2, t2⟩ := r2
        rw [h2] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : p2 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [← hpe]
          exact (DnsRData.decodeName_bounds M t1 e p1 (by omega) hb1.2.2 n2 p2 t2 h2).2.2
        · rw [ite_eq_right hpe] at h; cases h
  | soa =>
    simp only [Dns.decodeRData, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeName M tbl e s with
    | error _ => rw [h1] at h; simp at h
    | ok r1 =>
      obtain ⟨n1, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      have hb1 := DnsRData.decodeName_bounds M tbl e s h12 hprior n1 p1 t1 h1
      cases h2 : Dns.decodeName M t1 e p1 with
      | error _ => rw [h2] at h; simp at h
      | ok r2 =>
        obtain ⟨n2, p2, t2⟩ := r2
        rw [h2] at h
        simp only [Dns.expectEnd, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        by_cases hpe : p2 + 20 = e
        · rw [ite_eq_left hpe] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have hb2 := DnsRData.decodeName_bounds M t1 e p1 (by omega) hb1.2.2 n2 p2 t2 h2
          exact fun p hp => by have := hb2.2.2 p hp; omega
        · rw [ite_eq_right hpe] at h; cases h
  | _ => exact hext_prior opq h


end DnsMessage
