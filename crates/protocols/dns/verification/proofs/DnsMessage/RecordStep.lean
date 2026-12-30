import DnsMessage.RecordStepHead
import DnsMessage.Located

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


/-- One record step from `Stage.Name`, `section ∈ {1, 2, 3}`, `have = 0`, `out = none`.
Connects `ReadMessage::run` directly to `Dns.decodeRecord` and `ReadMessage::opt_present`. -/
theorem record_step (msg : Slice U8) (m : RM) (tbl : Dns.Table)
    (hrep : DnsRData.TableRep m.lengths tbl) (hprior : DnsRData.Prior tbl m.offset.val)
    (hplaced : Placed wire(msg.val) tbl m.offset.val)
    (h12 : 12 ≤ m.offset.val) (hle : m.offset.val ≤ msg.val.length)
    (hmax : msg.val.length + 65600 ≤ Usize.max)
    (hs : m.stage = .Name) (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (hscan : m.scan = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩)
    (hhv : m.have = 0#usize) (ho : m.out = none) :
    ∃ t m', dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m (Slice.drop msg m.offset) =
        ok (t, m') ∧
      match Dns.decodeRecord wire(msg.val) true tbl m.offset.val with
      | .ok (.opt o, e, tbl') =>
        (m.section.val ≠ 3 →
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            dns_message.ReadMessage.opt_present m' = ok true) ∧
        (m.section.val = 3 → m.opt_seen = true →
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            dns_message.ReadMessage.opt_present m' = ok true) ∧
        (m.section.val = 3 → m.opt_seen = false →
          m.offset.val + t.val = e ∧ e ≤ msg.val.length ∧
          DnsRData.TableRep m'.lengths tbl' ∧ DnsRData.Prior tbl' e ∧
          m'.opt_seen = true ∧ m'.have = 0#usize ∧
          ∃ rec : dns_message.Record,
            rec.kind = 41#u16 ∧ rec.class.val = o.udpPayloadSize.val ∧
            rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
            rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
            (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
            rec.ttl.val % 2 ^ 15 = o.z.val ∧
            Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options ∧
            DnsRData.Completed { m with lengths := m'.lengths, offset := DnsRData.mkUsize e, opt_seen := true }
              m' (.Record .Additional rec))
      | .ok (.rr r, e, tbl') =>
        m.offset.val + t.val = e ∧ e ≤ msg.val.length ∧
        DnsRData.TableRep m'.lengths tbl' ∧ DnsRData.Prior tbl' e ∧
        m'.opt_seen = m.opt_seen ∧ m'.have = 0#usize ∧
        ∃ rec : dns_message.Record,
          rec.kind.val = r.type.val ∧ rec.class.val = r.rclass.val ∧
          rec.ttl.val = r.ttlRaw.val ∧ rec.kind ≠ 41#u16 ∧ Located msg rec r ∧
          DnsRData.Completed { m with lengths := m'.lengths, offset := DnsRData.mkUsize e }
            m' (.Record (DnsRData.secOf m.section.val) rec)
      | .error err =>
        ((∃ err', m'.out = some (.Err err') ∧ m'.stage = .Done) ∨
         (m'.out = none ∧ (m'.stage = .Name ∨ m'.stage = .Record ∨ m'.stage = .Data) ∧
          m'.offset ≠ 0#usize ∧ m.offset.val + t.val = msg.val.length)) ∧
        dns_message.ReadMessage.opt_present m' = ok (
          m.opt_seen || err.isOptProblem ||
          match Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val with
          | .ok (_, e, _) => e + 2 ≤ msg.val.length && Dns.be16 wire(msg.val) e == 41
          | .error _ => false) := by
  let rest := Slice.drop msg m.offset
  have hrest_val : rest.val = (msg.val.drop m.offset.val).take (msg.val.length - m.offset.val) := by
    simp [rest, Slice.drop]
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    simp [DnsData.full_eq, hs, ho]
  have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      rest { start := 0#usize } = ok (some rest) := by
    have := DnsData.get_from rest 0#usize (by simp)
    have hd : Slice.drop rest 0#usize = rest := by apply Slice.ext; simp [Slice.drop]
    rwa [hd] at this
  have hsec_ne0 : m.section ≠ 0#usize := fun h => by rw [h] at hs1; simp at hs1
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
  simp only [DnsName.tblRead, DnsName.extra, List.append_nil] at hout
  unfold Dns.decodeRecord
  simp only [List.length_map]
  revert hout
  cases hdn : Dns.decodeName wire(msg.val) tbl msg.val.length m.offset.val with
  | error errN =>
    intro hne_ok
    have hnot_opt : errN.isOptProblem = false :=
      DnsMessageInternal.decodeName_err_not_opt_problem msg tbl m.offset.val errN hdn
    simp only [Bind.bind, Except.bind, hnot_opt, Bool.or_false]
    rcases hres : st.1.result with (_ | _) | e
    · obtain ⟨t, m', hrun, hcut, hopt⟩ := DnsMessageInternal.record_step_name_err_open msg m
        hs ho hhv rest hrest_val hfull hget0 st tn hnr' htn_le ho1_val hsat0_tn hres
        (hopen_all hres) hle h12
      exact ⟨t, m', hrun, Or.inr hcut, hopt⟩
    · exact absurd hres hne_ok
    · obtain ⟨t, m', hrun, ⟨err, hst, hout'⟩, hopt⟩ := DnsMessageInternal.record_step_name_err_fail msg m
        hs ho hhv rest hrest_val hfull hget0 hmax_rest st (by rw [hscan]; exact hfold) tn
        hnr' hst_off hsat0_tn hscan e hres
      exact ⟨t, m', hrun, Or.inl ⟨err, hout', hst⟩, hopt⟩
  | ok rdn =>
    obtain ⟨rname, eN, tbl'⟩ := rdn
    rintro ⟨hres, heN, hrep'⟩
    have hbounds := DnsRData.decodeName_bounds wire(msg.val) tbl msg.val.length m.offset.val h12 hprior rname eN tbl' hdn
    have htn_eq : m.offset.val + tn.val = eN := by omega
    have htn_pos : 0 < tn.val := by omega
    have htn_val_nz : tn.val ≠ 0 := by omega
    have htn_ne0 : tn != 0#usize := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at htn_pos; simp at htn_pos
    let oN := core.num.Usize.saturating_add m.offset tn
    have hoN_val : oN.val = eN := by rw [ho1_val, htn_eq]
    have hscan_start : st.1.start = m.offset :=
      nameScan_fold_start _ _ st (by rw [← hrest_val]; exact hmax_rest) hfold
    let mR : RM := { m with
      lengths := st.2.1,
      offset := oN,
      stage := .Record,
      «name» := { wire := { start := st.1.start, «end» := oN } },
      scan := st.1,
      labels := st.2.2.1 }
    have hrn : dns_message.ReadMessage.run_name m rest = ok (tn, mR) := by
      simp only [DnsMessage.run_name_eq, DnsMessage.name_step_eq]
      simp [hnr', lift, hres, Library.result_branch_ok, hsec_ne0,
        DnsData.settle_eq, mR, oN]
    have hstep1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m rest =
        DnsData.runLoop mR rest tn true := by
      simp only [DnsData.run_eq]
      rw [DnsData.run_loop_eq]
      simp [hfull, hget0, DnsData.run_stage_eq, hs, hrn, htn_ne0, htn_val_nz,
        hsat0_tn, DnsData.runLoop]
    have hdropR : rest.val.drop tn.val = msg.val.drop eN := by
      simp [rest, Slice.drop, List.drop_drop, htn_eq]
    -- Check whether 10 fixed bytes remain after `eN`.
    by_cases h10 : eN + 10 > msg.val.length
    · simp only [Bind.bind, Except.bind, h10, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        Dns.DecodeError.isOptProblem, Bool.or_false]
      obtain ⟨tf, of, hf, fxf, htfv, hofv, hhfv, -, hnew, hloopR⟩ :=
        fixed_short_loop rest 10 (msg.val.drop eN) mR tn (Or.inr (Or.inr ⟨rfl, rfl⟩)) ho
          (by simp [mR, hhv]; omega) (by simp [mR, hoN_val]; omega) hdropR htn_le
      refine ⟨tf, { mR with offset := of, fixed := fxf, «have» := hf },
        by rw [hstep1, hloopR],
        Or.inr ⟨ho, Or.inr (Or.inl rfl),
          fun h => by have := congrArg UScalar.val h; simp [mR, hoN_val] at hofv; simp at this; omega,
          by simp [htfv, htn_eq]; omega⟩, ?_⟩
      rw [opt_present_eq]
      have hsec_ne0b : (m.section != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact hsec_ne0 (by simp [h])
      simp only [mR, hsec_ne0b, Bool.true_and]
      have hhf_eq : hf.val = msg.val.length - eN := by simp [hhfv, mR, hhv, List.length_drop]
      by_cases h2 : eN + 2 ≤ msg.val.length
      · have hge2 : 2 ≤ hf.val := by omega
        have hlenf : fxf.val.length = 12 := by simp
        have hf0 : fxf.val[0]'(by omega) = msg.val[eN]! := by
          have := hnew 0 (by simp; omega)
          simpa [mR, hhv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < fxf.val.length)] using this
        have hf1 : fxf.val[1]'(by omega) = msg.val[eN + 1]! := by
          have := hnew 1 (by simp; omega)
          simpa [mR, hhv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < fxf.val.length)] using this
        have hbe := DnsFraming.be16_at msg.val eN h2
        have hiff : (fxf.val[0]'(by omega) = 0#u8 ∧ fxf.val[1]'(by omega) = 41#u8) ↔ Dns.be16 wire(msg.val) eN = 41 := by
          rw [hf0, hf1, hbe, be16_eq_41_iff]
        congr 1; simp only [hge2, h2, decide_true, Bool.true_and, Dns.RRType.opt,
          List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < fxf.val.length),
          List.getElem?_eq_getElem (by omega : 1 < fxf.val.length), Option.getD_some]
        by_cases h41 : Dns.be16 wire(msg.val) eN = 41
        · obtain ⟨ha, hb⟩ := hiff.mpr h41; simp [h41, ha, hb]
        · have hnot : ¬ (fxf.val[0]'(by omega) = 0#u8 ∧ fxf.val[1]'(by omega) = 41#u8) := fun h => h41 (hiff.mp h)
          by_cases ha : fxf.val[0]'(by omega) = 0#u8
          · have hb : fxf.val[1]'(by omega) ≠ 41#u8 := fun hb => hnot ⟨ha, hb⟩
            simp [h41, ha, hb]
          · simp [h41, ha]
      · have hlt2 : ¬ 2 ≤ hf.val := by omega
        simp [hlt2, h2]
    · simp only [Bind.bind, Except.bind, h10, ↓reduceIte]
      have h10le : eN + 10 ≤ msg.val.length := by omega
      have hfullR : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full mR = ok false := by
        simp [DnsData.full_eq, mR, ho]
      have hget_remR := DnsData.get_from rest tn htn_le
      have hremR_val : (Slice.drop rest tn).val = msg.val.drop eN := by simpa [Slice.drop] using hdropR
      obtain ⟨fx10, hget_fx10, hfx10_val⟩ := DnsData.get_to (Slice.drop rest tn) 10#usize
        (by rw [hremR_val]; simp; omega)
      have hfx10_eq : fx10.val = (msg.val.drop eN).take 10 := by rw [hfx10_val, hremR_val]; rfl
      have hfx10_len : fx10.length = 10 := by simp [Slice.length, hfx10_eq]; omega
      have hlt0 : (0#usize).val < fx10.val.length := by rw [hfx10_eq]; simp; omega
      have hlt1 : (1#usize).val < fx10.val.length := by rw [hfx10_eq]; simp; omega
      have hfx10_0 : fx10.val[0]'hlt0 = msg.val[eN]! := by
        simp [hfx10_eq, List.getElem!_eq_getElem?_getD, show eN < msg.val.length by omega]
      have hfx10_1 : fx10.val[1]'hlt1 = msg.val[eN + 1]! := by
        simp [hfx10_eq, List.getElem!_eq_getElem?_getD, show eN + 1 < msg.val.length by omega]
      obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Array.update_spec mR.fixed 0#usize (fx10.val[0]'hlt0) (by simp))
      obtain ⟨a2, ha2, ha2v⟩ := Library.ok_of_spec (Array.update_spec a1 1#usize (fx10.val[1]'hlt1) (by simp))
      have ha2_0 : a2.val[0]! = msg.val[eN]! := by
        have hlen12 : mR.fixed.val.length = 12 := by simp
        simp [ha2v, ha1v, List.getElem!_eq_getElem?_getD, hlen12, hfx10_0]
      have ha2_1 : a2.val[1]! = msg.val[eN + 1]! := by
        have hlen12 : a1.val.length = 12 := by simp
        simp [ha2v, List.getElem!_eq_getElem?_getD, hlen12, hfx10_1]
      let oS := core.num.Usize.saturating_add oN 10#usize
      have hoS_val : oS.val = eN + 10 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hoN_val]; simp; omega
      let b0 := msg.val[eN]!
      let b1 := msg.val[eN + 1]!
      let b2 := msg.val[eN + 2]!
      let b3 := msg.val[eN + 3]!
      let b4 := msg.val[eN + 4]!
      let b5 := msg.val[eN + 5]!
      let b6 := msg.val[eN + 6]!
      let b7 := msg.val[eN + 7]!
      let b8 := msg.val[eN + 8]!
      let b9 := msg.val[eN + 9]!
      let kind := core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1])
      let cls := core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3])
      let ttl := core.num.U32.from_be_bytes (Array.make 4#usize [b4, b5, b6, b7])
      let rdlen := core.num.U16.from_be_bytes (Array.make 2#usize [b8, b9])
      have hkind_v : kind.val = Dns.be16 wire(msg.val) eN := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val eN (by omega)]
      have hcls_v : cls.val = Dns.be16 wire(msg.val) (eN + 2) := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val (eN + 2) (by omega)]
      have httl_v : ttl.val = Dns.be32 wire(msg.val) (eN + 4) := by
        rw [Pz.be32_val, be32_at msg.val (eN + 4) (by omega)]
      have hrdlen_v : rdlen.val = Dns.be16 wire(msg.val) (eN + 8) := by
        rw [Pz.be16_val, DnsFraming.be16_at msg.val (eN + 8) (by omega)]
      have hsplit10 : ∃ (arr10 : Std.Array U8 10#usize) (rest10 : Slice U8),
          fictionet_pz.split 10#usize fx10 = ok (some (arr10, rest10)) ∧
          arr10.val = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
        rw [Pz.split_eq, dite_eq_right (by simp [hfx10_len])]
        refine ⟨_, _, rfl, ?_⟩
        rw [Pz.headOf_val, hfx10_eq, List.take_take, show (10#usize : Usize).val = 10 by rfl, Nat.min_self]
        have hlt : ∀ j < 10, eN + j < msg.val.length := fun j hj => by omega
        have hb_eq : ∀ j (hj : j < 10), msg.val[eN + j]'(hlt j hj) = msg.val[eN + j]! := fun j hj => by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (hlt j hj)]
        apply List.ext_getElem (by
          rw [List.length_take, List.length_drop]
          change min 10 (msg.val.length - eN) = 10; omega)
        intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        simp only [List.length_cons, List.length_nil] at hj2
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hb_eq 0 (by decide)
        · exact hb_eq 1 (by decide)
        · exact hb_eq 2 (by decide)
        · exact hb_eq 3 (by decide)
        · exact hb_eq 4 (by decide)
        · exact hb_eq 5 (by decide)
        · exact hb_eq 6 (by decide)
        · exact hb_eq 7 (by decide)
        · exact hb_eq 8 (by decide)
        · exact hb_eq 9 (by decide)
      obtain ⟨arr10, rest10, hsp10, harr10⟩ := hsplit10
      have hidx : ∀ (i : Usize) (v : U8), arr10.val[i.val]? = some v →
          Array.index_usize arr10 i = ok v := by
        intro i v hi
        have hlt : i.val < arr10.val.length := by
          cases h : arr10.val[i.val]? <;> simp [h] at hi
          exact (List.getElem?_eq_some_iff.mp h).1
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec arr10 i (by simpa using hlt))
        rw [hx]; congr 1
        have := List.getElem?_eq_getElem hlt
        rw [hi] at this; simp at this; rw [hxv, this]
      have hi0 : Array.index_usize arr10 0#usize = ok b0 := hidx 0#usize b0 (by rw [harr10]; rfl)
      have hi1 : Array.index_usize arr10 1#usize = ok b1 := hidx 1#usize b1 (by rw [harr10]; rfl)
      have hi2 : Array.index_usize arr10 2#usize = ok b2 := hidx 2#usize b2 (by rw [harr10]; rfl)
      have hi3 : Array.index_usize arr10 3#usize = ok b3 := hidx 3#usize b3 (by rw [harr10]; rfl)
      have hi4 : Array.index_usize arr10 4#usize = ok b4 := hidx 4#usize b4 (by rw [harr10]; rfl)
      have hi5 : Array.index_usize arr10 5#usize = ok b5 := hidx 5#usize b5 (by rw [harr10]; rfl)
      have hi6 : Array.index_usize arr10 6#usize = ok b6 := hidx 6#usize b6 (by rw [harr10]; rfl)
      have hi7 : Array.index_usize arr10 7#usize = ok b7 := hidx 7#usize b7 (by rw [harr10]; rfl)
      have hi8 : Array.index_usize arr10 8#usize = ok b8 := hidx 8#usize b8 (by rw [harr10]; rfl)
      have hi9 : Array.index_usize arr10 9#usize = ok b9 := hidx 9#usize b9 (by rw [harr10]; rfl)
      have hrd_u16 : rdlen.val < 2 ^ 16 := by scalar_tac
      have hrd_us : (core.convert.num.FromUsizeU16.from rdlen).val = rdlen.val :=
        core.convert.num.FromUsizeU16.from_val_eq rdlen
      have hrend_max : eN + 10 + rdlen.val + 32 ≤ Usize.max := by omega
      obtain ⟨oE, hoE, hoEv⟩ : ∃ oE : Usize,
          Usize.checked_add oS (core.convert.num.FromUsizeU16.from rdlen) = some oE ∧
          oE.val = eN + 10 + rdlen.val := by
        have hsp := Usize.checked_add_bv_spec oS (core.convert.num.FromUsizeU16.from rdlen)
        cases hca : Usize.checked_add oS (core.convert.num.FromUsizeU16.from rdlen) with
        | none => rw [hca] at hsp; simp only at hsp; omega
        | some v => rw [hca] at hsp; exact ⟨v, rfl, by omega⟩
      let rec0 : dns_message.Record :=
        { «name» := mR.name, kind := kind, «class» := cls, ttl := ttl,
          data := { start := oS, «end» := oE } }
      let mBase : RM := { mR with offset := oS, fixed := a2, «have» := 10#usize, record := rec0 }
      let tk10 := core.num.Usize.saturating_add tn 10#usize
      have htk10_val : tk10.val = tn.val + 10 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
      have htk10_le : tk10.val ≤ rest.val.length := by
        rw [hrest_val]; simp; omega
      have hdrop10 : rest.val.drop tk10.val = msg.val.drop (eN + 10) := by
        rw [hrest_val, List.take_of_length_le (by simp), List.drop_drop, htk10_val]
        congr 1; omega
      have hkind_41_iff : (a2.val[0]! = 0#u8 ∧ a2.val[1]! = 41#u8) ↔ kind = 41#u16 := by
        rw [ha2_0, ha2_1, ← be16_eq_41_iff, ← DnsFraming.be16_at msg.val eN (by omega), ← hkind_v]
        constructor
        · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
        · intro h; rw [h]; rfl
      -- Common helper for `run_fixed` on `mR` up to `fixed_done`.
      have hrf_to_done : ∀ (rF : core.result.Result Unit dns_message.Error) (mD : RM),
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
            ok (rF, mD) →
          ∃ mS, dns_message.ReadMessage.settle mD rF = ok mS ∧
            dns_message.ReadMessage.run_fixed mR (Slice.drop rest tn) = ok (10#usize, mS) := by
        intro rF mD hfd
        have hset : ∃ mS, dns_message.ReadMessage.settle mD rF = ok mS := by
          cases rF with
          | Ok _ => exact ⟨mD, by simp [DnsData.settle_eq]⟩
          | Err err => exact ⟨{ mD with stage := .Done, out := some (.Err err) },
              by simp [DnsData.settle_eq]⟩
        obtain ⟨mS, hms⟩ := hset
        refine ⟨mS, hms, ?_⟩
        simp only [DnsMessage.run_fixed_eq]
        simp only [DnsMessage.fixed_size_eq, mR, hhv, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hget_fx10, bind_ok]
        have ha1' : Array.update m.fixed 0#usize (fx10.val[0]'hlt0) = ok a1 := ha1
        simp only [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt0,
          List.getElem?_eq_getElem hlt1, lift, bind_ok]
        simp only [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
          ha1', ha2, bind_ok]
        change (do
          let (result, self1) ← dns_message.ReadMessage.fixed_done
            { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10
          let self2 ← dns_message.ReadMessage.settle self1 result
          ok (10#usize, self2)) = ok (10#usize, mS)
        simp [hfd, hms]
      -- Common helper for the prefix of `fixed_done` (unpacking the 10 bytes + `oE`).
      have hfd_prefix : ∀ (rhs : Result ((core.result.Result Unit dns_message.Error) × RM)),
          (if kind = 41#u16 then
            if mR.section != 3#usize then
              ok (core.result.Result.Err (dns_message.Error.Opt .OutsideAdditional), mBase)
            else do
              let i2 ← fictionet_codec.parse.Span.len mR.name.wire
              if i2 != 1#usize then
                ok (core.result.Result.Err (dns_message.Error.Opt .NameNotRoot), mBase)
              else if mR.opt_seen then
                ok (core.result.Result.Err (dns_message.Error.Opt .Multiple), mBase)
              else do
                let i3 ← lift (core.convert.num.FromUsizeU16.from rdlen)
                let r1 ← dns_message.DataRule.new kind cls i3 oS
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | .Continue val1 =>
                  if rdlen = 0#u16 then do
                    let (r2, self1) ← dns_message.ReadMessage.record_done
                      { mBase with stage := .Data, data := val1, opt_seen := true }
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf2 with
                    | .Continue _ => ok (core.result.Result.Ok (), self1)
                    | .Break residual => do
                      let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame dns_message.Error) residual
                      ok (r3, self1)
                  else ok (core.result.Result.Ok (), { mBase with stage := .Data, data := val1, opt_seen := true })
                | .Break residual => do
                  let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame dns_message.Error) residual
                  ok (r2, { mBase with opt_seen := true })
          else do
            let i2 ← lift (core.convert.num.FromUsizeU16.from rdlen)
            let r1 ← dns_message.DataRule.new kind cls i2 oS
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val1 =>
              if rdlen = 0#u16 then do
                let (r2, self1) ← dns_message.ReadMessage.record_done
                  { mBase with stage := .Data, data := val1 }
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | .Continue _ => ok (core.result.Result.Ok (), self1)
                | .Break residual => do
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame dns_message.Error) residual
                  ok (r3, self1)
              else ok (core.result.Result.Ok (), { mBase with stage := .Data, data := val1 })
            | .Break residual => do
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame dns_message.Error) residual
              ok (r2, mBase)) = rhs →
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 = rhs := by
        intro rhs hrhs
        have hfd_gen : ∀ (self : RM),
            self.stage = .Record → self.offset = oS →
            dns_message.ReadMessage.fixed_done self fx10 =
              (let rec1 : dns_message.Record :=
                { «name» := self.name, kind := kind, «class» := cls, ttl := ttl,
                  data := { start := oS, «end» := oE } }
               let mB : RM := { self with stage := .Record, record := rec1 }
               if kind = 41#u16 then
                 if self.section != 3#usize then
                   ok (core.result.Result.Err (dns_message.Error.Opt .OutsideAdditional), mB)
                 else do
                   let i2 ← fictionet_codec.parse.Span.len self.name.wire
                   if i2 != 1#usize then
                     ok (core.result.Result.Err (dns_message.Error.Opt .NameNotRoot), mB)
                   else if self.opt_seen then
                     ok (core.result.Result.Err (dns_message.Error.Opt .Multiple), mB)
                   else do
                     let i3 ← lift (core.convert.num.FromUsizeU16.from rdlen)
                     let r1 ← dns_message.DataRule.new kind cls i3 oS
                     let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                     match cf1 with
                     | .Continue val1 =>
                       if rdlen = 0#u16 then do
                         let (r2, self1) ← dns_message.ReadMessage.record_done
                           { mB with stage := .Data, data := val1, opt_seen := true }
                         let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                         match cf2 with
                         | .Continue _ => ok (core.result.Result.Ok (), self1)
                         | .Break residual => do
                           let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                             Unit (core.convert.FromSame dns_message.Error) residual
                           ok (r3, self1)
                       else ok (core.result.Result.Ok (), { mB with stage := .Data, data := val1, opt_seen := true })
                     | .Break residual => do
                       let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                         Unit (core.convert.FromSame dns_message.Error) residual
                       ok (r2, { mB with opt_seen := true })
               else do
                 let i2 ← lift (core.convert.num.FromUsizeU16.from rdlen)
                 let r1 ← dns_message.DataRule.new kind cls i2 oS
                 let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                 match cf1 with
                 | .Continue val1 =>
                   if rdlen = 0#u16 then do
                     let (r2, self1) ← dns_message.ReadMessage.record_done
                       { mB with stage := .Data, data := val1 }
                     let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                     match cf2 with
                     | .Continue _ => ok (core.result.Result.Ok (), self1)
                     | .Break residual => do
                       let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                         Unit (core.convert.FromSame dns_message.Error) residual
                       ok (r3, self1)
                   else ok (core.result.Result.Ok (), { mB with stage := .Data, data := val1 })
                 | .Break residual => do
                   let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                     Unit (core.convert.FromSame dns_message.Error) residual
                   ok (r2, mB)) := by
          intro self hst_s hoff_s
          cases self; simp only at hst_s hoff_s; subst hst_s hoff_s
          have hoE' : Usize.checked_add oS
              (core.convert.num.FromUsizeU16.from
                (core.num.U16.from_be_bytes (Array.make 2#usize [b8, b9]))) = some oE := hoE
          rw [DnsMessage.fixed_done_record_eq _ _ rfl]
          simp [hsp10, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, lift, hoE',
            core.option.Option.ok_or, Library.result_branch_ok, kind, cls, ttl, rdlen]
          rfl
        exact (hfd_gen { mR with offset := oS, fixed := a2, «have» := 10#usize } rfl rfl).trans hrhs
      -- Common helper for one step of `runLoop mR rest tn true` after `run_fixed`.
      have hrun10_err : ∀ (err : dns_message.Error) (mD : RM),
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
            ok (.Err err, mD) →
          DnsData.runLoop mR rest tn true =
            ok (tk10, { mD with stage := .Done, out := some (.Err err) }) := by
        intro err mD hfd
        obtain ⟨mS, hms, hrf⟩ := hrf_to_done (.Err err) mD hfd
        simp only [DnsData.settle_eq, ok.injEq] at hms; subst hms
        rw [DnsData.runLoop, DnsData.run_loop_eq]
        simp [hfullR, hget_remR, DnsData.run_stage_eq, mR, hrf, tk10,
          show (10#usize != 0#usize) = true by decide]
        exact DnsData.loop_out _ rest tk10 (.Err err) rfl
      have hrun10_next : ∀ (mD : RM),
          dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
            ok (.Ok (), mD) →
          DnsData.runLoop mR rest tn true = DnsData.runLoop mD rest tk10 true := by
        intro mD hfd
        obtain ⟨mS, hms, hrf⟩ := hrf_to_done (.Ok ()) mD hfd
        simp only [DnsData.settle_eq, ok.injEq] at hms; subst hms
        rw [DnsData.runLoop, DnsData.run_loop_eq]
        simp [hfullR, hget_remR, DnsData.run_stage_eq, mR, hrf, tk10,
          show (10#usize != 0#usize) = true by decide, DnsData.runLoop]
      -- Now dispatch on `kind = 41#u16` vs `kind ≠ 41#u16`!
      by_cases hk41 : kind = 41#u16
      · have hbe41 : Dns.be16 wire(msg.val) eN = Dns.RRType.opt := by
          rw [← hkind_v, hk41]; rfl
        have ha2_opt : a2.val[0]! = 0#u8 ∧ a2.val[1]! = 41#u8 := hkind_41_iff.mpr hk41
        -- Case 1a: `section ≠ 3` → `Err (.Opt .OutsideAdditional)`, `opt_present = ok true`.
        by_cases hsec3 : m.section.val = 3
        · -- `section = 3`: check root name (`Span.len mR.name.wire = 1 ↔ octet pos = 0`).
          have hsec3u : m.section = 3#usize := UScalar.eq_of_val_eq (by simpa using hsec3)
          have hspan_len : fictionet_codec.parse.Span.len mR.name.wire =
              ok (core.num.Usize.saturating_sub oN m.offset) := by
            simp [fictionet_codec.parse.Span.len, mR, hscan_start]
          have hspan_val : (core.num.Usize.saturating_sub oN m.offset).val = eN - m.offset.val := by
            rw [DnsRData.usize_sat_sub_val, hoN_val]
          have hroot_iff : core.num.Usize.saturating_sub oN m.offset = 1#usize ↔
              Dns.octet wire(msg.val) m.offset.val = 0 := by
            rw [← decodeName_len1_iff wire(msg.val) tbl msg.val.length m.offset.val rname eN tbl' hdn]
            constructor
            · intro h; rw [← hspan_val, h]; rfl
            · intro h; exact UScalar.eq_of_val_eq (by rw [hspan_val, h]; rfl)
          -- Check if `eN + 10 + rdlen > msg.length` FIRST vs root name!
          -- Wait: in `Dns.decodeRecord`, `rend > msg.length` is checked BEFORE `type == 41`!
          -- In `fixed_done`, `section`, `Span.len`, `opt_seen` are checked BEFORE `rend > msg.length`!
          -- In ALL error cases of `kind = 41`, BOTH sides have `opt_present = ok true`!
          by_cases hroot : Dns.octet wire(msg.val) m.offset.val = 0
          · have hlen1 : core.num.Usize.saturating_sub oN m.offset = 1#usize := hroot_iff.mpr hroot
            by_cases hseen : m.opt_seen = true
            · -- Multiple OPT: `fixed_done` fails with `Err (.Opt .Multiple)`, `opt_present = ok true`.
              have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                  ok (.Err (.Opt .Multiple), mBase) :=
                hfd_prefix _ (by simp [hk41, mR, hsec3u, hspan_len, hlen1, hseen])
              have hrunE := hrun10_err (.Opt .Multiple) mBase hfd
              have hoptT : dns_message.ReadMessage.opt_present { mBase with stage := .Done, out := some (.Err (.Opt .Multiple)) } = ok true := by
                rw [opt_present_eq]; simp [mBase, mR, hseen]
              by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
              · simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩, by rw [hoptT]; simp [hseen]⟩
              · simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true, hroot, bne_self_eq_false, Bool.false_eq_true]
                cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + Dns.be16 wire(msg.val) (eN + 8)) (eN + 10) with
                | error _ =>
                  simp only [Bind.bind, Except.bind]
                  exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩, by rw [hoptT]; simp [hseen]⟩
                | ok opts =>
                  simp only [Bind.bind, Except.bind, pure, Except.pure]
                  exact ⟨tk10, _, by rw [hstep1, hrunE],
                    fun hne => absurd hsec3 hne,
                    fun _ _ => ⟨_, rfl, rfl, hoptT⟩,
                    fun _ hf => absurd hseen (by simp [hf])⟩
            · -- `section = 3`, root name, `opt_seen = false`!
              have hseenF : m.opt_seen = false := by
                cases hm : m.opt_seen with
                | false => rfl
                | true => exact absurd hm hseen
              have hnew41 : dns_message.DataRule.new 41#u16 cls (core.convert.num.FromUsizeU16.from rdlen) oS =
                  ok (.Ok (.Options 0#u8 0#u16 0#u16)) := by
                rw [DnsChars.dataRule_new_eq]; simp only [↓reduceIte]
              by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
              · -- Truncated OPT RDATA!
                simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                have hrd_nz : rdlen ≠ 0#u16 := fun h => by rw [← hrdlen_v, h] at hcut; simp at hcut; omega
                let mData : RM := { mBase with stage := .Data, data := .Options 0#u8 0#u16 0#u16, opt_seen := true }
                have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                    ok (.Ok (), mData) :=
                  hfd_prefix _ (by simp [hk41, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                    hspan_len, hlen1, hseenF, lift, hnew41, Library.result_branch_ok, hrd_nz, mData])
                have hstep2 := hrun10_next mData hfd
                obtain ⟨tf, mf, hloop, hoptF, -, -, -, hoffF, houtF⟩ :=
                  DnsRData.data_stage_truncated msg.val rest mData tk10 tbl'
                    hrep' (fun p hp => by have := hbounds.2.2 p hp; simp [mData, mBase, hoS_val]; omega)
                    (by simp [mData, mBase, hoS_val]; omega) rfl ho
                    (by simp [mData, DnsRData.ValidRule]) (by simp [mData, mBase, hoS_val]; omega)
                    (by simp [mData, mBase, rec0, hoEv]; omega) (by simp [mData, mBase, rec0, hoEv]; omega)
                    (by simpa [mData, mBase, hoS_val] using hdrop10) htk10_le
                have hoptT : dns_message.ReadMessage.opt_present mf = ok true := by
                  rw [opt_present_eq]; simp [hoptF, mData]
                refine ⟨tf, mf, by rw [hstep1, hstep2, hloop], ?_, ?_⟩
                · rcases houtF with ⟨err', hout', hst'⟩ | ⟨hout', hst', htf'⟩
                  · exact Or.inl ⟨err', hout', hst'⟩
                  · exact Or.inr ⟨hout', Or.inr (Or.inr hst'),
                      fun h => by rw [h] at hoffF; simp at hoffF,
                      by rw [htf', hrest_val]; simp; omega⟩
                · rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]
              · -- Full OPT RDATA (`eN + 10 + rdlen ≤ msg.length`)!
                have hle_rend : eN + 10 + rdlen.val ≤ msg.val.length := by rw [hrdlen_v]; omega
                simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true, hroot, ne_eq, not_true_eq_false,
                  bne_self_eq_false, Bool.false_eq_true]
                have hdrop_split : rest.val.drop tk10.val =
                    (msg.val.drop (eN + 10)).take rdlen.val ++ msg.val.drop (eN + 10 + rdlen.val) := by
                  rw [hdrop10]; exact (List.take_append_drop rdlen.val (msg.val.drop (eN + 10))).symm.trans
                    (by simp [List.drop_drop])
                obtain ⟨rNew, hrNew, hbody⟩ :=
                  DnsRData.data_stage_rfc msg.val rest (msg.val.drop (eN + 10 + rdlen.val))
                    41#u16 cls rdlen { mBase with opt_seen := true } tk10 tbl' (eN + 10 + rdlen.val)
                    (by simp [mBase, hoS_val]) hrep'
                    (fun p hp => by have := hbounds.2.2 p hp; simp [mBase, hoS_val]; omega)
                    (by simp [mBase, hoS_val]; omega) (by simp [mBase, rec0, hoEv]) hle_rend hrend_max
                    (by simpa [mBase, hoS_val] using hdrop_split) hs1 hs3 hcnt ho
                simp only [mBase] at hrNew
                rw [hnew41, ok.injEq] at hrNew; subst hrNew
                obtain ⟨h0_opt, hpos_opt⟩ := hbody
                have hrec_fields :
                    rec0.kind = 41#u16 ∧ rec0.class.val = (Dns.bits 16 (Dns.be16 wire(msg.val) (eN + 2))).val ∧
                    rec0.ttl.val / 2 ^ 24 % 256 = (Dns.bits 8 (Dns.be32 wire(msg.val) (eN + 4) / 2 ^ 24)).val ∧
                    rec0.ttl.val / 2 ^ 16 % 256 = (Dns.bits 8 (Dns.be32 wire(msg.val) (eN + 4) / 2 ^ 16)).val ∧
                    (rec0.ttl.val / 2 ^ 15 % 2 == 1) = (Dns.be32 wire(msg.val) (eN + 4) / 2 ^ 15 % 2 == 1) ∧
                    rec0.ttl.val % 2 ^ 15 = (Dns.bits 15 (Dns.be32 wire(msg.val) (eN + 4))).val := by
                  have hcls_lt : cls.val < 2 ^ 16 := by simpa using cls.hBounds
                  refine ⟨hk41, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [rec0, Dns.bits, ← hcls_v, Nat.mod_eq_of_lt hcls_lt]
                  · simp [rec0, Dns.bits, ← httl_v]
                  · simp [rec0, Dns.bits, ← httl_v]
                  · simp [rec0, ← httl_v]
                  · simp [rec0, Dns.bits, ← httl_v]
                by_cases hrd0 : rdlen = 0#u16
                · obtain ⟨res0, mFin, hrd_call, hres_ok, ⟨opts, hdo⟩, hcomp⟩ := h0_opt hrd0
                  simp only [↓reduceIte, mBase, hoS_val] at hres_ok hdo hcomp
                  subst hres_ok
                  have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                      ok (.Ok (), mFin) :=
                    hfd_prefix _ (by
                      simp only [hk41, ↓reduceIte, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                        Bool.false_eq_true, hspan_len, bind_ok, hlen1, bne_self_eq_false, hseenF, lift, hnew41,
                        Library.result_branch_ok]
                      rw [ite_eq_left hrd0, show ({ mBase with stage := .Data, data := .Options 0#u8 0#u16 0#u16, opt_seen := true } : RM) =
                        { { mBase with opt_seen := true } with stage := .Data, data := .Options 0#u8 0#u16 0#u16 } from rfl,
                        hrd_call]
                      simp [Library.result_branch_ok])
                  have hstep2 := hrun10_next mFin hfd
                  obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                  have hrunF : DnsData.runLoop mFin rest tk10 true = ok (tk10, mFin) :=
                    DnsData.loop_out mFin rest tk10 _ hout'
                  rw [← hrdlen_v, hdo]; simp only [Bind.bind, Except.bind, pure, Except.pure]
                  refine ⟨tk10, mFin, by rw [hstep1, hstep2, hrunF],
                    fun hne => absurd hsec3 hne, fun _ ht => by simp [hseenF] at ht, fun _ _ => ?_⟩
                  have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                    UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                  have hcomp' : DnsRData.Completed
                      { m with lengths := mFin.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val), opt_seen := true }
                      mFin (.Record .Additional rec0) := by
                    have hsec_eq : DnsRData.secOf m.section.val = .Additional := by simp [DnsRData.secOf, hsec3]
                    rw [hsec_eq] at hout'
                    exact ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                      by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                  exact ⟨by rw [htk10_val, hrd0]; simp; omega, hle_rend,
                    by rw [hl']; exact hrep',
                    fun p hp => by have := hbounds.2.2 p hp; omega,
                    hopt', hhv',
                    rec0, hrec_fields.1, hrec_fields.2.1, hrec_fields.2.2.1, hrec_fields.2.2.2.1,
                    hrec_fields.2.2.2.2.1, hrec_fields.2.2.2.2.2,
                    by simpa [rec0, hoS_val, hoEv] using hdo, hcomp'⟩
                · obtain ⟨tf, mf, hloop, hres_pos⟩ := hpos_opt hrd0
                  simp only [↓reduceIte, mBase, hoS_val] at hres_pos
                  let mData : RM := { mBase with stage := .Data, data := .Options 0#u8 0#u16 0#u16, opt_seen := true }
                  have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                      ok (.Ok (), mData) :=
                    hfd_prefix _ (by simp [hk41, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                      hspan_len, hlen1, hseenF, lift, hnew41, Library.result_branch_ok, hrd0, mData])
                  have hstep2 := hrun10_next mData hfd
                  rw [← hrdlen_v]
                  revert hres_pos
                  cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + rdlen.val) (eN + 10) with
                  | error errO =>
                    rintro ⟨err', hout', hst', hopt', -, -, -⟩
                    simp only [Bind.bind, Except.bind]
                    have hoptT : dns_message.ReadMessage.opt_present mf = ok true := by
                      rw [opt_present_eq]; simp [hopt']
                    exact ⟨tf, mf, by rw [hstep1, hstep2, hloop], Or.inl ⟨err', hout', hst'⟩,
                      by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
                  | ok opts =>
                    rintro ⟨htf, hcomp⟩
                    simp only [Bind.bind, Except.bind, pure, Except.pure]
                    refine ⟨tf, mf, by rw [hstep1, hstep2, hloop],
                      fun hne => absurd hsec3 hne, fun _ ht => by simp [hseenF] at ht, fun _ _ => ?_⟩
                    have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                      UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                    obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                    have hcomp' : DnsRData.Completed
                        { m with lengths := mf.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val), opt_seen := true }
                        mf (.Record .Additional rec0) := by
                      have hsec_eq : DnsRData.secOf m.section.val = .Additional := by simp [DnsRData.secOf, hsec3]
                      rw [hsec_eq] at hout'
                      exact ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                        by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                    exact ⟨by omega, hle_rend,
                      by rw [hl']; exact hrep',
                      fun p hp => by have := hbounds.2.2 p hp; omega,
                      hopt', hhv',
                      rec0, hrec_fields.1, hrec_fields.2.1, hrec_fields.2.2.1, hrec_fields.2.2.2.1,
                      hrec_fields.2.2.2.2.1, hrec_fields.2.2.2.2.2,
                      by simpa [rec0, hoS_val, hoEv] using hdo, hcomp'⟩
          · -- Non-root OPT name (`octet pos ≠ 0`): `fixed_done` fails with `NameNotRoot`, `opt_present = ok true`.
            have hne1 : (core.num.Usize.saturating_sub oN m.offset != 1#usize) = true := by
              simp only [bne_iff_ne, ne_eq]; intro h; exact hroot (hroot_iff.mp h)
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Err (.Opt .NameNotRoot), mBase) :=
              hfd_prefix _ (by
                simp only [hk41, ↓reduceIte, mR, hsec3u, show (3#usize != 3#usize) = false by decide,
                  Bool.false_eq_true, hspan_len, bind_ok, hne1])
            have hrunE := hrun10_err (.Opt .NameNotRoot) mBase hfd
            have hsec_ne0b : (m.section != 0#usize) = true := by
              simp only [bne_iff_ne, ne_eq]; intro h; exact hsec_ne0 (by simp [h])
            have hlena2 : a2.val.length = 12 := by simp
            have hoptT : dns_message.ReadMessage.opt_present { mBase with stage := .Done, out := some (.Err (.Opt .NameNotRoot)) } = ok true := by
              rw [opt_present_eq]
              simp only [mBase, mR, hsec_ne0b, show (2 : Nat) ≤ (10#usize : Usize).val by decide,
                List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a2.val.length),
                List.getElem?_eq_getElem (by omega : 1 < a2.val.length), Option.getD_some] at ha2_opt ⊢
              simp [ha2_opt.1, ha2_opt.2]
            by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
            · simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
              exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
            · simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true, hroot, ne_eq, not_false_eq_true,
                show (Dns.octet wire(msg.val) m.offset.val != 0) = true by simp [hroot],
                throw, throwThe, MonadExceptOf.throw]
              exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                by rw [hoptT]; simp [Dns.DecodeError.isOptProblem]⟩
        · -- `section ≠ 3` (`OPT` outside Additional): `fixed_done` fails with `OutsideAdditional`, `opt_present = ok true`.
          have hsec_ne3 : m.section != 3#usize := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact hsec3 (by simp [h])
          have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
              ok (.Err (.Opt .OutsideAdditional), mBase) :=
            hfd_prefix _ (by simp [hk41, mR, hsec_ne3])
          have hrunE := hrun10_err (.Opt .OutsideAdditional) mBase hfd
          have hsec_ne0b : (m.section != 0#usize) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact hsec_ne0 (by simp [h])
          have hlena2 : a2.val.length = 12 := by simp
          have hoptT : dns_message.ReadMessage.opt_present { mBase with stage := .Done, out := some (.Err (.Opt .OutsideAdditional)) } = ok true := by
            rw [opt_present_eq]
            simp only [mBase, mR, hsec_ne0b, show (2 : Nat) ≤ (10#usize : Usize).val by decide,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a2.val.length),
              List.getElem?_eq_getElem (by omega : 1 < a2.val.length), Option.getD_some] at ha2_opt ⊢
            simp [ha2_opt.1, ha2_opt.2]
          by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
          · simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
            exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
              by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
          · simp only [hcut, ↓reduceIte, hbe41, beq_self_eq_true]
            by_cases hroot : Dns.octet wire(msg.val) m.offset.val = 0
            · simp only [hroot, ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              cases hdo : Dns.decodeOptions wire(msg.val) (eN + 10 + Dns.be16 wire(msg.val) (eN + 8)) (eN + 10) with
              | error _ =>
                simp only [Bind.bind, Except.bind]
                exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                  by rw [hoptT]; simp [show eN + 2 ≤ msg.val.length by omega, hbe41, Dns.RRType.opt]⟩
              | ok opts =>
                simp only [Bind.bind, Except.bind, pure, Except.pure]
                exact ⟨tk10, _, by rw [hstep1, hrunE],
                  fun _ => ⟨_, rfl, rfl, hoptT⟩,
                  fun h => absurd h hsec3, fun h => absurd h hsec3⟩
            · simp only [hroot, ne_eq, not_false_eq_true,
                show (Dns.octet wire(msg.val) m.offset.val != 0) = true by simp [hroot], ↓reduceIte,
                throw, throwThe, MonadExceptOf.throw]
              exact ⟨tk10, _, by rw [hstep1, hrunE], Or.inl ⟨_, rfl, rfl⟩,
                by rw [hoptT]; simp [Dns.DecodeError.isOptProblem]⟩
      · -- Case 2: Non-OPT record (`kind ≠ 41#u16`).
        have hbe_ne41 : Dns.be16 wire(msg.val) eN ≠ Dns.RRType.opt := fun h =>
          hk41 (UScalar.eq_of_val_eq (by rw [hkind_v, h]; rfl))
        have ha2_not_opt : ¬ (a2.val[0]! = 0#u8 ∧ a2.val[1]! = 41#u8) := fun h => hk41 (hkind_41_iff.mp h)
        have hopt_pres : ∀ (mf : RM), mf.opt_seen = m.opt_seen → mf.fixed = a2 →
            dns_message.ReadMessage.opt_present mf = ok m.opt_seen := by
          intro mf hmo hmf
          have hlena2 : a2.val.length = 12 := by simp
          rw [opt_present_eq, hmo, hmf]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a2.val.length),
            List.getElem?_eq_getElem (by omega : 1 < a2.val.length), Option.getD_some] at ha2_not_opt ⊢
          by_cases ha0 : a2.val[0]'(by omega) = 0#u8
          · have ha1 : a2.val[1]'(by omega) ≠ 41#u8 := fun h => ha2_not_opt ⟨ha0, h⟩
            simp [ha0, ha1]
          · simp [ha0]
        by_cases hcut : eN + 10 + Dns.be16 wire(msg.val) (eN + 8) > msg.val.length
        · -- Truncated non-OPT RDATA (`rend > msg.length`):
          have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
            simp only [beq_eq_false_iff_ne]; exact hbe_ne41
          simp only [hcut, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            Dns.DecodeError.isOptProblem, Bool.false_or, Dns.RRType.opt, hbe_ne41b,
            Bool.and_false, Bool.or_false]
          have hrd_nz : rdlen ≠ 0#u16 := fun h => by rw [← hrdlen_v, h] at hcut; simp at hcut; omega
          -- `DataRule.new` always returns `ok rNew`.
          have hnew_ex : ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) oS = ok rNew := by
            by_cases h13 : kind = 13#u16
            · rw [h13]; exact ⟨_, DnsChars.new_chars 13#u16 cls _ oS (Or.inr rfl)⟩
            by_cases h16 : kind = 16#u16
            · rw [h16]; exact ⟨_, DnsChars.new_chars 16#u16 cls _ oS (Or.inl rfl)⟩
            by_cases hA : cls = 1#u16 ∧ kind = 1#u16
            · rw [hA.1, hA.2, DnsRData.dataRule_new_a]; split_ifs <;> exact ⟨_, rfl⟩
            by_cases hAAAA : cls = 1#u16 ∧ kind = 28#u16
            · rw [hAAAA.1, hAAAA.2, DnsRData.dataRule_new_aaaa]; split_ifs <;> exact ⟨_, rfl⟩
            by_cases hWKS : cls = 1#u16 ∧ kind = 11#u16
            · rw [hWKS.1, hWKS.2, DnsRData.dataRule_new_wks]; split_ifs <;> exact ⟨_, rfl⟩
            by_cases hA6 : cls = 1#u16 ∧ kind = 38#u16
            · rw [hA6.1, hA6.2, DnsRData.dataRule_new_a6]; exact ⟨_, rfl⟩
            by_cases hNAPTR : kind = 35#u16
            · rw [hNAPTR, DnsRData.dataRule_new_naptr]; exact ⟨_, rfl⟩
            have hspec := DnsRData.rdata_kind_classify [] [] 0 0 kind cls (le_refl _) h13 h16 hA hAAAA hWKS hA6 hNAPTR
            have hlay_ex : ∃ o, dns_message.rdata_layout kind cls = ok o := by
              cases hspec with
              | «opaque» hl _ => exact ⟨none, hl⟩
              | fixed _ _ _ _ hl _ _ => exact ⟨some _, hl⟩
              | rest _ _ _ hl _ _ => exact ⟨some _, hl⟩
              | nxt hl _ => exact ⟨some _, hl⟩
              | nsec hl _ => exact ⟨some _, hl⟩
              | svcb hl _ => exact ⟨some _, hl⟩
              | tsig hl _ => exact ⟨some _, hl⟩
              | caa hl _ => exact ⟨some _, hl⟩
            obtain ⟨o, ho_lay⟩ := hlay_ex
            rw [DnsRData.dataRule_new_nonchars kind cls _ oS hk41 h13 h16]
            have hc1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 4#usize) ∨
                (kind = 28#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 16#usize) ∨
                (kind = 11#u16 ∧ core.convert.num.FromUsizeU16.from rdlen < 5#usize))) := by
              rintro ⟨hc, ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩⟩
              · exact hA ⟨hc, hk⟩
              · exact hAAAA ⟨hc, hk⟩
              · exact hWKS ⟨hc, hk⟩
            simp only [hc1, hA6, hNAPTR, ↓reduceIte, ho_lay, bind_ok]
            cases o with
            | none => exact ⟨_, rfl⟩
            | some lay =>
              have htl_ex : ∃ tr, dns_message.TailRule.new lay.tail = ok tr := by
                cases lay.tail <;> exact ⟨_, rfl⟩
              obtain ⟨tr, htr⟩ := htl_ex
              simp only [htr, bind_ok, lift]
              cases Usize.checked_add oS (core.convert.num.FromUsizeU8.from lay.skip) with
              | none => exact ⟨.Err .Length, by simp [core.option.Option.ok_or, Library.result_branch_err,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
              | some v =>
                simp only [core.option.Option.ok_or, Library.result_branch_ok, bind_ok, DnsName.nameScan_new_eq]
                exact ⟨_, rfl⟩
          obtain ⟨rNew, hrNew⟩ := hnew_ex
          cases rNew with
          | Err errN =>
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Err errN, mBase) :=
              hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_err,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
            have hrunE := hrun10_err errN mBase hfd
            exact ⟨tk10, { mBase with stage := .Done, out := some (.Err errN) }, by rw [hstep1, hrunE], Or.inl ⟨errN, rfl, rfl⟩,
              hopt_pres { mBase with stage := .Done, out := some (.Err errN) } rfl rfl⟩
          | Ok rule =>
            have hv := DnsRData.dataRule_new_valid kind cls _ oS rule hrNew
            let mData : RM := { mBase with stage := .Data, data := rule }
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Ok (), mData) :=
              hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_ok, hrd_nz, mData])
            have hstep2 := hrun10_next mData hfd
            obtain ⟨tf, mf, hloop, hoptF, -, -, hfxF, hoffF, houtF⟩ :=
              DnsRData.data_stage_truncated msg.val rest mData tk10 tbl'
                hrep' (fun p hp => by have := hbounds.2.2 p hp; simp [mData, mBase, hoS_val]; omega)
                (by simp [mData, mBase, hoS_val]; omega) rfl ho hv
                (by simp [mData, mBase, hoS_val]; omega)
                (by simp [mData, mBase, rec0, hoEv]; omega) (by simp [mData, mBase, rec0, hoEv]; omega)
                (by simpa [mData, mBase, hoS_val] using hdrop10) htk10_le
            refine ⟨tf, mf, by rw [hstep1, hstep2, hloop], ?_, hopt_pres mf hoptF hfxF⟩
            rcases houtF with ⟨err', hout', hst'⟩ | ⟨hout', hst', htf'⟩
            · exact Or.inl ⟨err', hout', hst'⟩
            · exact Or.inr ⟨hout', Or.inr (Or.inr hst'),
                fun h => by rw [h] at hoffF; simp at hoffF,
                by rw [htf', hrest_val]; simp; omega⟩
        · -- Full non-OPT RDATA (`eN + 10 + rdlen ≤ msg.length`)!
          have hle_rend : eN + 10 + rdlen.val ≤ msg.val.length := by rw [hrdlen_v]; omega
          simp only [hcut, ↓reduceIte, hbe_ne41, beq_iff_eq]
          simp only [← hkind_v, ← hcls_v, ← hrdlen_v]
          have hdrop_split : rest.val.drop tk10.val =
              (msg.val.drop (eN + 10)).take rdlen.val ++ msg.val.drop (eN + 10 + rdlen.val) := by
            rw [hdrop10]; exact (List.take_append_drop rdlen.val (msg.val.drop (eN + 10))).symm.trans
              (by simp [List.drop_drop])
          obtain ⟨rNew, hrNew, hbody⟩ :=
            DnsRData.data_stage_rfc msg.val rest (msg.val.drop (eN + 10 + rdlen.val))
              kind cls rdlen mBase tk10 tbl' (eN + 10 + rdlen.val)
              (by simp [mBase, hoS_val]) hrep'
              (fun p hp => by have := hbounds.2.2 p hp; simp [mBase, hoS_val]; omega)
              (by simp [mBase, hoS_val]; omega) (by simp [mBase, rec0, hoEv]) hle_rend hrend_max
              (by simpa [mBase, hoS_val] using hdrop_split) hs1 hs3 hcnt ho
          simp only [mBase] at hrNew
          have hrr_fields :
              rec0.kind.val = (Dns.bits 16 kind.val).val ∧
              rec0.class.val = (Dns.bits 16 cls.val).val ∧
              rec0.ttl.val = (Dns.bits 32 (Dns.be32 wire(msg.val) (eN + 4))).val := by
            have hk_lt : kind.val < 2 ^ 16 := by simpa using kind.hBounds
            have hc_lt : cls.val < 2 ^ 16 := by simpa using cls.hBounds
            have ht_lt : ttl.val < 2 ^ 32 := by simpa using ttl.hBounds
            exact ⟨by simp [rec0, Dns.bits, Nat.mod_eq_of_lt hk_lt],
              by simp [rec0, Dns.bits, Nat.mod_eq_of_lt hc_lt],
              by simp [rec0, Dns.bits, ← httl_v, Nat.mod_eq_of_lt ht_lt]⟩
          have hlocated {rd tbl''} (hdrd : Dns.decodeRData wire(msg.val) true tbl'
              (Dns.rdataFormat kind.val cls.val) (eN + 10) (eN + 10 + rdlen.val) = .ok (rd, tbl'')) :
              Located msg rec0 ⟨rname, Dns.bits 16 kind.val, Dns.bits 16 cls.val,
                Dns.bits 32 (Dns.be32 wire(msg.val) (eN + 4)), rd⟩ := by
            obtain ⟨-, -, spelled, own⟩ := decodeName_placed hplaced (by simp) hdn
            exact ⟨by simpa [rec0, mR, hscan_start] using spelled, ⟨tbl', tbl'', own.mono (by simp [rec0, hoS_val]),
              by simpa [rec0, hoS_val, hoEv, ← hrr_fields.1, ← hrr_fields.2.1] using hdrd⟩,
              by simp [rec0, hoS_val, hoEv], by simpa [rec0, hoEv] using hle_rend⟩
          cases rNew with
          | Err errN =>
            obtain ⟨-, hfail_rd⟩ := hbody
            have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                ok (.Err errN, mBase) :=
              hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_err,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
            have hrunE := hrun10_err errN mBase hfd
            cases hdrd : Dns.decodeRData wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                (eN + 10) (eN + 10 + rdlen.val) with
            | ok v => exact absurd hdrd (by simpa [mBase, hoS_val] using hfail_rd v.1 v.2)
            | error errD =>
              have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
                simp only [beq_eq_false_iff_ne]; exact hbe_ne41
              simp only [Bind.bind, Except.bind, decodeRData_not_opt_err _ _ _ _ _ _ errD hdrd,
                Bool.false_or, hkind_v, Dns.RRType.opt, hbe_ne41b, Bool.and_false, Bool.or_false]
              exact ⟨tk10, { mBase with stage := .Done, out := some (.Err errN) }, by rw [hstep1, hrunE], Or.inl ⟨errN, rfl, rfl⟩,
                hopt_pres { mBase with stage := .Done, out := some (.Err errN) } rfl rfl⟩
          | Ok rule =>
            obtain ⟨h0_rr, hpos_rr⟩ := hbody
            by_cases hrd0 : rdlen = 0#u16
            · obtain ⟨res0, mFin, hrd_call, hres0⟩ := h0_rr hrd0
              simp only [hk41, ↓reduceIte, mBase, hoS_val] at hres0
              revert hres0
              cases hdrd : Dns.decodeRData wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                  (eN + 10) (eN + 10 + rdlen.val) with
              | error errD =>
                rintro ⟨errR, rfl, rfl⟩
                have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                    ok (.Err errR, { mBase with stage := .Data, data := rule }) :=
                  hfd_prefix _ (by
                    simp only [hk41, ↓reduceIte, lift, hrNew, bind_ok, Library.result_branch_ok]
                    rw [ite_eq_left hrd0, show ({ mBase with stage := .Data, data := rule } : RM) =
                      { mBase with stage := .Data, data := rule } from rfl, hrd_call]
                    simp [mBase, Library.result_branch_err, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
                have hrunE := hrun10_err errR { mBase with stage := .Data, data := rule } hfd
                have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
                  simp only [beq_eq_false_iff_ne]; exact hbe_ne41
                simp only [Bind.bind, Except.bind, decodeRData_not_opt_err _ _ _ _ _ _ errD hdrd,
                  Bool.false_or, hkind_v, Dns.RRType.opt, hbe_ne41b, Bool.and_false, Bool.or_false]
                exact ⟨tk10, { { mBase with stage := .Data, data := rule } with stage := .Done, out := some (.Err errR) },
                  by rw [hstep1, hrunE], Or.inl ⟨errR, rfl, rfl⟩,
                  hopt_pres { { mBase with stage := .Data, data := rule } with stage := .Done, out := some (.Err errR) } rfl rfl⟩
              | ok vrd =>
                obtain ⟨rd, tbl''⟩ := vrd
                rintro ⟨rfl, hrep'', hcomp⟩
                have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                    ok (.Ok (), mFin) :=
                  hfd_prefix _ (by
                    simp only [hk41, ↓reduceIte, lift, hrNew, bind_ok, Library.result_branch_ok]
                    rw [ite_eq_left hrd0, hrd_call]
                    simp [Library.result_branch_ok])
                have hstep2 := hrun10_next mFin hfd
                obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                have hrunF : DnsData.runLoop mFin rest tk10 true = ok (tk10, mFin) :=
                  DnsData.loop_out mFin rest tk10 _ hout'
                simp only [Bind.bind, Except.bind, pure, Except.pure]
                have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                  UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                have hcomp' : DnsRData.Completed
                    { m with lengths := mFin.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val) }
                    mFin (.Record (DnsRData.secOf m.section.val) rec0) :=
                  ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                    by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                refine ⟨tk10, mFin, by rw [hstep1, hstep2, hrunF],
                  by rw [htk10_val, hrd0]; simp; omega, hle_rend,
                  by rw [hl']; exact hrep'',
                  ?_, hopt', hhv',
                  rec0, hrr_fields.1, hrr_fields.2.1, hrr_fields.2.2, hk41, hlocated hdrd, hcomp'⟩
                exact decodeRData_prior wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                  (eN + 10) (eN + 10 + rdlen.val) (by omega) (by omega)
                  (fun p hp => by have := hbounds.2.2 p hp; omega) rd tbl'' hdrd
            · obtain ⟨tf, mf, hloop, hres_pos⟩ := hpos_rr hrd0
              simp only [hk41, ↓reduceIte, mBase, hoS_val] at hres_pos
              let mData : RM := { mBase with stage := .Data, data := rule }
              have hfd : dns_message.ReadMessage.fixed_done { mR with offset := oS, fixed := a2, «have» := 10#usize } fx10 =
                  ok (.Ok (), mData) :=
                hfd_prefix _ (by simp [hk41, lift, hrNew, Library.result_branch_ok, hrd0, mData])
              have hstep2 := hrun10_next mData hfd
              revert hres_pos
              cases hdrd : Dns.decodeRData wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                  (eN + 10) (eN + 10 + rdlen.val) with
              | error errD =>
                rintro ⟨err', hout', hst', hopt', -, -, hfx'⟩
                have hbe_ne41b : (Dns.be16 wire(msg.val) eN == 41) = false := by
                  simp only [beq_eq_false_iff_ne]; exact hbe_ne41
                simp only [Bind.bind, Except.bind, decodeRData_not_opt_err _ _ _ _ _ _ errD hdrd,
                  Bool.false_or, hkind_v, Dns.RRType.opt, hbe_ne41b, Bool.and_false, Bool.or_false]
                exact ⟨tf, mf, by rw [hstep1, hstep2, hloop], Or.inl ⟨err', hout', hst'⟩,
                  hopt_pres mf hopt' hfx'⟩
              | ok vrd =>
                obtain ⟨rd, tbl''⟩ := vrd
                rintro ⟨htf, L', hrep'', hcomp⟩
                simp only [Bind.bind, Except.bind, pure, Except.pure]
                have hmkE : oE = DnsRData.mkUsize (eN + 10 + rdlen.val) :=
                  UScalar.eq_of_val_eq (by rw [hoEv, DnsRData.mkUsize_val _ (by omega)])
                obtain ⟨z, s', hz, hc', hs', hsec', hst', hl', ho', hsc', hhv', hopt', hout'⟩ := hcomp
                have hcomp' : DnsRData.Completed
                    { m with lengths := mf.lengths, offset := DnsRData.mkUsize (eN + 10 + rdlen.val) }
                    mf (.Record (DnsRData.secOf m.section.val) rec0) :=
                  ⟨z, s', hz, hc', hs', hsec', hst', rfl, by simp [ho', mBase, rec0, hmkE],
                    by simp [hsc', mBase, rec0, hmkE], hhv', hopt', hout'⟩
                refine ⟨tf, mf, by rw [hstep1, hstep2, hloop],
                  by omega, hle_rend,
                  by rw [hl']; exact hrep'',
                  decodeRData_prior wire(msg.val) true tbl' (Dns.rdataFormat kind.val cls.val)
                    (eN + 10) (eN + 10 + rdlen.val) (by omega) (by omega)
                    (fun p hp => by have := hbounds.2.2 p hp; omega) rd tbl'' hdrd,
                  hopt', hhv',
                  rec0, hrr_fields.1, hrr_fields.2.1, hrr_fields.2.2, hk41, hlocated hdrd, hcomp'⟩


end DnsMessage
