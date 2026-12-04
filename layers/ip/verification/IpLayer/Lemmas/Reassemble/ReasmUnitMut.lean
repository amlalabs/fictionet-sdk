import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_unit_mut_spec`, `reasm_hold_unheld_spec`, `reasm_hold_other_spec`, `reasm_hold_spec`, `reasm_held_spec`, `reasm_held_empty_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

theorem reasm_unit_mut_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8)
        (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
        let sl := ss.val[idx.val]'h
        let len := if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val
        reasm.Reassembly.unit_mut mem r idx = ok (u, back) ∧
        u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val len ∧
        u.length = sl.head.val + len ∧
        ∀ (u' : Slice U8), u'.length = u.length →
          let r' := back u'
          ReasmWf mem r' ∧
          r'.slots = r.slots ∧ r'.count = r.count ∧ r'.data_max = r.data_max ∧
          r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
          reasm.Reassembly.unit mem r' idx = ok u' ∧
          ∃ bs', mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' ∧
            bs'.length = bs.length ∧
            (∀ b < r.data_max.val / 8,
              bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
                bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
            (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
              p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  have hnf := hnotfree ss hss hidx_vl
  have hsw := hswfs idx.val hidx
  have hhd_le : sl.head.val ≤ 128 := by rw [hslv]; exact hsw.headBound hnf
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  let lenU : Usize := if sl.total = reasm.UNKNOWN then sl.reach else sl.total
  have hlenU_ok : (if sl.total = reasm.UNKNOWN then ok sl.reach else ok sl.total) = ok lenU := by
    dsimp only [lenU]; split_ifs <;> rfl
  have hlenU_val : lenU.val = if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then
      (ss.val[idx.val]'hidx_vl).reach.val else (ss.val[idx.val]'hidx_vl).total.val := by
    dsimp only [lenU]; rw [← hslv]; split_ifs <;> rfl
  have hlenU_le : lenU.val ≤ r.data_max.val := by
    dsimp only [lenU]
    split_ifs with hu
    · rw [hslv]; exact hsw.reachBound
    · rcases hsw.totalBound hnf with hu' | ⟨_, hle⟩
      · exact absurd (by rw [hslv]; exact hu') hu
      · rw [hslv]; exact hle
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨i, hi, hiv⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok i sl.head (by rw [hiv, hbiv, head_val]; omega)
  obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok i lenU (by rw [hiv, hbiv, head_val]; omega)
  obtain ⟨u, idxBackB, hidxB, huv, hul, hidxBackB⟩ := slice_range_index_mut_ok bs i1 i2
    (by rw [hi1v, hi2v]; omega) (by rw [hi2v, hiv, hbiv, head_val]; omega)
  have hi1v' : i1.val = slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val := by
    rw [hi1v, hiv, hbiv, head_val, hslv]
  have hi2v' : i2.val = slotBase r.data_max.val idx.val + 128 + lenU.val := by
    rw [hi2v, hiv, hbiv, head_val]
  have hul' : u.length = (ss.val[idx.val]'hidx_vl).head.val + lenU.val := by
    rw [hul, hi2v', hi1v']
    have : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
    omega
  let back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb :=
    fun s3 => { r with memory := backB (idxBackB s3) }
  refine ⟨hidx_vl, u, back, ?_, ?_, ?_, ?_⟩
  · unfold reasm.Reassembly.unit_mut
    rw [hss, bind_ok, hsl, bind_ok, hbi, bind_ok, hlenU_ok, bind_ok, hmutB, bind_ok]
    show (Std.bind (bi + reasm.HEAD) _) = _
    rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hidxB, bind_ok]
    rfl
  · unfold slotUnitBytes; rw [huv, hi1v', hi2v', hlenU_val]
  · rw [hul', hlenU_val]
  · intro u' hu'len
    let bs' := idxBackB u'
    have hbs'_eq : bs' = bs.setSlice! i1.val u'.val := hidxBackB u'
    have hbs'_len : bs'.length = bs.length := by
      simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
    have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
      hrefB bs' hbs'_len
    have hu'_vlen : u'.val.length = i2.val - i1.val := by
      show u'.length = i2.val - i1.val; rw [hu'len, hul]
    have hblk_same : ∀ b < r.data_max.val / 8,
        bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
          bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
      intro b _
      rw [hbs'_eq, Slice.setSlice!_val]
      apply List.setSlice!_getElem?_suffix
      rw [hu'_vlen, hi2v', hi1v']; unfold slotBlocksOff; omega
    have hother_mem : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
        p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]? := by
      intro j hjne p hp1 hp2
      rw [hbs'_eq]
      have hhd_le' : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
      exact setSlice_preserves_other_slot hjne
        (by rw [hi1v']; omega)
        (by rw [hu'_vlen, hi2v', hi1v']; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2
    have hwf' : ReasmWf mem (back u') := by
      refine
        { laws := hwf.laws
          dataMaxBound := hwf.dataMaxBound
          dataMaxAligned := hwf.dataMaxAligned
          holdingBound := hwf.holdingBound
          memSlices := ⟨ss, bs', hss, hbs'_ref, hcnt, by rw [hbs'_len]; exact hblen, ?_, hheld, huniq⟩ }
      intro j hj
      dsimp only [back] at hj
      by_cases heq : j = idx.val
      · subst heq
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := fun b hb => by rw [hblk_same b hb]; exact hwas.blocks01 b hb
            freeClean := fun hf b hb => by rw [hblk_same b hb]; exact hwas.freeClean hf b hb
            reachBound := hwas.reachBound
            headBound := hwas.headBound
            zeroBound := hwas.zeroBound
            totalBound := hwas.totalBound
            tailClean := fun hne b hge hb => by rw [hblk_same b hb]; exact hwas.tailClean hne b hge hb
            keyCanon := hwas.keyCanon }
      · exact slotWf_of_mem_eq halign (hother_mem j heq) (hswfs j hj)
    have hunit_eq : reasm.Reassembly.unit mem (back u') idx = ok u' := by
      obtain ⟨_, uRes, hunitRes, huRes_val, _, _⟩ :=
        reasm_unit_spec mem (back u') idx hwf' hidx hnotfree ss bs' hss hbs'_ref
      rw [hunitRes]
      congr 1
      apply Aeneas.Std.Slice.ext
      rw [huRes_val]
      unfold slotUnitBytes
      have hbs'_vlen : bs'.val.length = bs.length := hbs'_len
      apply List.ext_getElem
      · dsimp only [back]
        rw [List.slice_length]
        show min (bs'.val.length - _) (_ - _) = u'.length
        have hhd_le' : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
        rw [← hlenU_val, hu'len, hul']; omega
      · intro k hk1 hk2
        dsimp only [back] at hk1 ⊢
        have h1_le : slotBase r.data_max.val idx.val + 128 + lenU.val ≤ bs'.val.length := by omega
        have hk_lt : k < u'.val.length := hk2
        have hk_len : slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + k <
            slotBase r.data_max.val idx.val + 128 + lenU.val := by
          have : k < u'.length := hk_lt
          rw [hu'len, hul'] at this
          have hhd_le' : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
          omega
        have hget := List.getElem?_slice (slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val)
          (slotBase r.data_max.val idx.val + 128 + lenU.val) k bs'.val ⟨h1_le, hk_len⟩
        have hget_rhs : bs'.val[slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + k]? =
            (bs.val.setSlice! i1.val u'.val)[i1.val + k]? := by
          rw [hbs'_eq, Slice.setSlice!_val, ← hi1v']
        rw [hget_rhs] at hget
        have hmid : i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.val.length ∧ i1.val + k < bs.val.length := by
          show i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.length ∧ i1.val + k < bs.length
          rw [hi1v', hu'len, hul'] at *; omega
        rw [List.setSlice!_getElem?_middle bs.val u'.val i1.val _ hmid,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk_lt] at hget
        have hk1_eq : (List.slice (slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val)
            (slotBase r.data_max.val idx.val + 128 + (if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then
              (ss.val[idx.val]'hidx_vl).reach.val else (ss.val[idx.val]'hidx_vl).total.val)) bs'.val)[k]? =
            some (u'.val[k]'hk_lt) := by
          rw [← hlenU_val]; exact hget
        rw [List.getElem?_eq_getElem hk1] at hk1_eq
        exact Option.some.inj hk1_eq
    exact ⟨hwf', rfl, rfl, rfl, rfl, rfl, hunit_eq, bs', hbs'_ref, hbs'_len, hblk_same, hother_mem⟩

/-! ### `hold`, `held`, and `release` -/

/-- Holding slot `idx` when `r.holding = r.count` and every active slot `i ≠ idx`
matches `qrRest`. -/
private theorem reasm_hold_unheld_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hwf : ReasmWf mem r) (hnotHold : r.holding = r.count) (hidx : idx.val < r.count.val)
    (hnotIn : ∀ q, (heldKey, q) ∉ qrRest) (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hother : ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      (∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).phase ≠ .Free ∧ keyOf (ss.val[idx.val]'h).key = heldKey) ∧
      (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
        (ss.val[i]'hilen).phase.isActive = true →
          ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
      (∀ k q, (k, q) ∈ qrRest →
        ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
          (ss.val[i]'hilen).phase.isActive = true ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.hold mem r idx = ok r' ∧
      ReasmHeldInv mem cfg r' qrRest idx heldKey ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧
      reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx ∧
      ∀ ss0 ss1,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss0 →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss1 →
        ∀ (h1 : idx.val < ss0.val.length) (h2 : idx.val < ss1.val.length),
          (ss1.val[idx.val]'h2).key = (ss0.val[idx.val]'h1).key ∧
          (ss1.val[idx.val]'h2).cast = (ss0.val[idx.val]'h1).cast := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  obtain ⟨hidx_info, hact_qr, hqr_act⟩ := hother ss bs hss hbs
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨hidx_nf, hidx_key⟩ := hidx_info hidx_vl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let heldSl : reasm.Slot := { sl with phase := .Held }
  let ss' := ss.set idx heldSl
  have hss'_val : ss'.val = ss.val.set idx.val heldSl := Slice.set_val_eq ss idx heldSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb :=
    { r with slots := backS ss', holding := idx }
  obtain ⟨e', hrec, he'v⟩ := reasm_recount_spec mem r0 ss' hss'_ref (by rw [hss'_len]; exact hcnt)
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb :=
    { r0 with earliest := e' }
  have hhold_ok : reasm.Reassembly.hold mem r idx = ok r' := by
    unfold reasm.Reassembly.hold
    have hnotlt : ¬ (r.holding < r.count) := by show ¬ (r.holding.val < r.count.val); rw [hnotHold]; omega
    simp only [hnotlt, ↓reduceIte, bind_ok]
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show reasm.Reassembly.recount mem { r with slots := backS (idxBackS { sl with phase := .Held }), holding := idx } = ok r'
    rw [hidxBackS]
    exact hrec
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := Nat.le_of_lt hidx
        memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r', r0] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := hwas.blocks01
            freeClean := fun h => nomatch h
            reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hidx_nf
            zeroBound := fun _ => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound hidx_nf
            totalBound := fun _ => by
              show sl.total = reasm.UNKNOWN ∨ sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ r.data_max.val
              rw [hslv]; exact hwas.totalBound hidx_nf
            tailClean := fun _ => by show ∀ b, ceilDiv8 sl.reach.val ≤ b → _; rw [hslv]; exact hwas.tailClean hidx_nf
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hidx_nf }
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hswfs i hi
    · intro i hi
      dsimp only [r', r0] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        constructor
        · intro hh; have := (hheld i hi).mp hh; rw [hnotHold] at this; omega
        · intro hh; exact absurd hh heq
    · intro i j hi hj hne hacti hactj
      dsimp only [r', r0] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val heldSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx; rw [List.getElem_set_self] at hacti; cases hacti
      · by_cases hjidx : j = idx.val
        · subst hjidx; rw [List.getElem_set_self] at hactj; cases hactj
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  have hheld_eq_unit : reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx := by
    unfold reasm.Reassembly.held
    have hnotge : ¬ (r'.holding >= r'.count) := by
      show ¬ (idx.val ≥ r.count.val); omega
    simp only [hnotge, ↓reduceIte]
    unfold reasm.Reassembly.unit
    obtain ⟨sl0, hsl0, hsl0v⟩ := slice_index_ok ss idx hidx_sl
    obtain ⟨sl', hsl', hsl'v⟩ := slice_index_ok ss' idx (by rw [hss'_len]; exact hidx_sl)
    have hfields : sl'.head = sl0.head ∧ sl'.total = sl0.total ∧ sl'.reach = sl0.reach := by
      rw [hsl'v, hsl0v]
      have : ss'.val[idx.val]'(by show idx.val < ss'.length; omega) = heldSl := by
        simp only [hss'_val, List.getElem_set_self]
      rw [this]; simp only [heldSl, hslv, and_self]
    dsimp only [r', r0]
    simp only [hss'_ref, hss, hsl', hsl0, bind_ok]
    have hbase_eq : reasm.Reassembly.base mem { r0 with earliest := e' } idx =
        reasm.Reassembly.base mem r idx := rfl
    rw [hbase_eq, hfields.1, hfields.2.1, hfields.2.2]
  refine ⟨r', hhold_ok, ?_, rfl, rfl, hheld_eq_unit, ?_⟩
  · refine
      { wf := hwf'
        holdingEq := rfl
        heldLt := hidx
        notInQr := hnotIn
        pairwise := hpw
        matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
    rw [hss'_ref, Result.ok.injEq] at hss1; subst hss1
    rw [hbs, Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨he'v, ?_, ?_, ?_⟩
    · intro hh
      have : ss'.val[idx.val]'hh = heldSl := by simp only [hss'_val, List.getElem_set_self]
      rw [this]; show keyOf sl.key = heldKey; rw [hslv]; exact hidx_key
    · intro i hi hilen hact
      have hget : ss'.val[i]'hilen = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hilen) := by
        simp only [hss'_val]
      rw [hget] at hact ⊢
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self] at hact; cases hact
      · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
        exact hact_qr i hi (by simp only [Slice.length] at *; omega) heq hact
    · intro k q hmem
      obtain ⟨i, hicnt, hilen0, hine, hact, hm⟩ := hqr_act k q hmem
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i, hicnt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hm
  · intro ss0 ss1 h0 h1 hl1 hl2
    rw [hss, Result.ok.injEq] at h0; subst h0
    rw [hss'_ref, Result.ok.injEq] at h1; subst h1
    have : ss'.val[idx.val]'hl2 = heldSl := by simp only [hss'_val, List.getElem_set_self]
    rw [this]; simp only [heldSl, hslv, and_self]

/-- Holding slot `idx ≠ r.holding` when every active slot `i ≠ idx` matches `qrRest`
(works whether or not another slot was previously held, and right after `unit_mut`). -/
theorem reasm_hold_other_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hnotIn : ∀ q, (heldKey, q) ∉ qrRest) (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hother : ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      (∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).phase ≠ .Free ∧ keyOf (ss.val[idx.val]'h).key = heldKey) ∧
      (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
        (ss.val[i]'hilen).phase.isActive = true →
          ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
      (∀ k q, (k, q) ∈ qrRest →
        ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
          (ss.val[i]'hilen).phase.isActive = true ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.hold mem r idx = ok r' ∧
      ReasmHeldInv mem cfg r' qrRest idx heldKey ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧
      reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx ∧
      ∀ ss0 ss1,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss0 →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss1 →
        ∀ (h1 : idx.val < ss0.val.length) (h2 : idx.val < ss1.val.length),
          (ss1.val[idx.val]'h2).key = (ss0.val[idx.val]'h1).key ∧
          (ss1.val[idx.val]'h2).cast = (ss0.val[idx.val]'h1).cast := by
  by_cases hlt : r.holding < r.count
  · have hltv : r.holding.val < r.count.val := by scalar_tac
    obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld_iff, huniq⟩ := hwf.memSlices
    obtain ⟨hidx_info, hact_qr, hqr_act⟩ := hother ss bs hss hbs
    let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb := { r with holding := r.count }
    have hwf_slices : ∃ (ss0 : Slice reasm.Slot) (bs0 : Slice U8),
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0 ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0 ∧
        ∃ (hcnt0 : r0.count.val ≤ ss0.length),
          r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length ∧
          (∀ (i : Nat) (hi : i < r0.count.val),
            SlotWf r0.data_max.val bs0 i (ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega))) ∧
          (∀ (i : Nat) (hi : i < r0.count.val), i ≠ r.holding.val →
            ((ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega)).phase = .Held ↔ i = r0.holding.val)) ∧
          (∀ (i j : Nat) (hi : i < r0.count.val) (hj : j < r0.count.val),
            i ≠ j →
            (ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega)).phase.isActive = true →
            (ss0.val[j]'(by simp only [Slice.length] at hcnt0; omega)).phase.isActive = true →
            (ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega)).key ≠
              (ss0.val[j]'(by simp only [Slice.length] at hcnt0; omega)).key) :=
      ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs,
        fun i hi hne => ⟨fun hh => absurd ((hheld_iff i hi).mp hh) hne, fun heq => by dsimp only [r0] at hi heq; omega⟩,
        huniq⟩
    obtain ⟨r1, hfree, hwf1, hcnt1, hdm1, hhold1, hrel1⟩ :=
      reasm_free_wf_spec mem r0 r.holding hwf.laws hwf.dataMaxBound hwf.dataMaxAligned
        (le_refl _) hltv (by dsimp only [r0]; omega) hwf_slices
    have hrel_ok : reasm.Reassembly.release mem r = ok r1 := by
      unfold reasm.Reassembly.release
      have hnotge : ¬ (r.holding >= r.count) := by show ¬ (r.holding.val ≥ r.count.val); omega
      simp only [hnotge, ↓reduceIte]; exact hfree
    obtain ⟨ss1, bs1, hss1, hbs1, hcnt1_le, hblen1, _⟩ := hwf1.memSlices
    obtain ⟨_, hss1_len, hbs1_len, hss1_set, hother_mem1⟩ := hrel1 ss bs ss1 bs1 hss hbs hss1 hbs1
    have hhold_vl : r.holding.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
    have hss1_val := hss1_set hhold_vl
    have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
    have hidx_vl1 : idx.val < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
    have hidx_sl_eq : ss1.val[idx.val]'hidx_vl1 = ss.val[idx.val]'hidx_vl := by
      simp only [hss1_val, List.getElem_set_ne hhold_ne]
    have hhold1_eq : r1.holding = r1.count := by rw [hhold1, hcnt1]
    have hother1 : ∀ ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok bs' →
        (∀ (h : idx.val < ss'.val.length),
          (ss'.val[idx.val]'h).phase ≠ .Free ∧ keyOf (ss'.val[idx.val]'h).key = heldKey) ∧
        (∀ (i : Nat), i < r1.count.val → ∀ (hilen : i < ss'.val.length), i ≠ idx.val →
          (ss'.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss'.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r1.data_max.val bs' i (ss'.val[i]'hilen) (keyOf (ss'.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r1.count.val ∧ ∃ (hilen : i < ss'.val.length), i ≠ idx.val ∧
            (ss'.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r1.data_max.val bs' i (ss'.val[i]'hilen) k q) := by
      intro ss' bs' hss' hbs'
      rw [hss1, Result.ok.injEq] at hss'; subst hss'
      rw [hbs1, Result.ok.injEq] at hbs'; subst hbs'
      refine ⟨fun h => by rw [hidx_sl_eq]; exact hidx_info hidx_vl, ?_, ?_⟩
      · intro i hi hilen hne hact
        have hi0 : i < r.count.val := by rw [← hcnt1]; exact hi
        have hilen0 : i < ss.val.length := by simp only [Slice.length] at hss1_len; omega
        have hget : ss1.val[i]'hilen = (ss.val.set r.holding.val { ss.val[r.holding.val]'hhold_vl with phase := .Free })[i]'(by
            rw [← hss1_val]; exact hilen) := by simp only [hss1_val]
        rw [hget] at hact ⊢
        by_cases hih : i = r.holding.val
        · subst hih; rw [List.getElem_set_self] at hact; cases hact
        · rw [List.getElem_set_ne (Ne.symm hih)] at hact ⊢
          obtain ⟨q, hmem, hm⟩ := hact_qr i hi0 hilen0 hne hact
          have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen
            exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen
          exact ⟨q, hmem, by rw [hdm1]; exact slotMatches_of_mem_eq hwf.dataMaxAligned hblen_i hbs1_len (hother_mem1 i hih) hm⟩
      · intro k q hmem
        obtain ⟨i, hicnt, hilen0, hine, hact, hm⟩ := hqr_act k q hmem
        have hih : i ≠ r.holding.val := by
          intro heq; subst heq
          have hh : (ss.val[r.holding.val]'hilen0).phase = .Held := (hheld_iff r.holding.val hltv).mpr rfl
          rw [hh] at hact; cases hact
        have hilen1 : i < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
        have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen
          exact Nat.le_trans (Nat.mul_le_mul_right _ hicnt) hblen
        refine ⟨i, by rw [hcnt1]; exact hicnt, hilen1, hine, ?_, ?_⟩
        · simp only [hss1_val, List.getElem_set_ne (Ne.symm hih)]; exact hact
        · simp only [hss1_val, List.getElem_set_ne (Ne.symm hih), hdm1]
          exact slotMatches_of_mem_eq hwf.dataMaxAligned hblen_i hbs1_len (hother_mem1 i hih) hm
    obtain ⟨r', hhold1_run, hheldInv', hcnt', hdm', hheld_u1, hkc'⟩ :=
      reasm_hold_unheld_spec mem cfg r1 qrRest idx heldKey hwf1 hhold1_eq (by rw [hcnt1]; exact hidx)
        hnotIn hpw hother1
    have hhold_full : reasm.Reassembly.hold mem r idx = ok r' := by
      unfold reasm.Reassembly.hold at hhold1_run ⊢
      have hnotlt1 : ¬ (r1.holding < r1.count) := by show ¬ (r1.holding.val < r1.count.val); rw [hhold1_eq]; omega
      simp only [hlt, ↓reduceIte, hrel_ok, bind_ok]
      simp only [hnotlt1, ↓reduceIte, bind_ok] at hhold1_run
      exact hhold1_run
    have hunit_eq : reasm.Reassembly.unit mem r1 idx = reasm.Reassembly.unit mem r idx := by
      have hnf : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss' →
          ∀ (h : idx.val < ss'.val.length), (ss'.val[idx.val]'h).phase ≠ .Free := fun ss' h' h => by
        rw [hss, Result.ok.injEq] at h'; subst h'; exact (hidx_info h).1
      have hnf1 : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
          ∀ (h : idx.val < ss'.val.length), (ss'.val[idx.val]'h).phase ≠ .Free := fun ss' h' h => by
        rw [hss1, Result.ok.injEq] at h'; subst h'; rw [hidx_sl_eq]; exact (hidx_info hidx_vl).1
      obtain ⟨_, u, hu, hulen, huv⟩ := reasm_unit_spec mem r idx hwf hidx hnf ss bs hss hbs
      obtain ⟨_, u1, hu1, hu1len, hu1v⟩ := reasm_unit_spec mem r1 idx hwf1 (by rw [hcnt1]; exact hidx) hnf1 ss1 bs1 hss1 hbs1
      rw [hu, hu1]; congr 1
      rw [Slice.eq_iff]
      apply List.ext_getElem?
      intro j
      have hdm1_eq : r1.data_max.val = r.data_max.val := congrArg UScalar.val hdm1
      rw [hu1len, hulen, hidx_sl_eq, hdm1_eq]
      set tlen := if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then (ss.val[idx.val]'hidx_vl).reach.val
          else (ss.val[idx.val]'hidx_vl).total.val
      unfold slotUnitBytes
      simp only [List.slice, List.getElem?_take, List.getElem?_drop]
      split_ifs with hj
      · have hslot_wf := hswfs idx.val hidx
        have hhd_le : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := hslot_wf.headBound (hidx_info hidx_vl).1
        have htot_le : tlen ≤ r.data_max.val := by
          dsimp only [tlen]
          by_cases htu : (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN
          · simp only [htu, ↓reduceIte]; exact hslot_wf.reachBound
          · simp only [htu, ↓reduceIte]
            rcases hslot_wf.totalBound (hidx_info hidx_vl).1 with h1 | h2
            · exact absurd h1 htu
            · exact h2.2
        have hbase_le : slotBase r.data_max.val idx.val ≤ slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + j := by omega
        have hbase_lt : slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + j < slotBase r.data_max.val (idx.val + 1) := by
          have hsucc : slotBase r.data_max.val (idx.val + 1) = slotBase r.data_max.val idx.val + slotBytesNat r.data_max.val := by
            unfold slotBase; rw [Nat.succ_mul]
          unfold slotBytesNat at hsucc; omega
        exact hother_mem1 idx.val (Ne.symm hhold_ne) _ hbase_le hbase_lt
      · rfl
    exact ⟨r', hhold_full, hheldInv', by rw [hcnt', hcnt1], by rw [hdm', hdm1], hheld_u1.trans hunit_eq,
      fun ss0 ss2 h0 h2 hl1 hl2 => by
        rw [hss, Result.ok.injEq] at h0; subst h0
        have := hkc' ss1 ss2 hss1 h2 hidx_vl1 hl2
        rw [hidx_sl_eq] at this; exact this⟩
  · have hnotHold : r.holding = r.count := UScalar.eq_of_val_eq (by
      have hge : r.count.val ≤ r.holding.val := by
        have : ¬ (r.holding.val < r.count.val) := hlt; omega
      have hle := hwf.holdingBound; omega)
    exact reasm_hold_unheld_spec mem cfg r qrRest idx heldKey hwf hnotHold hidx hnotIn hpw hother

/-- `reasm.Reassembly.hold` directly under `ReasmInv`. -/
theorem reasm_hold_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
        let k := keyOf (ss.val[idx.val]'h).key
        reasm.Reassembly.hold mem r idx = ok r' ∧
        ReasmHeldInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k))) idx k ∧
        r'.count = r.count ∧ r'.data_max = r.data_max ∧
        reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hcnt, _, hswfs, hheld_iff, huniq⟩ := hinv.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hidx_act := hact ss hss hidx_vl
  have hidx_nf : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by
    intro hf; rw [hf] at hidx_act; cases hidx_act
  have hhold_ne : r.holding.val ≠ idx.val := by
    intro heq
    have hh : (ss.val[idx.val]'hidx_vl).phase = .Held := (hheld_iff idx.val hidx).mpr heq.symm
    rw [hh] at hidx_act; cases hidx_act
  have hidx_canon : KeyCanonical (ss.val[idx.val]'hidx_vl).key := (hswfs idx.val hidx).keyCanon hidx_nf
  let k := keyOf (ss.val[idx.val]'hidx_vl).key
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  obtain ⟨r', hhold, hheldInv, hcnt', hdm', hunit, _⟩ :=
    reasm_hold_other_spec mem cfg r (qr.filter (fun e => decide (e.1 ≠ k))) idx k
      hinv.wf hidx hhold_ne (fun q hm => by rw [List.mem_filter] at hm; simp at hm)
      (pairwise_filter hinv.pairwise k)
      (fun ss1 bs1 h1 hb1 => by
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hbs, Result.ok.injEq] at hb1; subst hb1
        refine ⟨fun _ => ⟨hidx_nf, rfl⟩, ?_, ?_⟩
        · intro i hi hilen hne hacti
          obtain ⟨qi, hmemi, hmi⟩ := hact_qr i hi hilen hacti
          refine ⟨qi, List.mem_filter.mpr ⟨hmemi, decide_eq_true ?_⟩, hmi⟩
          intro hkeq
          exact huniq i idx.val hi hidx hne hacti hidx_act (keyOf_inj hmi.keyCanon hidx_canon hkeq)
        · intro k' q' hmem'
          rw [List.mem_filter] at hmem'
          obtain ⟨hmem_qr, hkne⟩ := hmem'
          simp only [decide_eq_true_eq] at hkne
          obtain ⟨i, hicnt, hilen, hacti, hmi⟩ := hqr_act k' q' hmem_qr
          have hine : i ≠ idx.val := by intro heq; subst heq; exact hkne hmi.keyEq
          exact ⟨i, hicnt, hilen, hine, hacti, hmi⟩)
  exact ⟨hidx_vl, r', hhold, hheldInv, hcnt', hdm', hunit⟩

theorem reasm_held_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    reasm.Reassembly.held mem r = reasm.Reassembly.unit mem r heldAt := by
  unfold reasm.Reassembly.held
  rw [hheld.holdingEq]
  have hnotge : ¬ (heldAt >= r.count) := by
    show ¬ (heldAt.val ≥ r.count.val)
    have := hheld.heldLt; omega
  simp only [hnotge, ↓reduceIte]

theorem reasm_held_empty_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.held mem r = ok (Array.to_slice (Std.Array.empty U8)) := by
  unfold reasm.Reassembly.held
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

/-- `reasm.Reassembly.release` under `ReasmHeldInv`: frees the held slot,
recounts `earliest`, and restores `ReasmInv mem cfg r' qr` with `r'.holding = r'.count`. -/
theorem reasm_release_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    ∃ r', reasm.Reassembly.release mem r = ok r' ∧
      ReasmInv mem cfg r' qr ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r'.count := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld_iff, huniq⟩ := hheld.wf.memSlices
  obtain ⟨_, _, hact_qr, hqr_act⟩ := hheld.matchSlices ss bs hss hbs
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb := { r with holding := r.count }
  have hfree := reasm_free_other_spec mem cfg r0 qr heldAt hheld.wf.laws hheld.wf.dataMaxBound
    hheld.wf.dataMaxAligned (le_refl _) hheld.heldLt (by dsimp only [r0]; have := hheld.heldLt; omega) hheld.pairwise
    ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs,
      fun i hi hne => ⟨fun hh => absurd ((hheld_iff i hi).mp hh) (by rw [hheld.holdingEq]; exact hne),
        fun heq => by dsimp only [r0] at hi heq; omega⟩,
      huniq,
      fun i hi hilen _ hact => hact_qr i hi hilen hact,
      fun k q hmem => by
        obtain ⟨i, hicnt, hilen, hact, hm⟩ := hqr_act k q hmem
        have hine : i ≠ heldAt.val := by
          intro heq; subst heq
          have hh : (ss.val[heldAt.val]'hilen).phase = .Held :=
            (hheld_iff heldAt.val hheld.heldLt).mpr (congrArg UScalar.val hheld.holdingEq.symm)
          rw [hh] at hact; cases hact
        exact ⟨i, hicnt, hilen, hine, hact, hm⟩⟩
  obtain ⟨r', hok, hinv', hcnt', hdm', hhold'⟩ := hfree
  refine ⟨r', ?_, hinv', hcnt', hdm', by rw [hhold', hcnt']⟩
  unfold reasm.Reassembly.release
  rw [hheld.holdingEq]
  have hnotge : ¬ (heldAt >= r.count) := by
    show ¬ (heldAt.val ≥ r.count.val)
    have := hheld.heldLt; omega
  simp only [hnotge, ↓reduceIte]
  exact hok

/-- `reasm.Reassembly.release` is a no-op when nothing is held (`r.holding = r.count`). -/
theorem reasm_release_noop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.release mem r = ok r := by
  unfold reasm.Reassembly.release
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

/-! ### Recoverability: draining `Whole.State.reasm` via `expireReasm4`/`expireReasm6` -/

/-- Condition under which an IPv4 reassembly entry may expire silently (`owe = []`)
in `Whole.Step.expireReasm4`: no offset-zero fragment, abandoned, ICMPv4 error
suppressed by RFC 1122 section 3.2.2, directed broadcast, or no route back to source. -/
def V4SilentExpire (cfg : HostConfig) (paths : HostPaths)
    (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  r.zero = none ∨ r.abandoned = true ∨
  ∃ z, r.zero = some z ∧
    (FictionetSpec.Ip.Icmp4ErrorSuppressed false
      (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩ ∨
     (hostAddresses cfg).directedBroadcast (addr4 (destination4 z.header)) ∨
     (∀ out x, FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
          broadcastTo4 cfg (destination4 z.header)⟩
        .reassemblyTimeout out x →
        ¬ ∃ hop, FirstHop cfg paths (Whole.key4Datagram out) hop))

/-- Condition under which an IPv4 reassembly entry can expire in `Whole.Step.expireReasm4`,
either silently (`owe = []`) or emitting frames `owe ≠ []` all satisfying `P`. -/
def V4ExpirableWith (cfg : HostConfig) (paths : HostPaths)
    (P : StackBoundary.Frame → Prop) (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  V4SilentExpire cfg paths r ∨
  ∃ owe z out x,
    owe ≠ [] ∧ (∀ f ∈ owe, P f) ∧
    r.zero = some z ∧ r.abandoned = false ∧
    Whole.Carries4Reply (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram out))) out owe ∧
    FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x

private theorem max_deadline_ge (cfg : HostConfig)
    (entries : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (t : Nat) :
    let t' := entries.foldl (fun acc e => max acc (e.2.first + timeout cfg e.1)) t
    t ≤ t' ∧ ∀ e ∈ entries, e.2.first + timeout cfg e.1 ≤ t' := by
  induction entries generalizing t with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max t (a.2.first + timeout cfg a.1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro e he
    rcases he with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e hmem

/-- Some entry of a nonempty table has the earliest deadline. -/
private theorem exists_min_deadline (cfg : HostConfig)
    (l : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (h : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, x.2.first + timeout cfg x.1 ≤ y.2.first + timeout cfg y.1 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a rest ih =>
    by_cases hr : rest = []
    · subst hr
      exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨x, hx, hmin⟩ := ih hr
      by_cases hle : a.2.first + timeout cfg a.1 ≤ x.2.first + timeout cfg x.1
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin y hy)
      · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hmin y hy

/-- Expire the reassemblies one by one, the earliest deadline first, each at its own deadline (so no
other one is past its deadline at that moment): `OnTimeLog` stays, every event is timed between the
earliest deadline `t0` and the latest `T`, and nothing crosses the layer's edges. -/
private theorem drain_reasm_aux (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (t0 T : Nat) :
    ∀ (n : Nat) (l : List Whole.Ev) (q : Whole.State),
      q.reasm.length ≤ n →
      q.held = none →
      IpLayerRuns.Runs cfg ch l q →
      Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time l →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      (∀ e ∈ q.reasm, t0 ≤ e.2.first + timeout cfg e.1 ∧ e.2.first + timeout cfg e.1 ≤ T) →
      (∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) →
      ∃ (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
        IpLayerRuns.Runs cfg ch (l ++ ext) q' ∧
        Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ ext) ∧
        (∀ e ∈ ext, (Whole.whole cfg ch).below e = [] ∧ (Whole.whole cfg ch).above e = [] ∧
          (Whole.whole cfg ch).up e = [] ∧ (Whole.whole cfg ch).down e = [] ∧
          ∃ te, (Whole.whole cfg ch).time e = some te ∧ t0 ≤ te ∧ te ≤ T) ∧
        (∀ f ∈ added, P f) ∧
        q'.reasm = [] ∧
        q'.owed = q.owed ++ added ∧
        q'.paths = q.paths ∧
        q'.errors6 = q.errors6 ∧
        q'.sent4 = q.sent4 ∧
        q'.sent6 = q.sent6 ∧
        q'.sent6Frag = q.sent6Frag ∧
        q'.held = none := by
  intro n
  induction n with
  | zero =>
    intro l q hlen hheld hrun hlog _ _ _
    have hnil : q.reasm = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨[], [], q, (by rw [List.append_nil]; exact hrun), (by rw [List.append_nil]; exact hlog),
      (fun _ h => nomatch h), (fun _ h => nomatch h), hnil, by simp, rfl, rfl, rfl, rfl, rfl, hheld⟩
  | succ n ih =>
    intro l q hlen hheld hrun hlog hunf hdl hv4
    by_cases hne : q.reasm = []
    · exact ⟨[], [], q, (by rw [List.append_nil]; exact hrun), (by rw [List.append_nil]; exact hlog),
        (fun _ h => nomatch h), (fun _ h => nomatch h), hne, by simp, rfl, rfl, rfl, rfl, rfl, hheld⟩
    obtain ⟨⟨k, r⟩, hmem, hmin⟩ := exists_min_deadline cfg q.reasm hne
    have hunf_r : ¬ ∃ n z, Finished r n z := hunf (k, r) hmem
    obtain ⟨hdl_lo, hdl_hi⟩ := hdl (k, r) hmem
    have hfilt_len : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length ≤ n := by
      have hlt : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length < q.reasm.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨(k, r), hmem, by simp⟩
      omega
    have hstep_ex : ∃ (ev : Whole.Ev) (owe : List StackBoundary.Frame) (q1 : Whole.State),
        Whole.Step cfg ch q ev q1 ∧
        (Whole.whole cfg ch).below ev = [] ∧ (Whole.whole cfg ch).above ev = [] ∧
        (Whole.whole cfg ch).up ev = [] ∧ (Whole.whole cfg ch).down ev = [] ∧
        (Whole.whole cfg ch).time ev = some (r.first + timeout cfg k) ∧
        (∀ f ∈ owe, P f) ∧
        q1 = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) } := by
      cases hk : k with
      | v4 s d p i =>
        subst hk
        rcases hv4 (.v4 s d p i) r hmem ⟨s, d, p, i, rfl⟩ with hsil | ⟨owe, z, out, x, hne', hP, hz, hab, hcar, herr⟩
        · refine ⟨.expireReasm4 (r.first + timeout cfg (.v4 s d p i)) (.v4 s d p i) [], [], _, ?_,
            rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), rfl⟩
          refine ⟨r, hmem, ⟨s, d, p, i, rfl⟩, Nat.le_refl _, hunf_r, Or.inl ⟨rfl, ?_⟩, ?_⟩
          · rcases hsil with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · cases q; simp_all
        · refine ⟨.expireReasm4 (r.first + timeout cfg (.v4 s d p i)) (.v4 s d p i) owe, owe, _, ?_,
            rfl, rfl, rfl, rfl, rfl, hP, rfl⟩
          refine ⟨r, hmem, ⟨s, d, p, i, rfl⟩, Nat.le_refl _, hunf_r,
            Or.inr ⟨hne', z, out, x, hz, hab, hcar, herr⟩, ?_⟩
          cases q; simp_all
      | v6 s d i =>
        subst hk
        refine ⟨.expireReasm6 (r.first + timeout cfg (.v6 s d i)) (.v6 s d i) none, [], _, ?_,
          rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), rfl⟩
        refine ⟨r, hmem, ⟨s, d, i, rfl⟩, Nat.le_refl _, hunf_r, trivial, ?_⟩
        cases q; simp_all [Whole.State.owe]
    obtain ⟨ev, owe, q1, hstep, hbel, habv, hup, hdn, htm, hPowe, hq1⟩ := hstep_ex
    have hrun1 : IpLayerRuns.Runs cfg ch (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep
    have hlog1 : Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ [ev]) := by
      refine IpLayerRuns.onTimeLog_snoc hlog hrun ?_
      rintro t ht ⟨k', r', hm', _, hlt⟩
      rw [htm, Option.some.injEq] at ht
      have := hmin (k', r') hm'
      simp only at this
      omega
    have hunf1 : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z := by
      intro e he; rw [hq1] at he
      exact hunf e (List.mem_of_mem_filter he)
    have hdl1 : ∀ e ∈ q1.reasm, t0 ≤ e.2.first + timeout cfg e.1 ∧ e.2.first + timeout cfg e.1 ≤ T := by
      intro e he; rw [hq1] at he
      exact hdl e (List.mem_of_mem_filter he)
    have hv4_1 : ∀ k' r', (k', r') ∈ q1.reasm → (∃ s d p i, k' = .v4 s d p i) →
        V4ExpirableWith cfg q1.paths P r' := by
      intro k' r' hmem' hk'
      rw [hq1] at hmem' ⊢
      exact hv4 k' r' (List.mem_of_mem_filter hmem') hk'
    obtain ⟨ext, added, q', hrun', hlog', hio', hPadd, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f',
      hheld'⟩ :=
      ih (l ++ [ev]) q1 (by rw [hq1]; exact hfilt_len) (by rw [hq1]; exact hheld) hrun1 hlog1 hunf1 hdl1 hv4_1
    refine ⟨ev :: ext, owe ++ added, q', ?_, ?_, ?_, ?_, hreasm', ?_,
      by rw [hpaths', hq1], by rw [herr6', hq1], by rw [hs4', hq1],
      by rw [hs6', hq1], by rw [hs6f', hq1], hheld'⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrun'
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlog'
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem'
      · exact ⟨hbel, habv, hup, hdn, _, htm, hdl_lo, hdl_hi⟩
      · exact hio' e hmem'
    · intro f hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact hPowe f h1
      · exact hPadd f h2
    · rw [howed', hq1, List.append_assoc]

/-- General reassembly drain: a run's state `q` with `q.held = none`, every slot unfinished and not past
its deadline at `t` (`t ≤ first + timeout`), and IPv4 slots expirable with `P`-frames: expiring the
slots in order of deadline, each at its own deadline, empties `q.reasm`, keeps the log on time, and
appends only `P`-satisfying frames to `q.owed`. Every event is timed at some `te` with `t ≤ te ≤ T`. -/
theorem reasm_drain_recoverable_with_owe (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (l : List Whole.Ev) (q : Whole.State) (t : Nat)
    (hheld : q.held = none)
    (hrun : IpLayerRuns.Runs cfg ch l q)
    (hlog : Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time l)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hdl : ∀ e ∈ q.reasm, t ≤ e.2.first + timeout cfg e.1)
    (hv4 : ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) :
    ∃ (T : Nat) (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
      t ≤ T ∧
      IpLayerRuns.Runs cfg ch (l ++ ext) q' ∧
      Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ ext) ∧
      (∀ e ∈ ext, (Whole.whole cfg ch).below e = [] ∧ (Whole.whole cfg ch).above e = [] ∧
        (Whole.whole cfg ch).up e = [] ∧ (Whole.whole cfg ch).down e = [] ∧
        ∃ te, (Whole.whole cfg ch).time e = some te ∧ t ≤ te ∧ te ≤ T) ∧
      (∀ f ∈ added, P f) ∧
      q'.reasm = [] ∧
      q'.owed = q.owed ++ added ∧
      q'.paths = q.paths ∧
      q'.errors6 = q.errors6 ∧
      q'.sent4 = q.sent4 ∧
      q'.sent6 = q.sent6 ∧
      q'.sent6Frag = q.sent6Frag ∧
      q'.held = none := by
  obtain ⟨ht_le, hbound⟩ := max_deadline_ge cfg q.reasm t
  obtain ⟨ext, added, q', hrun', hlog', hio', hP, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f', hheld'⟩ :=
    drain_reasm_aux cfg ch P t (q.reasm.foldl (fun acc e => max acc (e.2.first + timeout cfg e.1)) t)
      q.reasm.length l q (Nat.le_refl _) hheld hrun hlog hunf
      (fun e he => ⟨hdl e he, hbound e he⟩) hv4
  exact ⟨_, ext, added, q', ht_le, hrun', hlog', hio', hP, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f',
    hheld'⟩

end Engine

end IpLayerReassemble
