import IpLayer.Lemmas.Reassemble.FreeSlices
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc
import IpLayer.Inv.Reasm.Builders
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Arrive.SlotsMove
import IpLayer.Lemmas.Reassemble.ReasmOpenWf

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_unit_mut_spec`, `reasm_hold_unheld_spec`, `reasm_hold_other_spec`, `reasm_hold_spec`, `reasm_held_spec`, `reasm_held_empty_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The octets `bs'` of `r'` after a unit is written back into slot `idx` of `r` (octets `bs`): the same
length, the slot's block marks and every other slot's octets unchanged. -/
structure UnitMemoryKept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (bs bs' : Slice U8) : Prop where
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs'
  len_eq : bs'.length = bs.length
  marks_same : ∀ b < r.data_max.val / 8,
      bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
        bs.val[slotBlocksOff r.data_max.val idx.val + b]?
  others_same : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?

/-- Writing the unit `u'` back into slot `idx` of `r` (octets `bs`) gives `r'`: well-formed, with the same
slots, count, `data_max`, holding and deadline, the unit read back, and the other octets kept. -/
structure UnitWrittenBack (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (bs : Slice U8) (u' : Slice U8)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  wf : ReasmWf mem r'
  slots_eq : r'.slots = r.slots
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  unit_eq : reasm.Reassembly.unit mem r' idx = ok u'
  memory : ∃ bs', UnitMemoryKept mem r r' idx bs bs'

/-- What `reasm.Reassembly.unit_mut` returns for slot `idx` (read as `sl`, its data `len` bytes long): the
slot's unit `u`, and the `back` that writes a unit of the same length over it and leaves the rest. -/
structure UnitMutPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (bs : Slice U8)
    (u : Slice U8) (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (sl : reasm.Slot) (len : Nat) : Prop where
  ok_eq : reasm.Reassembly.unit_mut mem r idx = ok (u, back)
  val_eq : u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val len
  len_eq : u.length = sl.head.val + len
  /-- Writing a unit of the same length back changes only the slot's unit bytes. -/
  write_back : ∀ (u' : Slice U8), u'.length = u.length →
      let r' := back u'
      UnitWrittenBack mem r idx bs u' r'

theorem reasm_unit_mut_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8)
        (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
        let sl := ss.val[idx.val]'h
        let len := if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val
        UnitMutPost mem r idx bs u back sl len := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  have hheld := hsl0.held_iff
  have huniq := hsl0.keys_distinct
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
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) (Nat.le_of_add_right_le hblen)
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
  obtain ⟨u, idxBackB, hrange_post⟩ := slice_range_index_mut_ok bs i1 i2
    (by rw [hi1v, hi2v]; omega) (by rw [hi2v, hiv, hbiv, head_val]; omega)
  have hidxB := hrange_post.ok_eq
  have huv := hrange_post.val_eq
  have hul := hrange_post.len_eq
  have hidxBackB := hrange_post.back_eq
  have hi1v' : i1.val = slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val := by
    rw [hi1v, hiv, hbiv, head_val, hslv]
  have hi2v' : i2.val = slotBase r.data_max.val idx.val + 128 + lenU.val := by
    rw [hi2v, hiv, hbiv, head_val]
  have hul' : u.length = (ss.val[idx.val]'hidx_vl).head.val + lenU.val := by
    rw [hul, hi2v', hi1v']
    have : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
    omega
  let back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    fun s3 => { r with memory := backB (idxBackB s3) }
  refine ⟨hidx_vl, u, back, { ok_eq := ?_, val_eq := ?_, len_eq := ?_, write_back := ?_ }⟩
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
      refine hwf.with_memory hsl0 bs' ?memoryRef ?memoryFit ?slotWf
      case memoryRef => exact hbs'_ref
      case memoryFit => rw [hbs'_len]; exact hblen
      case slotWf =>
        intro j hj _
        by_cases heq : j = idx.val
        · subst heq
          exact (hswfs idx.val hidx).frame [] (by reasm_same [hblk_same]) (by reasm_rest)
        · exact slotWf_of_mem_eq halign (hother_mem j heq) (hswfs j hj)
    have hunit_eq : reasm.Reassembly.unit mem (back u') idx = ok u' := by
      obtain ⟨_, uRes, hunit_post⟩ :=
        reasm_unit_spec mem (back u') idx hwf' hidx hnotfree ss bs' hss hbs'_ref
      have hunitRes := hunit_post.ok_eq
      have huRes_val := hunit_post.val_eq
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
    exact { wf := hwf', slots_eq := rfl, count_eq := rfl, data_max_eq := rfl, holding_eq := rfl,
            earliest_eq := rfl, unit_eq := hunit_eq,
            memory := ⟨bs', { memory_ref := hbs'_ref, len_eq := hbs'_len, marks_same := hblk_same,
                              others_same := hother_mem }⟩ }

/-! ### `hold`, `held`, and `release` -/

/-- What `reasm.Reassembly.hold` of slot `idx` returns: `r'` holding slot `idx` (key `heldKey`) with the
other active slots matching `qrRest`, whose held unit is slot `idx`'s unit in `r`, with its key and cast. -/
structure HoldPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.hold mem r idx = ok r'
  held_inv : ReasmHeldInv mem cfg r' qrRest idx heldKey
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  /-- The held unit of `r'` is slot `idx`'s unit in `r`. -/
  held_eq : reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx
  /-- Slot `idx` keeps its key and cast. -/
  slot_kept : ∀ ss0 ss1,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss0 →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss1 →
      ∀ (h1 : idx.val < ss0.val.length) (h2 : idx.val < ss1.val.length),
        (ss1.val[idx.val]'h2).key = (ss0.val[idx.val]'h1).key ∧
        (ss1.val[idx.val]'h2).cast = (ss0.val[idx.val]'h1).cast

/-- Holding slot `idx` when `r.holding = r.count` and every active slot `i ≠ idx`
matches `qrRest`. -/
private theorem reasm_hold_unheld_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hwf : ReasmWf mem r) (hnotHold : r.holding = r.count) (hidx : idx.val < r.count.val)
    (hnotIn : ∀ q, (heldKey, q) ∉ qrRest) (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hturn : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      TurnsOrdered r.count.val ss qrRest)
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
    ∃ r', HoldPost mem cfg r qrRest idx heldKey r' := by
  obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hheld := hsl.held_iff
  have huniq := hsl.keys_distinct
  obtain ⟨hidx_info, hact_qr, hqr_act⟩ := hother ss bs hss hbs
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨hidx_nf, hidx_key⟩ := hidx_info hidx_vl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let heldSl : reasm.Slot := { sl with phase := .Held }
  let ss' := ss.set idx heldSl
  have hss'_val : ss'.val = ss.val.set idx.val heldSl := Slice.set_val_eq ss idx heldSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    { r with slots := backS ss', holding := idx }
  obtain ⟨e', hrec, he'v⟩ := reasm_recount_spec mem r0 ss' hss'_ref (by rw [hss'_len]; exact hcnt)
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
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
    refine ReasmWf.congr (r := r0) rfl rfl rfl rfl rfl
      (hwf.with_slots_holding hsl ss'
        ?holdingBound ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct ?turnsValid)
    case turnsValid =>
      exact hsl.turns_valid.of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' => by
        rw [show ss'.val[i]'hl' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hl') by
          simp only [hss'_val]]
        by_cases heq : i = idx.val
        · subst heq; rw [List.getElem_set_self]; show sl.turn = _; exact congrArg reasm.Slot.turn hslv
        · rw [List.getElem_set_ne (Ne.symm heq)]
    case holdingBound => exact Nat.le_of_lt hidx
    case slotsRef => exact hss'_ref
    case countLe => rw [hss'_len]; exact hcnt
    case slotWf =>
      intro i hi hil'
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hfree : heldSl.phase = .Free ↔ (ss.val[idx.val]'hidx_vl).phase = .Free :=
          ⟨(fun h => nomatch h), fun h => absurd h hidx_nf⟩
        exact (hswfs idx.val hidx).frame [.slot .phase] (by reasm_same [hslv, hfree]) (by reasm_rest)
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hswfs i hi
    case heldIff =>
      intro i hi hil'
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        constructor
        · intro hh; have := (hheld i hi).mp hh; rw [hnotHold] at this; omega
        · intro hh; exact absurd hh heq
    case keysDistinct =>
      intro i j hi hj hili hilj hne hacti hactj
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
  refine ⟨r', { ok_eq := hhold_ok, held_inv := ?_, count_eq := rfl, data_max_eq := rfl,
                held_eq := hheld_eq_unit, slot_kept := ?_ }⟩
  · refine
      { wf := hwf'
        holdingEq := rfl
        heldLt := hidx
        notInQr := hnotIn
        pairwise := hpw
        matchSlices := fun ss1 bs1 hss1 hbs1 => ?_
        turnOrder := fun ss1 hss1 => by
          rw [hss'_ref, Result.ok.injEq] at hss1; subst hss1
          exact (hturn ss hss).of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' hact => by
            have hget : ss'.val[i]'hl' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hl') := by
              simp only [hss'_val]
            rw [hget] at hact ⊢
            by_cases heq : i = idx.val
            · subst heq; rw [List.getElem_set_self] at hact; cases hact
            · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
              exact ⟨hact, rfl, rfl⟩ }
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
      obtain ⟨i, hslot⟩ := other_slot_for (hqr_act k q hmem)
      have hicnt := hslot.lt_count
      have hilen0 := hslot.lt_len
      have hine := hslot.ne_idx
      have hact := hslot.active
      have hm := hslot.slot_matches
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i,
          { lt_count := hicnt, lt_len := hilen', active := ?_, slot_matches := ?_ }⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hm
  · intro ss0 ss1 h0 h1 hl1 hl2
    rw [hss, Result.ok.injEq] at h0; subst h0
    rw [hss'_ref, Result.ok.injEq] at h1; subst h1
    have : ss'.val[idx.val]'hl2 = heldSl := by simp only [hss'_val, List.getElem_set_self]
    rw [this]; simp only [heldSl, hslv, and_self]

/-- Holding slot `idx ≠ r.holding` when every active slot `i ≠ idx` matches `qrRest`
(works whether or not another slot was previously held, and right after `unit_mut`). -/
theorem reasm_hold_other_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hnotIn : ∀ q, (heldKey, q) ∉ qrRest) (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hturn : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      TurnsOrdered r.count.val ss qrRest)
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
    ∃ r', HoldPost mem cfg r qrRest idx heldKey r' := by
  by_cases hlt : r.holding < r.count
  · have hltv : r.holding.val < r.count.val := by scalar_tac
    obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
    have hss := hsl.slots_ref
    have hbs := hsl.memory_ref
    have hcnt := hsl.count_le
    have hblen := hsl.memory_fit
    have hswfs := hsl.slot_wf
    have hheld_iff := hsl.held_iff
    have huniq := hsl.keys_distinct
    obtain ⟨hidx_info, hact_qr, hqr_act⟩ := hother ss bs hss hbs
    let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with holding := r.count }
    have hwf_slices := FreeSlices.slices (mem := mem) (r := r0) (idx := r.holding)
      { slots_ref := hss, memory_ref := hbs, count_le := hcnt, memory_fit := hblen, slot_wf := hswfs,
        held_iff_other := fun i hi hne =>
          ⟨fun hh => absurd ((hheld_iff i hi).mp hh) hne, fun heq => by dsimp only [r0] at hi heq; omega⟩,
        keys_distinct := huniq,
        turns_valid := hsl.turns_valid }
    obtain ⟨r1, hfree_post⟩ :=
      reasm_free_wf_spec mem r0 r.holding hwf.laws hwf.dataMaxBound hwf.dataMaxAligned
        (le_refl _) hltv (by dsimp only [r0]; omega) hwf_slices
    have hfree := hfree_post.ok_eq
    have hwf1 := hfree_post.wf
    have hcnt1 := hfree_post.count_eq
    have hdm1 := hfree_post.data_max_eq
    have hhold1 := hfree_post.holding_eq
    have hrel1 := hfree_post.slices_after
    have hrel_ok : reasm.Reassembly.release mem r = ok r1 := by
      unfold reasm.Reassembly.release
      have hnotge : ¬ (r.holding >= r.count) := by show ¬ (r.holding.val ≥ r.count.val); omega
      simp only [hnotge, ↓reduceIte]; exact hfree
    obtain ⟨ss1, bs1, hsl1⟩ := hwf1.memSlices
    have hss1 := hsl1.slots_ref
    have hbs1 := hsl1.memory_ref
    have hcnt1_le := hsl1.count_le
    have hblen1 := hsl1.memory_fit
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
            exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) (Nat.le_of_add_right_le hblen)
          exact ⟨q, hmem, by rw [hdm1]; exact slotMatches_of_mem_eq hwf.dataMaxAligned hblen_i hbs1_len (hother_mem1 i hih) hm⟩
      · intro k q hmem
        obtain ⟨i, hslot⟩ := other_slot_for (hqr_act k q hmem)
        have hicnt := hslot.lt_count
        have hilen0 := hslot.lt_len
        have hine := hslot.ne_idx
        have hact := hslot.active
        have hm := hslot.slot_matches
        have hih : i ≠ r.holding.val := by
          intro heq; subst heq
          have hh : (ss.val[r.holding.val]'hilen0).phase = .Held := (hheld_iff r.holding.val hltv).mpr rfl
          rw [hh] at hact; cases hact
        have hilen1 : i < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
        have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen
          exact Nat.le_trans (Nat.mul_le_mul_right _ hicnt) (Nat.le_of_add_right_le hblen)
        refine OtherSlotFor.slot (i := i)
            { lt_count := (by rw [hcnt1]; exact hicnt), lt_len := hilen1, ne_idx := hine, active := ?_,
              slot_matches := ?_ }
        · simp only [hss1_val, List.getElem_set_ne (Ne.symm hih)]; exact hact
        · simp only [hss1_val, List.getElem_set_ne (Ne.symm hih), hdm1]
          exact slotMatches_of_mem_eq hwf.dataMaxAligned hblen_i hbs1_len (hother_mem1 i hih) hm
    obtain ⟨r', hhold_post⟩ :=
      reasm_hold_unheld_spec mem cfg r1 qrRest idx heldKey hwf1 hhold1_eq (by rw [hcnt1]; exact hidx)
        hnotIn hpw
        (fun ss' hss' => by
          rw [hss1, Result.ok.injEq] at hss'; subst hss'
          rw [hcnt1]
          exact (hturn ss hss).of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' hact => by
            have hget : ss1.val[i]'hl' = (ss.val.set r.holding.val { ss.val[r.holding.val]'hhold_vl with phase := .Free })[i]'(by
                rw [← hss1_val]; exact hl') := by simp only [hss1_val]
            rw [hget] at hact ⊢
            by_cases hih : i = r.holding.val
            · subst hih; rw [List.getElem_set_self] at hact; cases hact
            · rw [List.getElem_set_ne (Ne.symm hih)] at hact ⊢
              exact ⟨hact, rfl, rfl⟩)
        hother1
    have hhold1_run := hhold_post.ok_eq
    have hheldInv' := hhold_post.held_inv
    have hcnt' := hhold_post.count_eq
    have hdm' := hhold_post.data_max_eq
    have hheld_u1 := hhold_post.held_eq
    have hkc' := hhold_post.slot_kept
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
      obtain ⟨_, u, hunit_post⟩ := reasm_unit_spec mem r idx hwf hidx hnf ss bs hss hbs
      obtain ⟨_, u1, hunit_post1⟩ :=
        reasm_unit_spec mem r1 idx hwf1 (by rw [hcnt1]; exact hidx) hnf1 ss1 bs1 hss1 hbs1
      have hulen := hunit_post.val_eq
      have hu1len := hunit_post1.val_eq
      rw [hunit_post.ok_eq, hunit_post1.ok_eq]; congr 1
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
    exact ⟨r',
      { ok_eq := hhold_full
        held_inv := hheldInv'
        count_eq := by rw [hcnt', hcnt1]
        data_max_eq := by rw [hdm', hdm1]
        held_eq := hheld_u1.trans hunit_eq
        slot_kept := fun ss0 ss2 h0 h2 hl1 hl2 => by
          rw [hss, Result.ok.injEq] at h0; subst h0
          have := hkc' ss1 ss2 hss1 h2 hidx_vl1 hl2
          rw [hidx_sl_eq] at this; exact this }⟩
  · have hnotHold : r.holding = r.count := UScalar.eq_of_val_eq (by
      have hge : r.count.val ≤ r.holding.val := by
        have : ¬ (r.holding.val < r.count.val) := hlt; omega
      have hle := hwf.holdingBound; omega)
    exact reasm_hold_unheld_spec mem cfg r qrRest idx heldKey hwf hnotHold hidx hnotIn hpw hturn hother

/-- What `reasm.Reassembly.hold` of active slot `idx` (key `k`) returns under `ReasmInv`: `r'` holding the
slot, with `k`'s entry removed from `qr`, whose held unit is slot `idx`'s unit in `r`. -/
structure HoldEntryPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (k : FictionetSpec.Ip.Host.Key)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.hold mem r idx = ok r'
  held_inv : ReasmHeldInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k))) idx k
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  /-- The held unit of `r'` is slot `idx`'s unit in `r`. -/
  held_eq : reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx

/-- `reasm.Reassembly.hold` directly under `ReasmInv`. -/
theorem reasm_hold_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
        let k := keyOf (ss.val[idx.val]'h).key
        HoldEntryPost mem cfg r qr idx k r' := by
  intro ss hss
  obtain ⟨ss0, bs, hsl0⟩ := hinv.wf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have hswfs := hsl0.slot_wf
  have hheld_iff := hsl0.held_iff
  have huniq := hsl0.keys_distinct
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
  obtain ⟨r', hhold_post⟩ :=
    reasm_hold_other_spec mem cfg r (qr.filter (fun e => decide (e.1 ≠ k))) idx k
      hinv.wf hidx hhold_ne (fun q hm => by rw [List.mem_filter] at hm; simp at hm)
      (pairwise_filter hinv.pairwise k)
      (fun ss1 h1 => (hinv.turnOrder ss1 h1).of_filter _)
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
          obtain ⟨i, hslot⟩ := hqr_act k' q' hmem_qr
          have hicnt := hslot.lt_count
          have hilen := hslot.lt_len
          have hacti := hslot.active
          have hmi := hslot.slot_matches
          have hine : i ≠ idx.val := by intro heq; subst heq; exact hkne hmi.keyEq
          exact OtherSlotFor.slot (i := i)
              { lt_count := hicnt, lt_len := hilen, ne_idx := hine, active := hacti, slot_matches := hmi })
  exact ⟨hidx_vl, r', { hhold_post with }⟩

theorem reasm_held_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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

theorem reasm_held_empty_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.held mem r = ok (Array.to_slice (Std.Array.empty U8)) := by
  unfold reasm.Reassembly.held
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

/-- What `reasm.Reassembly.release` returns: `r'` of the same size, holding no slot, matching `qr`. -/
structure ReleasePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.release mem r = ok r'
  inv : ReasmInv mem cfg r' qr
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  /-- No slot is held. -/
  holding_count : r'.holding = r'.count

/-- `reasm.Reassembly.release` under `ReasmHeldInv`: frees the held slot,
recounts `earliest`, and restores `ReasmInv mem cfg r' qr` with `r'.holding = r'.count`. -/
theorem reasm_release_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    ∃ r', ReleasePost mem cfg r qr r' := by
  obtain ⟨ss, bs, hsl⟩ := hheld.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hheld_iff := hsl.held_iff
  have huniq := hsl.keys_distinct
  obtain ⟨_, _, hact_qr, hqr_act⟩ := hheld.matchSlices ss bs hss hbs
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with holding := r.count }
  have hfree := reasm_free_other_spec mem cfg r0 qr heldAt hheld.wf.laws hheld.wf.dataMaxBound
    hheld.wf.dataMaxAligned (le_refl _) hheld.heldLt (by dsimp only [r0]; have := hheld.heldLt; omega) hheld.pairwise
    (FreeOtherSlices.slices
      { slots_ref := hss,
        memory_ref := hbs,
        count_le := hcnt,
        memory_fit := hblen,
        slot_wf := hswfs,
        held_iff_other := (fun i hi hne => ⟨fun hh => absurd ((hheld_iff i hi).mp hh) (by rw [hheld.holdingEq]; exact hne),
        fun heq => by dsimp only [r0] at hi heq; omega⟩),
        keys_distinct := huniq,
        turns_valid := hsl.turns_valid,
        active_matches := (fun i hi hilen _ hact => hact_qr i hi hilen hact),
        entry_slot := (fun k q hmem => by
        obtain ⟨i, hslot⟩ := hqr_act k q hmem
        have hicnt := hslot.lt_count
        have hilen := hslot.lt_len
        have hact := hslot.active
        have hm := hslot.slot_matches
        have hine : i ≠ heldAt.val := by
          intro heq; subst heq
          have hh : (ss.val[heldAt.val]'hilen).phase = .Held :=
            (hheld_iff heldAt.val hheld.heldLt).mpr (congrArg UScalar.val hheld.holdingEq.symm)
          rw [hh] at hact; cases hact
        exact OtherSlotFor.slot (i := i)
            { lt_count := hicnt, lt_len := hilen, ne_idx := hine, active := hact, slot_matches := hm }),
        turn_order := hheld.turnOrder ss hss })
  obtain ⟨r', hfree_post⟩ := hfree
  refine ⟨r', { ok_eq := ?_, inv := hfree_post.inv, count_eq := hfree_post.count_eq,
                data_max_eq := hfree_post.data_max_eq,
                holding_count := by rw [hfree_post.holding_eq, hfree_post.count_eq] }⟩
  unfold reasm.Reassembly.release
  rw [hheld.holdingEq]
  have hnotge : ¬ (heldAt >= r.count) := by
    show ¬ (heldAt.val ≥ r.count.val)
    have := hheld.heldLt; omega
  simp only [hnotge, ↓reduceIte]
  exact hfree_post.ok_eq

/-- `reasm.Reassembly.release` is a no-op when nothing is held (`r.holding = r.count`). -/
theorem reasm_release_noop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
    Whole.expireReasm4QuoteSilent cfg paths z

/-- The reply an IPv4 reassembly entry `r` expires with: frames `owe`, all satisfying `P`, that carry the
time-exceeded datagram `full` (message `x`) about the offset-zero fragment `z` as `out`: whole, or with its
quote cut (`QuoteCut`). -/
structure V4ExpireReply (cfg : HostConfig) (paths : HostPaths)
    (P : StackBoundary.Frame → Prop) (r : FictionetSpec.Ip.Host.Reassembly) : Type where
  owe : List StackBoundary.Frame
  z : FictionetSpec.Ip.Host.Zero
  full : FictionetSpec.Ip.Ipv4Datagram
  out : FictionetSpec.Ip.Ipv4Datagram
  x : FictionetSpec.Ip.Icmp4Message
  owe_ne : owe ≠ []
  owe_ok : ∀ f ∈ owe, P f
  zero_eq : r.zero = some z
  not_abandoned : r.abandoned = false
  owed_about : ¬ Whole.zeroNoErrorAbout4 z
  cut : out = full ∨
    Whole.QuoteCut (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram full))) z.invoking full out
  carries : Whole.Carries4Reply (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram full))) out owe
  response : FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
    ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
      broadcastTo4 cfg (destination4 z.header)⟩
    .reassemblyTimeout full x

/-- Condition under which an IPv4 reassembly entry can expire in `Whole.Step.expireReasm4`,
either silently (`owe = []`) or emitting frames `owe ≠ []` all satisfying `P`. -/
def V4ExpirableWith (cfg : HostConfig) (paths : HostPaths)
    (P : StackBoundary.Frame → Prop) (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  V4SilentExpire cfg paths r ∨ Nonempty (V4ExpireReply cfg paths P r)

end Engine

end IpLayerReassemble

/-! ### What these calls may do to the reassembly slots -/

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_unit_mut_slots {i : Usize} {unit : Slice U8}
    {back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (ran : reasm.Reassembly.unit_mut mem r i = ok (unit, back)) (new : Slice U8) :
    (back new).slots = r.slots ∧ (back new).count = r.count := by
  have all : ∀ out, reasm.Reassembly.unit_mut mem r i = ok out →
      (out.2 new).slots = r.slots ∧ (out.2 new).count = r.count := by
    unfold reasm.Reassembly.unit_mut
    answer_steps
    exact ⟨rfl, rfl⟩
  exact all _ ran

theorem reasm_release_slots (laws : MemLaws mem) (ran : reasm.Reassembly.release mem r = ok r') :
    SlotsKept mem r.slots r'.slots := by
  unfold reasm.Reassembly.release at ran
  split at ran
  · cases Library.ok_inj ran; exact .refl _
  · exact (reasm_free_slots (r := { r with holding := r.count }) laws ran).1

theorem reasm_hold_slots (laws : MemLaws mem) {i : Usize} {version : reasm.Version}
    (used : SlotOf mem r.slots i.val version) (ran : reasm.Reassembly.hold mem r i = ok r') :
    SlotsKept mem r.slots r'.slots ∧ SlotOf mem r'.slots r'.holding.val version := by
  unfold reasm.Reassembly.hold at ran
  obtain ⟨mid, release, ran⟩ := Library.bind_ok_inv ran
  have first : SlotsKept mem r.slots mid.slots := by
    split at release
    · exact reasm_release_slots laws release
    · cases Library.ok_inj release; exact .refl _
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨slots, -, holding⟩ := reasm_recount_slots ran
  rw [slots, holding]
  obtain ⟨read, set⟩ := slot_written laws taken index
  obtain ⟨was, wasRead, same, _⟩ := first i.val _ read
  obtain ⟨live, liveRead, liveUsed, known⟩ := used
  cases wasRead.unique liveRead
  refine ⟨fun j slot get => ?_, _, (set _).here, by simp, by rw [← known, ← same.key]⟩
  by_cases ne : i.val = j
  · subst ne
    cases (set _).here.unique get
    exact ⟨_, wasRead, ⟨same.key, same.first, same.timeout, same.deadline⟩, fun _ => liveUsed⟩
  · exact first j slot (((set _).other j slot ne).mp get)

end IpLayerMoves
