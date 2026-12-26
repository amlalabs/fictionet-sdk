import IpLayer.Lemmas.Reassemble.FreePost
import IpLayer.Lemmas.Reassemble.FreeSlices
import IpLayer.Lemmas.Reassemble.ReasmOpenWf
import IpLayer.Inv.Reasm.Builders

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_free_wf_exc_spec`, `reasm_free_wf_spec`, `reasm_free_other_exc_spec`, `reasm_free_other_spec`, `reasm_free_spec`, `reasm_abandon_wf_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-! ### `free` -/

/-- What `free` does to the octets of slot `idx` (read as `sl`): its program (clearing the block marks when
the slot reached any data) leaves the memory `mem'`, read as `bs'` of the same length, with the slot's marks
zero and every other slot's octets unchanged. -/
private structure FreeCleared (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (sl : reasm.Slot) (bs : Slice U8)
    (mem' : Re) (bs' : Slice U8) : Prop where
  ok_eq : (if sl.reach > 0#usize then do
      let i ← reasm.Reassembly.base mem r idx
      let i1 ← i + reasm.HEAD
      let blocks ← i1 + r.data_max
      let i2 ← core.num.Usize.div_ceil sl.reach 8#usize
      let «end» ← blocks + i2
      let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
      let (s3, index_mut_back) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
          { start := blocks, «end» }
      let s4 ← core.slice.Slice.fill core.clone.CloneU8 s3 0#u8
      ok (as_mut_back (index_mut_back s4))
    else ok r.memory) = ok mem'
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref mem' = ok bs'
  len_eq : bs'.length = bs.length
  marks_clear : ∀ b < r.data_max.val / 8, bs'.val[slotBlocksOff r.data_max.val idx.val + b]? = some 0#u8
  other_same : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?
  before_marks : ∀ p < slotBlocksOff r.data_max.val idx.val, bs'.val[p]? = bs.val[p]?

/-- Structural specification of `reasm.Reassembly.free`. Allows `r.holding ≠ idx`
(including when `release` has already reset `holding := count` on a `Held` slot). -/
theorem reasm_free_wf_exc_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss) :
    ∃ r', FreeWfPost mem r idx r' := by
  obtain ⟨ss, bs, hfs⟩ := FreeSlicesExc.of hslices
  have hss := hfs.slots_ref
  have hbs := hfs.memory_ref
  have hcnt := hfs.count_le
  have hblen := hfs.memory_fit
  have hswfs := hfs.slot_wf
  have hheld := hfs.held_iff_other
  have huniq := hfs.keys_distinct
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  have hsl_wf : SlotWfNT r.data_max.val bs idx.val sl := by rw [hslv]; exact (hswfs idx.val hidx).1
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat
    rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  have hmem_step : ∃ (mem' : Re) (bs' : Slice U8), FreeCleared mem r idx sl bs mem' bs' := by
    by_cases hrpos : sl.reach > 0#usize
    · have hreach_le : sl.reach.val ≤ r.data_max.val := hsl_wf.reachBound
      have hceil_r_le : ceilDiv8 sl.reach.val ≤ r.data_max.val / 8 := by unfold ceilDiv8; omega
      obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hdm (by unfold slotBase at hmul_eq; omega)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
      obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i1 r.data_max (by rw [hi1v, hbiv, head_val]; omega)
      obtain ⟨i2, hi2, hi2v⟩ := ceilDiv8_spec sl.reach
      obtain ⟨en, hen, henv⟩ := usize_add_ok blocks i2 (by rw [hblocksv, hi1v, hbiv, head_val, hi2v]; omega)
      obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hlaws.2 r.memory bs hbs
      obtain ⟨s3, idxBack, hrange_post⟩ := slice_range_index_mut_ok bs blocks en
        (by rw [henv]; omega)
        (by rw [henv, hblocksv, hi1v, hbiv, head_val, hi2v]; omega)
      have hidxm := hrange_post.ok_eq
      have hs3l := hrange_post.len_eq
      have hidxBack := hrange_post.back_eq
      obtain ⟨s4, hfill, hs4l, hs4v⟩ := slice_fill_u8_ok s3 0#u8
      let bs' := idxBack s4
      have hbs'_eq : bs' = bs.setSlice! blocks.val s4.val := hidxBack s4
      have hbs'_len : bs'.length = bs.length := by
        simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
      have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
        hrefB bs' hbs'_len
      have hblocksv' : blocks.val = slotBlocksOff r.data_max.val idx.val := by
        unfold slotBlocksOff; rw [hblocksv, hi1v, hbiv, head_val]
      have hs4_vlen : s4.val.length = ceilDiv8 sl.reach.val := by
        show s4.length = ceilDiv8 sl.reach.val
        rw [hs4l, hs3l, henv, hi2v]; omega
      refine ⟨backB bs', bs',
        { ok_eq := ?_, memory_ref := hbs'_ref, len_eq := hbs'_len, marks_clear := ?_, other_same := ?_,
          before_marks := ?_ }⟩
      · simp only [hrpos, ↓reduceIte, hbi, hi1, hblocks, hi2, hen, hmutB, bind_ok]
        show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs
          { start := blocks, «end» := en }) _) = _
        rw [hidxm, bind_ok]
        show (Std.bind (core.slice.Slice.fill core.clone.CloneU8 s3 0#u8) _) = _
        rw [hfill, bind_ok]
      · intro b hb
        rw [hbs'_eq, Slice.setSlice!_val]
        by_cases hblt : b < ceilDiv8 sl.reach.val
        · have hmid : blocks.val ≤ slotBlocksOff r.data_max.val idx.val + b ∧
              slotBlocksOff r.data_max.val idx.val + b - blocks.val < s4.val.length ∧
              slotBlocksOff r.data_max.val idx.val + b < bs.val.length := by
            simp only [Slice.length] at hsb_bound
            rw [hblocksv', hs4_vlen]; unfold slotBlocksOff; omega
          rw [List.setSlice!_getElem?_middle bs.val s4.val blocks.val _ hmid, hs4v,
              List.getElem?_replicate]
          have : slotBlocksOff r.data_max.val idx.val + b - blocks.val < s3.length := by
            rw [hs3l, henv, hi2v, hblocksv']; omega
          simp only [this, ↓reduceIte]
        · rw [List.setSlice!_getElem?_suffix bs.val s4.val blocks.val _ (by rw [hblocksv', hs4_vlen]; omega)]
          by_cases hfr : sl.phase = .Free
          · exact hsl_wf.freeClean hfr b hb
          · exact hsl_wf.tailClean hfr b (by omega) hb
      · intro j hjne p hp1 hp2
        rw [hbs'_eq]
        exact setSlice_preserves_other_slot hjne
          (by rw [hblocksv']; unfold slotBlocksOff; omega)
          (by rw [hblocksv', hs4_vlen]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega)
          p hp1 hp2
      · intro p before
        rw [hbs'_eq, Slice.setSlice!_val]
        exact List.setSlice!_getElem?_prefix bs.val s4.val blocks.val p (by rw [hblocksv']; exact before)
    · have hr0 : sl.reach.val = 0 := by scalar_tac
      have hceil0 : ceilDiv8 sl.reach.val = 0 := by rw [hr0]; rfl
      refine ⟨r.memory, bs,
        { ok_eq := (by simp only [hrpos, ↓reduceIte]), memory_ref := hbs, len_eq := rfl, marks_clear := ?_,
          other_same := (fun _ _ _ _ _ => rfl), before_marks := fun _ _ => rfl }⟩
      intro b hb
      by_cases hfr : sl.phase = .Free
      · exact hsl_wf.freeClean hfr b hb
      · exact hsl_wf.tailClean hfr b (by rw [hceil0]; exact Nat.zero_le _) hb
  obtain ⟨mem', bs', hclr⟩ := hmem_step
  have hmem_ok := hclr.ok_eq
  have hbs'_ref := hclr.memory_ref
  have hbs'_len := hclr.len_eq
  have hclean_idx := hclr.marks_clear
  have hother_mem := hclr.other_same
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hlaws.1 r.slots ss hss
  obtain ⟨sl2, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hsl2v := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let freeSl : reasm.Slot := { sl2 with phase := .Free }
  let ss' := ss.set idx freeSl
  have hss'_val : ss'.val = ss.val.set idx.val freeSl := Slice.set_val_eq ss idx freeSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let rMid : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with memory := mem', slots := backS ss' }
  obtain ⟨e, hrec, hev⟩ := reasm_recount_spec mem rMid ss' hss'_ref (by rw [hss'_len]; exact hcnt)
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { rMid with earliest := e }
  have hfree_ok : reasm.Reassembly.free mem r idx = ok r' := by
    unfold reasm.Reassembly.free
    simp only [hss, hsl, bind_ok]
    rw [hmem_ok, bind_ok, hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show reasm.Reassembly.recount mem { r with memory := mem', slots := backS (idxBackS { sl2 with phase := .Free }) } = _
    rw [hidxBackS]
    exact hrec
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hlaws
        dataMaxBound := hdm
        dataMaxAligned := halign
        holdingBound := hhold_bound
        memSlices := ⟨ss', bs',
          { slots_ref := hss'_ref,
            memory_ref := hbs'_ref,
            count_le := by rw [hss'_len]; exact hcnt,
            memory_fit := by rw [hbs'_len]; exact hblen,
            slot_wf := ?_,
            held_iff := ?_,
            keys_distinct := ?_,
            turns_valid := ?_ }⟩ }
    · intro i hi
      dsimp only [r', rMid] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val freeSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas : SlotWfNT r.data_max.val bs idx.val sl2 := by rw [hsl2v, ← hslv]; exact hsl_wf
        refine ⟨hwas.frame [.free, .slot .phase, .blocks] (by reasm_same) ?_, fun hne => absurd rfl hne⟩
        reasm_rest
        case blocks01 => exact fun b hb => Or.inl (hclean_idx b hb)
        case freeClean => exact fun _ b hb => hclean_idx b hb
        case headBound => exact fun hne => absurd rfl hne
        case zeroBound => exact fun hne => absurd rfl hne
        case tailClean => exact fun hne => absurd rfl hne
        case keyCanon => exact fun hne => absurd rfl hne
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact slotWf_of_mem_eq halign (hother_mem i heq) ((hswfs i hi).toWf heq)
    · intro i hi
      dsimp only [r', rMid] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val freeSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨(fun h => nomatch h), fun h => absurd h.symm hhold_ne⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hheld i hi heq
    · intro i j hi hj hne hacti hactj
      dsimp only [r', rMid] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val freeSl)[k]'(by rw [← hss'_val]; exact hk) := by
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
    · exact hfs.turns_valid.of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' => by
        rw [show ss'.val[i]'hl' = (ss.val.set idx.val freeSl)[i]'(by rw [← hss'_val]; exact hl') by
          simp only [hss'_val]]
        by_cases heq : i = idx.val
        · subst heq; rw [List.getElem_set_self]; exact congrArg reasm.Slot.turn hsl2v
        · rw [List.getElem_set_ne (Ne.symm heq)]
  refine ⟨r', { ok_eq := hfree_ok, wf := hwf', count_eq := rfl, data_max_eq := rfl, holding_eq := rfl,
                slices_after := ?_,
                before_marks := fun _ _ old new => by
                  cases Library.ok_inj (hbs.symm.trans old); cases Library.ok_inj (hbs'_ref.symm.trans new)
                  exact hclr.before_marks }⟩
  intro ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
  rw [hss, Result.ok.injEq] at h1; subst h1
  rw [hbs, Result.ok.injEq] at hb1; subst hb1
  rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
  rw [hbs'_ref, Result.ok.injEq] at hb1'; subst hb1'
  refine ⟨hev, hss'_len, hbs'_len, ?_, hother_mem⟩
  intro h; rw [hss'_val]; simp only [freeSl, hsl2v]

theorem reasm_free_wf_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss) :
    ∃ r', FreeWfPost mem r idx r' := by
  obtain ⟨ss, bs, hfs⟩ := FreeSlices.of hslices
  exact reasm_free_wf_exc_spec mem r idx hlaws hdm halign hhold_bound hidx hhold_ne
    (FreeSlicesExc.slices
      { slots_ref := hfs.slots_ref, memory_ref := hfs.memory_ref, count_le := hfs.count_le,
        memory_fit := hfs.memory_fit, slot_wf := fun i hi => (hfs.slot_wf i hi).toExc idx.val,
        held_iff_other := hfs.held_iff_other, keys_distinct := hfs.keys_distinct,
        turns_valid := hfs.turns_valid })

/-- Freeing slot `idx ≠ r.holding` when every active slot `i ≠ idx`
already matches `qrRest` (e.g., right after `unit_mut` in `v4::reassembled`/`v6::reassembled`,
or inside `release`). -/
theorem reasm_free_other_exc_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) ∧
        TurnsOrdered r.count.val ss qrRest) :
    ∃ r', FreeOtherPost mem cfg r qrRest idx r' := by
  obtain ⟨ss, bs, hfs⟩ := FreeOtherSlicesExc.of hslices
  have hss := hfs.slots_ref
  have hbs := hfs.memory_ref
  have hcnt := hfs.count_le
  have hblen := hfs.memory_fit
  have hact_qr := hfs.active_matches
  have hqr_act := hfs.entry_slot
  have hwf_slices := FreeSlicesExc.slices
    { slots_ref := hss, memory_ref := hbs, count_le := hcnt, memory_fit := hblen,
      slot_wf := hfs.slot_wf, held_iff_other := hfs.held_iff_other, keys_distinct := hfs.keys_distinct,
      turns_valid := hfs.turns_valid }
  obtain ⟨r', hfree_post⟩ :=
    reasm_free_wf_exc_spec mem r idx hlaws hdm halign hhold_bound hidx hhold_ne hwf_slices
  have hfree := hfree_post.ok_eq
  have hwf' := hfree_post.wf
  have hcnt' := hfree_post.count_eq
  have hdm' := hfree_post.data_max_eq
  have hhold' := hfree_post.holding_eq
  have hrel := hfree_post.slices_after
  obtain ⟨ss', bs', hsl'⟩ := hwf'.memSlices
  have hss' := hsl'.slots_ref
  have hbs' := hsl'.memory_ref
  obtain ⟨hearl', hss'_len, hbs'_len, hss'_set, hother_mem⟩ := hrel ss bs ss' bs' hss hbs hss' hbs'
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hss'_val := hss'_set hidx_vl
  refine ⟨r', { ok_eq := hfree, inv := ?_, count_eq := hcnt', data_max_eq := hdm', holding_eq := hhold' }⟩
  refine
    { wf := hwf'
      pairwise := hpw
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_
      turnOrder := fun ss1 hss1 => by
        rw [hss', Result.ok.injEq] at hss1; subst hss1
        rw [hcnt']
        exact hfs.turn_order.of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' hact => by
          have hget : ss'.val[i]'hl' = (ss.val.set idx.val { ss.val[idx.val]'hidx_vl with phase := .Free })[i]'(by
              rw [← hss'_val]; exact hl') := by simp only [hss'_val]
          rw [hget] at hact ⊢
          by_cases heq : i = idx.val
          · subst heq; rw [List.getElem_set_self] at hact; cases hact
          · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
            exact ⟨hact, rfl, rfl⟩ }
  rw [hss', Result.ok.injEq] at hss1; subst hss1
  rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
  refine ⟨hearl', ?_, ?_⟩
  · intro i hi hilen hact
    have hget : ss'.val[i]'hilen = (ss.val.set idx.val { ss.val[idx.val]'hidx_vl with phase := .Free })[i]'(by
        rw [← hss'_val]; exact hilen) := by simp only [hss'_val]
    rw [hget] at hact ⊢
    by_cases heq : i = idx.val
    · subst heq; rw [List.getElem_set_self] at hact; cases hact
    · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
      have hi0 : i < r.count.val := by rw [← hcnt']; exact hi
      have hilen0 : i < ss.val.length := by simp only [Slice.length] at hss'_len; omega
      obtain ⟨q, hmem, hm⟩ := hact_qr i hi0 hilen0 heq hact
      have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
        simp only [Slice.length] at hblen
        exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen
      refine ⟨q, hmem, ?_⟩
      rw [hdm']
      exact slotMatches_of_mem_eq halign hblen_i hbs'_len (hother_mem i heq) hm
  · intro k q hmem
    obtain ⟨i, hslot⟩ := other_slot_for (hqr_act k q hmem)
    have hicnt := hslot.lt_count
    have hilen0 := hslot.lt_len
    have hine := hslot.ne_idx
    have hact := hslot.active
    have hm := hslot.slot_matches
    have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
    have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
      simp only [Slice.length] at hblen
      exact Nat.le_trans (Nat.mul_le_mul_right _ hicnt) hblen
    refine ⟨i,
        { lt_count := (by rw [hcnt']; exact hicnt), lt_len := hilen', active := ?_, slot_matches := ?_ }⟩
    · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
    · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']
      exact slotMatches_of_mem_eq halign hblen_i hbs'_len (hother_mem i hine) hm

theorem reasm_free_other_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        TurnsValid r.count.val ss ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q) ∧
        TurnsOrdered r.count.val ss qrRest) :
    ∃ r', FreeOtherPost mem cfg r qrRest idx r' := by
  obtain ⟨ss, bs, hfs⟩ := FreeOtherSlices.of hslices
  exact reasm_free_other_exc_spec mem cfg r qrRest idx hlaws hdm halign hhold_bound hidx hhold_ne hpw
    (FreeOtherSlicesExc.slices
      { slots_ref := hfs.slots_ref, memory_ref := hfs.memory_ref, count_le := hfs.count_le,
        memory_fit := hfs.memory_fit, slot_wf := fun i hi => (hfs.slot_wf i hi).toExc idx.val,
        held_iff_other := hfs.held_iff_other, keys_distinct := hfs.keys_distinct,
        turns_valid := hfs.turns_valid, active_matches := hfs.active_matches,
        entry_slot := hfs.entry_slot, turn_order := hfs.turn_order })

/-- `reasm.Reassembly.free` under `ReasmInv`: frees slot `idx ≠ r.holding`, removing its key
from `qr` (if active) or leaving `qr` unchanged (if already `Free`). -/
theorem reasm_free_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hhold_ne : r.holding.val ≠ idx.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
        let sl := ss.val[idx.val]'h
        let qr' := if sl.phase.isActive then qr.filter (fun e => decide (e.1 ≠ keyOf sl.key)) else qr
        FreeOtherPost mem cfg r qr' idx r' := by
  intro ss hss
  obtain ⟨ss0, bs, hsl0⟩ := hinv.wf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  have hheld := hsl0.held_iff
  have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let sl := ss.val[idx.val]'hidx_vl
  let qr' := if sl.phase.isActive then qr.filter (fun e => decide (e.1 ≠ keyOf sl.key)) else qr
  have hpw' : qr'.Pairwise (fun a b => a.1 ≠ b.1) := by
    dsimp only [qr']; split_ifs
    · exact pairwise_filter hinv.pairwise _
    · exact hinv.pairwise
  have hfree := reasm_free_other_spec mem cfg r qr' idx hinv.wf.laws hinv.wf.dataMaxBound
    hinv.wf.dataMaxAligned hinv.wf.holdingBound hidx hhold_ne hpw'
    (FreeOtherSlices.slices
      { slots_ref := hss,
        memory_ref := hbs,
        count_le := hcnt,
        memory_fit := hblen,
        slot_wf := hswfs,
        held_iff_other := (fun i hi _ => hheld i hi),
        keys_distinct := huniq,
        turns_valid := hsl0.turns_valid,
        active_matches := (fun i hi hilen hne hact => by
        obtain ⟨q, hmem, hm⟩ := hact_qr i hi hilen hact
        refine ⟨q, ?_, hm⟩
        dsimp only [qr']
        split_ifs with hsl_act
        · rw [List.mem_filter]
          refine ⟨hmem, decide_eq_true ?_⟩
          intro hkeq
          have hcanon_sl : KeyCanonical sl.key := (hswfs idx.val hidx).keyCanon (by
            intro hf; rw [hf] at hsl_act; cases hsl_act)
          exact huniq i idx.val hi hidx hne hact hsl_act (keyOf_inj hm.keyCanon hcanon_sl hkeq)
        · exact hmem),
        entry_slot := (fun k q hmem => by
        dsimp only [qr'] at hmem
        split_ifs at hmem with hsl_act
        · rw [List.mem_filter] at hmem
          obtain ⟨hmem_qr, hkne⟩ := hmem
          simp only [decide_eq_true_eq] at hkne
          obtain ⟨i, hslot⟩ := hqr_act k q hmem_qr
          have hicnt := hslot.lt_count
          have hilen := hslot.lt_len
          have hact := hslot.active
          have hm := hslot.slot_matches
          have hine : i ≠ idx.val := by
            intro heq; subst heq
            exact hkne hm.keyEq
          exact OtherSlotFor.slot (i := i)
              { lt_count := hicnt, lt_len := hilen, ne_idx := hine, active := hact, slot_matches := hm }
        · obtain ⟨i, hslot⟩ := hqr_act k q hmem
          have hicnt := hslot.lt_count
          have hilen := hslot.lt_len
          have hact := hslot.active
          have hm := hslot.slot_matches
          have hine : i ≠ idx.val := by
            intro heq; subst heq
            exact hsl_act hact
          exact OtherSlotFor.slot (i := i)
              { lt_count := hicnt, lt_len := hilen, ne_idx := hine, active := hact, slot_matches := hm }),
        turn_order := by
          dsimp only [qr']
          split_ifs
          · exact (hinv.turnOrder ss hss).of_filter _
          · exact hinv.turnOrder ss hss })
  obtain ⟨r', hfree_post⟩ := hfree
  exact ⟨hidx_vl, r', hfree_post⟩

/-! ### `abandon` -/

theorem reasm_abandon_wf_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r', AbandonPost mem r idx r' := by
  obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hheld := hsl.held_iff
  have huniq := hsl.keys_distinct
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  have hidx_act : (ss.val[idx.val]'hidx_vl).phase.isActive = true := hact ss hss hidx_vl
  have hidx_ne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by
    intro hf; rw [hf] at hidx_act; cases hidx_act
  have hidx_ne_held : (ss.val[idx.val]'hidx_vl).phase ≠ .Held := by
    intro hh; rw [hh] at hidx_act; cases hidx_act
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let abSl : reasm.Slot := { sl with phase := .Abandoned }
  let ss' := ss.set idx abSl
  have hss'_val : ss'.val = ss.val.set idx.val abSl := Slice.set_val_eq ss idx abSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with slots := backS ss' }
  have hab_ok : reasm.Reassembly.abandon mem r idx = ok r' := by
    unfold reasm.Reassembly.abandon
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show ok { r with slots := backS (idxBackS { sl with phase := .Abandoned }) } = ok r'
    rw [hidxBackS]
  have hwf' : ReasmWf mem r' := by
    refine hwf.with_slots hsl ss' ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct ?turnsValid
    case turnsValid =>
      exact hsl.turns_valid.of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' => by
        rw [show ss'.val[i]'hl' = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hl') by
          simp only [hss'_val]]
        by_cases heq : i = idx.val
        · subst heq; rw [List.getElem_set_self]; exact congrArg reasm.Slot.turn hslv
        · rw [List.getElem_set_ne (Ne.symm heq)]
    case slotsRef => exact hss'_ref
    case countLe => rw [hss'_len]; exact hcnt
    case slotWf =>
      intro i hi hil'
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hfree : abSl.phase = .Free ↔ (ss.val[idx.val]'hidx_vl).phase = .Free :=
          ⟨(fun h => nomatch h), fun h => absurd h hidx_ne_free⟩
        exact (hswfs idx.val hidx).frame [.slot .phase] (by reasm_same [hslv, hfree]) (by reasm_rest)
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hswfs i hi
    case heldIff =>
      intro i hi hil'
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨(fun h => nomatch h), fun h => absurd ((hheld idx.val hidx).mpr h) hidx_ne_held⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hheld i hi
    case keysDistinct =>
      intro i j hi hj hili hilj hne hacti hactj
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val abSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx
        have hjne : j ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at ⊢
        rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne hidx_act hactj
      · by_cases hjidx : j = idx.val
        · subst hjidx
          rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_self] at ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti hidx_act
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  refine ⟨r', { ok_eq := hab_ok, wf := hwf', count_eq := rfl, data_max_eq := rfl, holding_eq := rfl,
                earliest_eq := rfl, memory_eq := rfl, slots_after := ?_ }⟩
  intro ss1 ss1' h1 h1'
  rw [hss, Result.ok.injEq] at h1; subst h1
  rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
  refine ⟨hss'_len, fun h => ?_⟩
  rw [hss'_val]; simp only [abSl, hslv]

/-- What `reasm.Reassembly.abandon` of active slot `idx` (key `k`, entry `q`) returns under `ReasmInv`:
`r'` matching `qr` with `k`'s entry marked abandoned. -/
structure AbandonEntryPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (k : FictionetSpec.Ip.Host.Key) (q : FictionetSpec.Ip.Host.Reassembly)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  entry_mem : (k, q) ∈ qr
  ok_eq : reasm.Reassembly.abandon mem r idx = ok r'
  inv : ReasmInv mem cfg r' (qr.map fun e => if e.1 = k then (k, { q with abandoned := true }) else e)
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max

/-- `reasm.Reassembly.abandon` under `ReasmInv`: marks active slot `idx` as
`Abandoned` and updates its `qr` entry to `{ q with abandoned := true }`. -/
theorem reasm_abandon_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly)
        (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
        let k := keyOf (ss.val[idx.val]'h).key
        AbandonEntryPost mem cfg r qr idx k q r' := by
  intro ss hss
  obtain ⟨ss0, bs, hsl0⟩ := hinv.wf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hidx_act : (ss.val[idx.val]'hidx_vl).phase.isActive = true := hact ss hss hidx_vl
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  obtain ⟨q, hmem_q, hm_q⟩ := hact_qr idx.val hidx hidx_vl hidx_act
  obtain ⟨r', habandon_post⟩ :=
    reasm_abandon_wf_spec mem r idx hinv.wf hidx hact
  have hab := habandon_post.ok_eq
  have hwf' := habandon_post.wf
  have hcnt' := habandon_post.count_eq
  have hdm' := habandon_post.data_max_eq
  have hearl' := habandon_post.earliest_eq
  have hmem' := habandon_post.memory_eq
  have hss_rel := habandon_post.slots_after
  obtain ⟨ss', bs', hsl'⟩ := hwf'.memSlices
  have hss' := hsl'.slots_ref
  have hbs' := hsl'.memory_ref
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨hss'_len, hss'_set⟩ := hss_rel ss ss' hss hss'
  have hss'_val := hss'_set hidx_vl
  let k := keyOf (ss.val[idx.val]'hidx_vl).key
  let abSl : reasm.Slot := { ss.val[idx.val]'hidx_vl with phase := .Abandoned }
  let qr' := qr.map fun e => if e.1 = k then (k, { q with abandoned := true }) else e
  have hearl_eq' : r'.earliest.val = minWake (ss'.val.take r'.count.val) := by
    rw [hearl', hcnt', hearl, hss'_val, list_take_set]
    have hlt_take : idx.val < (ss.val.take r.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt; omega
    have hsame : slotWakeOpt abSl = slotWakeOpt ((ss.val.take r.count.val)[idx.val]'hlt_take) := by
      rw [List.getElem_take]
      unfold slotWakeOpt
      dsimp only [abSl]
      rw [hidx_act]; rfl
    symm
    exact minWake_set_same_wake _ idx.val abSl hlt_take hsame
  have hab_match : SlotMatches cfg r.data_max.val bs idx.val abSl k { q with abandoned := true } :=
    hm_q.frame [.slot .phase, .entry .abandoned] (by reasm_same) (by
      reasm_rest
      case phaseMatch => exact Or.inr ⟨rfl, rfl⟩
      case lastWitness => exact fun h => by cases h
      case gathering => exact fun h => by cases h)
  have hpw' : qr'.Pairwise (fun a b => a.1 ≠ b.1) := by
    refine List.pairwise_map.mpr (hinv.pairwise.imp fun {a b} hne => ?_)
    split_ifs <;> simp_all
  refine ⟨hidx_vl, q, r',
    { entry_mem := hmem_q, ok_eq := hab, inv := ?_, count_eq := hcnt', data_max_eq := hdm' }⟩
  refine hinv.frame [.part .slots, .table]
    (by reasm_same [hcnt', hdm', hearl', hmem', habandon_post.holding_eq]) ?_
  reasm_rest
  case wf => exact hwf'
  case pairwise => exact hpw'
  case matchSlices =>
    intro ss1 bs1 hss1 hbs1
    rw [hss', Result.ok.injEq] at hss1; subst hss1
    rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨hearl_eq', ?_, ?_⟩
    · intro i hi hilen hacti
      have hget : ss'.val[i]'hilen = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hilen) := by
        generalize hL : ss'.val = L at hilen hss'_val ⊢; subst hss'_val; rfl
      rw [hget] at hacti ⊢
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        refine ⟨{ q with abandoned := true }, List.mem_map.mpr ⟨(k, q), hmem_q, by simp⟩, ?_⟩
        rw [hdm']; exact hab_match
      · rw [List.getElem_set_ne (Ne.symm heq)] at hacti ⊢
        have hi0 : i < r.count.val := by rw [← hcnt']; exact hi
        have hilen0 : i < ss.val.length := by show i < ss.length; have : i < ss'.length := hilen; omega
        obtain ⟨qi, hmemi, hmi⟩ := hact_qr i hi0 hilen0 hacti
        have hkne : keyOf (ss.val[i]'hilen0).key ≠ k := by
          intro hkeq
          exact huniq i idx.val hi0 hidx heq hacti hidx_act (keyOf_inj hmi.keyCanon hm_q.keyCanon hkeq)
        refine ⟨qi, List.mem_map.mpr ⟨(keyOf (ss.val[i]'hilen0).key, qi), hmemi, by simp [hkne]⟩, ?_⟩
        rw [hdm']; exact hmi
    · intro k' q' hmem'
      obtain ⟨⟨k0, q0⟩, hmem_qr, hmap⟩ := List.mem_map.mp hmem'
      by_cases hkeq : k0 = k
      · subst hkeq
        simp only [↓reduceIte, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        have hilen' : idx.val < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
        refine ⟨idx.val,
            { lt_count := (by rw [hcnt']; exact hidx), lt_len := hilen', active := ?_, slot_matches := ?_ }⟩
        · simp only [hss'_val, List.getElem_set_self]; rfl
        · simp only [hss'_val, List.getElem_set_self, hdm']; exact hab_match
      · simp only [hkeq, ↓reduceIte, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        obtain ⟨i, hslot⟩ := hqr_act k0 q0 hmem_qr
        have hicnt := hslot.lt_count
        have hilen0 := hslot.lt_len
        have hacti := hslot.active
        have hmi := hslot.slot_matches
        have hine : i ≠ idx.val := by
          intro heq; subst heq; exact hkeq hmi.keyEq
        have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
        refine ⟨i,
            { lt_count := (by rw [hcnt']; exact hicnt), lt_len := hilen', active := ?_, slot_matches := ?_ }⟩
        · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hacti
        · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']; exact hmi
  case turnOrder =>
    intro ss1 hss1
    rw [hss', Result.ok.injEq] at hss1; subst hss1
    rw [hcnt']
    exact ((hinv.turnOrder ss hss).of_map_same_key k { q with abandoned := true }).of_same
      (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' hacti => by
        have hget : ss'.val[i]'hl' = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hl') := by
          simp only [hss'_val]
        rw [hget] at hacti ⊢
        by_cases heq : i = idx.val
        · subst heq; rw [List.getElem_set_self]; exact ⟨hidx_act, rfl, rfl⟩
        · rw [List.getElem_set_ne (Ne.symm heq)] at hacti ⊢; exact ⟨hacti, rfl, rfl⟩

/-! ### `ends` -/

theorem reasm_ends_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx endPos : Usize) (more : Bool)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hend : endPos.val ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6), EndsPost mem r idx endPos more okFlag r' := by
  obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hheld := hsl.held_iff
  have huniq := hsl.keys_distinct
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  have hph_g : (ss.val[idx.val]'hidx_vl).phase = .Gathering := hgath ss hss hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hph_g]; intro h; cases h
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  have hum := usize_max_ge
  have hend_ne_unk : endPos ≠ reasm.UNKNOWN := by
    intro h
    have : endPos.val = Usize.max := by rw [h, unknown_val]
    have := hwf.dataMaxBound
    omega
  have hsame_set : (ss.set idx sl).val = ss.val := by
    rw [Slice.set_val_eq, hslv, List.set_getElem_self]
  have hsame_len : (ss.set idx sl).length = ss.length := by
    simp only [Slice.length, hsame_set]
  have hsame_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS (ss.set idx sl)) =
      ok (ss.set idx sl) := hrefS _ hsame_len
  have hwf_same : ReasmWf mem { r with slots := backS (ss.set idx sl) } := by
    refine hwf.with_slots hsl (ss.set idx sl) ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct ?turnsValid
    case slotsRef => exact hsame_ref
    case countLe => rw [hsame_len]; exact hcnt
    case slotWf => intro i hi _; simp only [hsame_set]; exact hswfs i hi
    case heldIff => intro i hi _; simp only [hsame_set]; exact hheld i hi
    case keysDistinct =>
      intro i j hi hj _ _ hne; simp only [hsame_set]; exact huniq i j hi hj hne
    case turnsValid =>
      exact hsl.turns_valid.of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' => by
        simp only [hsame_set]
  cases more with
  | true =>
    let flg : Bool := (sl.total = reasm.UNKNOWN) || (endPos <= sl.total)
    let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with slots := backS (ss.set idx sl) }
    refine ⟨flg, r', { ok_eq := ?_, wf := hwf_same, count_eq := rfl, data_max_eq := rfl,
                       holding_eq := rfl, earliest_eq := rfl, memory_eq := rfl, slots_after := ?_ }⟩
    · unfold reasm.Reassembly.ends
      rw [hmutS, bind_ok]
      show (Std.bind (Slice.index_mut_usize ss idx) _) = _
      rw [hidxMutS, bind_ok]
      show ok (flg, { r with slots := backS (idxBackS sl) }) = ok (flg, r')
      rw [hidxBackS]
    · intro ss1 ss1' h1 h1'
      rw [hss, Result.ok.injEq] at h1; subst h1
      rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
      refine ⟨hsame_len, fun h => ⟨fun _ => ⟨?_, hsame_set⟩, fun hf => nomatch hf⟩⟩
      simp only [flg, Bool.or_eq_true, decide_eq_true_eq, hslv]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (by scalar_tac)
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (by scalar_tac)
  | false =>
    by_cases hbad1 : ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true
    · let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with slots := backS (ss.set idx sl) }
      refine ⟨false, r', { ok_eq := ?_, wf := hwf_same, count_eq := rfl, data_max_eq := rfl,
                           holding_eq := rfl, earliest_eq := rfl, memory_eq := rfl, slots_after := ?_ }⟩
      · unfold reasm.Reassembly.ends
        rw [hmutS, bind_ok]
        show (Std.bind (Slice.index_mut_usize ss idx) _) = _
        rw [hidxMutS, bind_ok]
        show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
          ok (false, { r with slots := backS (idxBackS sl) }) else _) = ok (false, r')
        simp only [hbad1, ↓reduceIte, hidxBackS, r']
      · intro ss1 ss1' h1 h1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
        obtain ⟨hne1, hne2⟩ := Bool.and_eq_true _ _ |>.mp hbad1
        have h1' : sl.total ≠ reasm.UNKNOWN := bne_iff_ne.mp hne1
        have h2' : sl.total ≠ endPos := bne_iff_ne.mp hne2
        refine ⟨hsame_len, fun h => ⟨(fun ht => nomatch ht), fun _ => ⟨?_, fun _ => hsame_set, fun ht => nomatch ht⟩⟩⟩
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hor; rw [← hslv] at hor
        rcases hor with h1 | h2
        · exact absurd h1 h1'
        · exact absurd h2 h2'
    · have hbad1_f : ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = false :=
        Bool.eq_false_iff.mpr hbad1
      have htot_ok : sl.total = reasm.UNKNOWN ∨ sl.total = endPos := by
        by_cases hu : sl.total = reasm.UNKNOWN
        · exact Or.inl hu
        · right
          by_contra hne
          apply hbad1
          rw [Bool.and_eq_true]
          exact ⟨bne_iff_ne.mpr hu, bne_iff_ne.mpr hne⟩
      by_cases hbad2 : sl.reach > endPos
      · have hgt : endPos.val < sl.reach.val := by scalar_tac
        let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with slots := backS (ss.set idx sl) }
        refine ⟨false, r', { ok_eq := ?_, wf := hwf_same, count_eq := rfl, data_max_eq := rfl,
                             holding_eq := rfl, earliest_eq := rfl, memory_eq := rfl, slots_after := ?_ }⟩
        · unfold reasm.Reassembly.ends
          rw [hmutS, bind_ok]
          show (Std.bind (Slice.index_mut_usize ss idx) _) = _
          rw [hidxMutS, bind_ok]
          show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
            ok (false, { r with slots := backS (idxBackS sl) })
            else if sl.reach > endPos then ok (false, { r with slots := backS (idxBackS sl) })
            else _) = ok (false, r')
          simp only [hbad1_f, Bool.false_eq_true, ↓reduceIte, hbad2, hidxBackS, r']
        · intro ss1 ss1' h1 h1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
          refine ⟨hsame_len, fun h => ⟨(fun ht => nomatch ht), fun _ => ⟨?_, fun _ => hsame_set, fun ht => nomatch ht⟩⟩⟩
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ hle; rw [← hslv] at hle; omega
      · have hreach_le : sl.reach.val ≤ endPos.val := by scalar_tac
        let newSl : reasm.Slot := { sl with total := endPos }
        let ss' := ss.set idx newSl
        have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
        have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
        have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
          hrefS ss' hss'_len
        let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r with slots := backS ss' }
        have hwf' : ReasmWf mem r' := by
          refine hwf.with_slots hsl ss' ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct ?turnsValid
          case turnsValid =>
            exact hsl.turns_valid.of_same (by simp only [Slice.length] at hcnt; omega) fun i hi hl hl' => by
              rw [show ss'.val[i]'hl' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hl') by
                simp only [hss'_val]]
              by_cases heq : i = idx.val
              · subst heq; rw [List.getElem_set_self]; exact congrArg reasm.Slot.turn hslv
              · rw [List.getElem_set_ne (Ne.symm heq)]
          case slotsRef => exact hss'_ref
          case countLe => rw [hss'_len]; exact hcnt
          case slotWf =>
            intro i hi hil'
            rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
              simp only [hss'_val]]
            by_cases heq : i = idx.val
            · subst heq
              rw [List.getElem_set_self]
              refine (hswfs idx.val hidx).frame [.slot .total] (by reasm_same [hslv]) ?_
              reasm_rest
              case totalBound => exact fun _ => Or.inr ⟨hreach_le, hend⟩
            · rw [List.getElem_set_ne (Ne.symm heq)]
              exact hswfs i hi
          case heldIff =>
            intro i hi hil'
            rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
              simp only [hss'_val]]
            by_cases heq : i = idx.val
            · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
          case keysDistinct =>
            intro i j hi hj hili hilj hne hacti hactj
            have hget : ∀ k (hk : k < ss'.val.length),
                ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
              intro k hk; simp only [hss'_val]
            rw [hget i hili] at hacti ⊢
            rw [hget j hilj] at hactj ⊢
            by_cases hiidx : i = idx.val
            · subst hiidx
              have hjne : j ≠ idx.val := Ne.symm hne
              rw [List.getElem_set_self] at hacti ⊢
              rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
              show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne (by rw [← hslv]; exact hacti) hactj
            · by_cases hjidx : j = idx.val
              · subst hjidx
                rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
                rw [List.getElem_set_self] at hactj ⊢
                show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti (by rw [← hslv]; exact hactj)
              · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
                rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
                exact huniq i j hi hj hne hacti hactj
        refine ⟨true, r', { ok_eq := ?_, wf := hwf', count_eq := rfl, data_max_eq := rfl,
                            holding_eq := rfl, earliest_eq := rfl, memory_eq := rfl, slots_after := ?_ }⟩
        · unfold reasm.Reassembly.ends
          rw [hmutS, bind_ok]
          show (Std.bind (Slice.index_mut_usize ss idx) _) = _
          rw [hidxMutS, bind_ok]
          show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
            ok (false, { r with slots := backS (idxBackS sl) })
            else if sl.reach > endPos then ok (false, { r with slots := backS (idxBackS sl) })
            else ok (true, { r with slots := backS (idxBackS { sl with total := endPos }) })) = ok (true, r')
          simp only [hbad1_f, Bool.false_eq_true, ↓reduceIte, hbad2, hidxBackS, ss', r', newSl]
        · intro ss1 ss1' h1 h1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
          refine ⟨hss'_len, fun h => ⟨(fun ht => nomatch ht), fun _ => ⟨?_, (fun hf => nomatch hf), fun _ => ?_⟩⟩⟩
          · simp only [true_iff, ← hslv]; exact ⟨htot_ok, hreach_le⟩
          · exact ⟨by rw [hss'_val]; simp only [newSl, hslv], hend_ne_unk⟩

end Engine

end IpLayerReassemble
