import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_ends_bad_spec`, `mark_ecn_bit_iff`, `reasm_mark_ecn_spec`, `place_write_step`, `place_empty_step`, `slotTotalOk_reach`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- What `reasm.Reassembly.ends` returns when it refuses the end: `r'` keeps every field of `r`, and its
slots read as the same list. -/
structure EndsBadPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (idx endPos : Usize) (more : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  ok_eq : reasm.Reassembly.ends mem r idx endPos more = ok (false, r')
  wf : ReasmWfExc mem r' idx.val
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  memory_eq : r'.memory = r.memory
  slots_same : ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' → ss'.val = ss.val

/-- `ends` refuses an end below the slot's known end whatever `more` says, and changes nothing. This holds
in the state between `place` and `ends` (`ReasmWfExc`), where the slot's `reach` already lies past its `total`. -/
theorem reasm_ends_bad_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (idx endPos : Usize) (more : Bool)
    (hwf : ReasmWfExc mem r idx.val) (hidx : idx.val < r.count.val)
    (hbad : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).total ≠ reasm.UNKNOWN ∧ (ss.val[idx.val]'h).total.val < endPos.val) :
    ∃ r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb, EndsBadPost mem r idx endPos more r' := by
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
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  obtain ⟨hne_unk, hlt⟩ := hbad ss hss hidx_vl
  rw [← hslv] at hne_unk hlt
  have hsame_set : (ss.set idx sl).val = ss.val := by
    rw [Slice.set_val_eq, hslv, List.set_getElem_self]
  have hsame_len : (ss.set idx sl).length = ss.length := by
    simp only [Slice.length, hsame_set]
  have hsame_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS (ss.set idx sl)) =
      ok (ss.set idx sl) := hrefS _ hsame_len
  have hwf_same : ReasmWfExc mem { r with slots := backS (ss.set idx sl) } idx.val := by
    refine
      { hwf with
        memSlices := ⟨ss.set idx sl, bs,
          { slots_ref := hsame_ref,
            memory_ref := hbs,
            count_le := by rw [hsame_len]; exact hcnt,
            memory_fit := hblen,
            slot_wf := ?_,
            held_iff := ?_,
            keys_distinct := ?_ }⟩ }
    · intro i hi; simp only [hsame_set]; exact hswfs i hi
    · intro i hi; simp only [hsame_set]; exact hheld i hi
    · intro i j hi hj hne; simp only [hsame_set]; exact huniq i j hi hj hne
  have hne_end : sl.total ≠ endPos := fun he => by rw [he] at hlt; exact Nat.lt_irrefl _ hlt
  refine ⟨{ r with slots := backS (ss.set idx sl) },
    { ok_eq := ?_, wf := hwf_same, count_eq := rfl, data_max_eq := rfl, holding_eq := rfl,
      earliest_eq := rfl, memory_eq := rfl, slots_same := ?_ }⟩
  · unfold reasm.Reassembly.ends
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    cases more with
    | true =>
      have hnle : ¬ (endPos ≤ sl.total) := by intro h; scalar_tac
      show ok (decide (sl.total = reasm.UNKNOWN) || decide (endPos ≤ sl.total),
        { r with slots := backS (idxBackS sl) }) = _
      simp only [hne_unk, hnle, decide_false, Bool.or_self, hidxBackS]
    | false =>
      have hbad1 : ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne_unk, bne_iff_ne.mpr hne_end⟩
      show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
        ok (false, { r with slots := backS (idxBackS sl) }) else _) = _
      simp only [hbad1, ↓reduceIte, hidxBackS]
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
    exact hsame_set

/-! ### `mark_ecn` -/

theorem mark_ecn_bit_iff (n : Nat) :
    (n &&& 9) ≠ 9 ↔ ¬ (n.testBit 0 = true ∧ n.testBit 3 = true) := by
  constructor
  · intro hne ⟨h0, h3⟩
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    match k with
    | 0 => simp [h0]
    | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
    | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
    | 3 => simp [h3]
    | k + 4 =>
      have h9 : (9 : Nat).testBit (k + 4) = false :=
        Nat.testBit_lt_two_pow (by
          have hpow : 16 ≤ 2 ^ (k + 4) :=
            Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
          omega)
      simp [h9]
  · intro hnot heq
    apply hnot
    have h0 : (n &&& 9).testBit 0 = (9 : Nat).testBit 0 := congrArg (fun x => x.testBit 0) heq
    have h3 : (n &&& 9).testBit 3 = (9 : Nat).testBit 3 := congrArg (fun x => x.testBit 3) heq
    rw [Nat.testBit_and, show (9 : Nat).testBit 0 = true by decide, Bool.and_true] at h0
    rw [Nat.testBit_and, show (9 : Nat).testBit 3 = true by decide, Bool.and_true] at h3
    exact ⟨h0, h3⟩

/-- What `reasm.Reassembly.mark_ecn` returns: `r'` keeps every field of `r` but the slots, where slot `idx`
gains the ECN bit of `code`; `okFlag` says whether its ECN bits still avoid mixing Not-ECT with CE. -/
structure MarkEcnPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize) (code : U8)
    (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  ok_eq : reasm.Reassembly.mark_ecn mem r idx code = ok (okFlag, r')
  wf : ReasmWf mem r'
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  memory_eq : r'.memory = r.memory
  slots_after : ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
      ss'.length = ss.length ∧
      ∀ (h : idx.val < ss.val.length),
        ∃ ecn' : U8,
          ecn'.val = (ss.val[idx.val]'h).ecn.val ||| 2 ^ (code.val % 4) ∧
          ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with ecn := ecn' } ∧
          (okFlag = true ↔ (ecn'.val &&& 9) ≠ 9)

theorem reasm_mark_ecn_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize) (code : U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∃ (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb), MarkEcnPost mem r idx code okFlag r' := by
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
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let i : U8 := code &&& 3#u8
  have hiv : i.val = code.val % 4 := by
    simp only [i, UScalar.val_and]
    have : (3#u8).val = 2 ^ 2 - 1 := by scalar_tac
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hilt : i.val < 8 := by rw [hiv]; omega
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (U8.ShiftLeft_spec 1#u8 i hilt)
  have hi1_eq : i1.val = 2 ^ (code.val % 4) := by
    have hpow : (1#u8).val <<< i.val = 2 ^ (code.val % 4) := by
      rw [hiv, show (1#u8).val = 1 by scalar_tac, Nat.shiftLeft_eq, Nat.one_mul]
    have hlt256 : 2 ^ (code.val % 4) < U8.size := by
      have hm : code.val % 4 < 4 := Nat.mod_lt _ (by decide)
      have hle : 2 ^ (code.val % 4) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsz : U8.size = 256 := by simp [U8.size, U8.numBits]
      omega
    rw [hi1v, hpow, Nat.mod_eq_of_lt hlt256]
  let i2 : U8 := sl.ecn ||| i1
  have hi2v : i2.val = sl.ecn.val ||| 2 ^ (code.val % 4) := by
    simp only [i2, UScalar.val_or, hi1_eq]
  let i3 : U8 := i2 &&& 9#u8
  have hi3v : i3.val = i2.val &&& 9 := by
    simp only [i3, UScalar.val_and, show (9#u8).val = 9 by scalar_tac]
  let newSl : reasm.Slot := { sl with ecn := i2 }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb := { r with slots := backS ss' }
  have hwf' : ReasmWf mem r' := by
    refine
      { hwf with
        memSlices := ⟨ss', bs,
          { slots_ref := hss'_ref,
            memory_ref := hbs,
            count_le := by rw [hss'_len]; exact hcnt,
            memory_fit := hblen,
            slot_wf := ?_,
            held_iff := ?_,
            keys_distinct := ?_ }⟩ }
    · intro j hj
      dsimp only [r'] at hj
      have hjl' : j < ss'.val.length := by show j < ss'.length; omega
      rw [show ss'.val[j]'hjl' = (ss.val.set idx.val newSl)[j]'(by rw [← hss'_val]; exact hjl') by
        simp only [hss'_val]]
      by_cases heq : j = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := hwas.blocks01
            freeClean := fun hf => hwas.freeClean (by show (ss.val[idx.val]'(by show idx.val < ss.length; omega)).phase = .Free; rw [← hslv]; exact hf)
            reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
            headBound := fun hne => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound (by rw [← hslv]; exact hne)
            zeroBound := fun hne => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound (by rw [← hslv]; exact hne)
            totalBound := fun hne => by
              show sl.total = reasm.UNKNOWN ∨ sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ r.data_max.val
              rw [hslv]; exact hwas.totalBound (by rw [← hslv]; exact hne)
            tailClean := fun hne => by show ∀ b, ceilDiv8 sl.reach.val ≤ b → _; rw [hslv]; exact hwas.tailClean (by rw [← hslv]; exact hne)
            keyCanon := fun hne => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon (by rw [← hslv]; exact hne) }
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hswfs j hj
    · intro j hj
      dsimp only [r'] at hj
      have hjl' : j < ss'.val.length := by show j < ss'.length; omega
      rw [show ss'.val[j]'hjl' = (ss.val.set idx.val newSl)[j]'(by rw [← hss'_val]; exact hjl') by
        simp only [hss'_val]]
      by_cases heq : j = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld j hj
    · intro j1 j2 hj1 hj2 hne hact1 hact2
      dsimp only [r'] at hj1 hj2
      have hjl1 : j1 < ss'.val.length := by show j1 < ss'.length; omega
      have hjl2 : j2 < ss'.val.length := by show j2 < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget j1 hjl1] at hact1 ⊢
      rw [hget j2 hjl2] at hact2 ⊢
      by_cases h1 : j1 = idx.val
      · subst h1
        have h2ne : j2 ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at hact1 ⊢
        rw [List.getElem_set_ne (Ne.symm h2ne)] at hact2 ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j2 hidx hj2 hne (by rw [← hslv]; exact hact1) hact2
      · by_cases h2 : j2 = idx.val
        · subst h2
          rw [List.getElem_set_ne (Ne.symm h1)] at hact1 ⊢
          rw [List.getElem_set_self] at hact2 ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq j1 idx.val hj1 hidx hne hact1 (by rw [← hslv]; exact hact2)
        · rw [List.getElem_set_ne (Ne.symm h1)] at hact1 ⊢
          rw [List.getElem_set_ne (Ne.symm h2)] at hact2 ⊢
          exact huniq j1 j2 hj1 hj2 hne hact1 hact2
  refine ⟨i3 != 9#u8, r',
    { ok_eq := ?_, wf := hwf', count_eq := rfl, data_max_eq := rfl, holding_eq := rfl,
      earliest_eq := rfl, memory_eq := rfl, slots_after := ?_ }⟩
  · unfold reasm.Reassembly.mark_ecn
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show (Std.bind (lift (code &&& 3#u8)) _) = _
    simp only [lift, bind_ok, i, hi1, i2, i3, hidxBackS, ss', r', newSl]
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
    refine ⟨hss'_len, fun h => ⟨i2, by rw [hi2v, hslv], by rw [hss'_val]; simp only [newSl, hslv], ?_⟩⟩
    rw [bne_iff_ne]
    constructor
    · intro hne heqv
      exact hne (UScalar.eq_of_val_eq (by rw [hi3v, heqv]; scalar_tac))
    · intro hne heq
      exact hne (by rw [← hi3v, heq]; scalar_tac)

/-! ### `place` -/

/-- What the write branch of `place` leaves: the fragment's bytes and blocks written into slot `idx`,
its `reach` raised, and every other byte as it was. -/
structure PlaceWritePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (idx start en blocks first last : Usize) (data : Slice U8)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ss' : Slice reasm.Slot) (bs' : Slice U8) : Prop where
  ok_eq :
    (do
      let i5 ← reasm.Reassembly.base mem r idx
      let i6 ← i5 + reasm.HEAD
      let data_at ← i6 + start
      let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
      let i7 := Slice.len data
      let i8 ← data_at + i7
      let (s3, index_mut_back) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
          { start := data_at, «end» := i8 }
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data
      let s5 := index_mut_back s4
      let t := as_mut_back s5
      let (s6, as_mut_back1) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut t
      let i3 ← blocks + first
      let i4 ← blocks + last
      let (s7, index_mut_back1) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s6
          { start := i3, «end» := i4 }
      let s8 ← core.slice.Slice.fill core.clone.CloneU8 s7 1#u8
      let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
      let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
      if en > slot.reach then
        ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 { slot with reach := en }) })
      else
        ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 slot) })) = ok (reasm.Placed.In, r')
  wf : ReasmWfExc mem r' idx.val
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss'
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs'
  slots_len : ss'.length = ss.length
  memory_len : bs'.length = bs.length
  /-- Slot `idx` is the old one with its `reach` raised to the fragment's end. -/
  slot_reach : ∀ (h : idx.val < ss.val.length),
      let sl := ss.val[idx.val]'h
      let newReach : Usize := if en > sl.reach then en else sl.reach
      newReach.val = max sl.reach.val (start.val + data.length) ∧
      ss'.val = ss.val.set idx.val { sl with reach := newReach }
  /-- The slot's header area is untouched. -/
  head_same : ∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
      bs'.val[p]? = bs.val[p]?
  /-- The data area holds the fragment's bytes over its range and the old bytes elsewhere. -/
  data_written : ∀ pos < r.data_max.val,
      bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
        if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
        else bs.val[slotBase r.data_max.val idx.val + 128 + pos]?
  /-- The fragment's blocks are marked; the others are as they were. -/
  blocks_written : ∀ b < r.data_max.val / 8,
      bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
        if first.val ≤ b ∧ b < last.val then some 1#u8
        else bs.val[slotBlocksOff r.data_max.val idx.val + b]?
  /-- Every other slot's bytes are untouched. -/
  others_same : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?

theorem place_write_step
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (idx start en blocks first last : Usize) (data : Slice U8)
    (hwf : ReasmWf mem r)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hidx : idx.val < r.count.val)
    (hph_g : ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    (hend_val : en.val = start.val + data.length)
    (hdata_pos : 0 < data.length)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hblocksv : blocks.val = slotBlocksOff r.data_max.val idx.val)
    (hfirstv : first.val = start.val / 8)
    (hlastv : last.val = ceilDiv8 (start.val + data.length)) :
    ∃ r' ss' bs', PlaceWritePost mem r ss bs idx start en blocks first last data r' ss' bs' := by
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
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  have hfl_le : first.val ≤ last.val ∧ last.val ≤ r.data_max.val / 8 := by
    rw [hfirstv, hlastv]; unfold ceilDiv8; omega
  obtain ⟨i5, hi5, hi5v⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨i6, hi6, hi6v⟩ := usize_add_ok i5 reasm.HEAD (by rw [hi5v, head_val]; omega)
  obtain ⟨data_at, hda, hdav⟩ := usize_add_ok i6 start (by rw [hi6v, hi5v, head_val]; omega)
  obtain ⟨backB1, hmutB1, hrefB1⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨i8, hi8, hi8v⟩ := usize_add_ok data_at (Slice.len data)
    (by rw [hdav, hi6v, hi5v, head_val]; show _ + data.length ≤ _; omega)
  obtain ⟨s3, idxBack1, hrange_post⟩ := slice_range_index_mut_ok bs data_at i8
    (by rw [hi8v]; omega) (by rw [hi8v, hdav, hi6v, hi5v, head_val]; show _ + data.length ≤ _; omega)
  have hidx1 := hrange_post.ok_eq
  have hs3l := hrange_post.len_eq
  have hidxBack1 := hrange_post.back_eq
  have hcopy_len : s3.length = data.length := by
    rw [hs3l, hi8v]; show data_at.val + data.length - data_at.val = data.length; omega
  have hcopy := slice_copy_u8_ok s3 data hcopy_len
  let bs1 := idxBack1 data
  have hbs1_eq : bs1 = bs.setSlice! data_at.val data.val := hidxBack1 data
  have hbs1_len : bs1.length = bs.length := by
    simp only [Slice.length, hbs1_eq, Slice.setSlice!_val, List.length_setSlice!]
  have hbs1_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB1 bs1) = ok bs1 :=
    hrefB1 bs1 hbs1_len
  obtain ⟨backB2, hmutB2, hrefB2⟩ := sliceLawful_as_mut hwf.laws.2 (backB1 bs1) bs1 hbs1_ref
  obtain ⟨bStart, hbStart, hbStartv⟩ := usize_add_ok blocks first
    (by rw [hblocksv]; unfold slotBlocksOff; omega)
  obtain ⟨bEnd, hbEnd, hbEndv⟩ := usize_add_ok blocks last
    (by rw [hblocksv]; unfold slotBlocksOff; omega)
  obtain ⟨s7, idxBack2, hrange_post⟩ := slice_range_index_mut_ok bs1 bStart bEnd
    (by rw [hbStartv, hbEndv]; omega)
    (by rw [hbs1_len, hbEndv, hblocksv]; unfold slotBlocksOff; omega)
  have hidx2 := hrange_post.ok_eq
  have hs7l := hrange_post.len_eq
  have hidxBack2 := hrange_post.back_eq
  obtain ⟨s8, hfill, hs8l, hs8v⟩ := slice_fill_u8_ok s7 1#u8
  let bs' := idxBack2 s8
  have hbs'_eq : bs' = bs1.setSlice! bStart.val s8.val := hidxBack2 s8
  have hbs'_len : bs'.length = bs.length := by
    simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
    exact hbs1_len
  have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB2 bs') = ok bs' :=
    hrefB2 bs' (by rw [hbs'_len, hbs1_len])
  have hs8_vlen : s8.val.length = last.val - first.val := by
    show s8.length = last.val - first.val
    rw [hs8l, hs7l, hbEndv, hbStartv]; omega
  have hda_eq : data_at.val = slotBase r.data_max.val idx.val + 128 + start.val := by
    rw [hdav, hi6v, hi5v, head_val]
  have hbs_hdr : ∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
      bs'.val[p]? = bs.val[p]? := by
    intro p hp1 hp2
    rw [hbs'_eq, Slice.setSlice!_val, List.setSlice!_getElem?_prefix _ _ _ _ (by
        rw [hbStartv, hblocksv]; unfold slotBlocksOff; omega),
      hbs1_eq, Slice.setSlice!_val, List.setSlice!_getElem?_prefix _ _ _ _ (by rw [hda_eq]; omega)]
  have hbs_data : ∀ pos < r.data_max.val,
      bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
        if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
        else bs.val[slotBase r.data_max.val idx.val + 128 + pos]? := by
    intro pos hpos
    rw [hbs'_eq, Slice.setSlice!_val, List.setSlice!_getElem?_prefix _ _ _ _ (by
        rw [hbStartv, hblocksv]; unfold slotBlocksOff; omega),
      hbs1_eq, Slice.setSlice!_val]
    by_cases hin : start.val ≤ pos ∧ pos < start.val + data.length
    · rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
      have hmid : data_at.val ≤ slotBase r.data_max.val idx.val + 128 + pos ∧
          slotBase r.data_max.val idx.val + 128 + pos - data_at.val < data.val.length ∧
          slotBase r.data_max.val idx.val + 128 + pos < bs.val.length := by
        show data_at.val ≤ _ ∧ _ < data.length ∧ _ < bs.length
        rw [hda_eq]; omega
      rw [List.setSlice!_getElem?_middle bs.val data.val data_at.val _ hmid]
      congr 1; rw [hda_eq]; omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hin)]
      apply List.setSlice!_getElem?_same
      show _ < data_at.val ∨ data_at.val + data.length ≤ _
      rw [hda_eq]; omega
  have hbs_blk : ∀ b < r.data_max.val / 8,
      bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
        if first.val ≤ b ∧ b < last.val then some 1#u8
        else bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
    intro b hb
    rw [hbs'_eq, Slice.setSlice!_val]
    by_cases hin : first.val ≤ b ∧ b < last.val
    · rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
      have hmid : bStart.val ≤ slotBlocksOff r.data_max.val idx.val + b ∧
          slotBlocksOff r.data_max.val idx.val + b - bStart.val < s8.val.length ∧
          slotBlocksOff r.data_max.val idx.val + b < bs1.val.length := by
        show bStart.val ≤ _ ∧ _ < s8.val.length ∧ _ < bs1.length
        rw [hbStartv, hblocksv, hs8_vlen, hbs1_len]; unfold slotBlocksOff; omega
      rw [List.setSlice!_getElem?_middle bs1.val s8.val bStart.val _ hmid, hs8v,
          List.getElem?_replicate]
      have : slotBlocksOff r.data_max.val idx.val + b - bStart.val < s7.length := by
        rw [hs7l, hbEndv, hbStartv, hblocksv]; omega
      rw [ite_eq_left_iff.mpr (fun h => absurd this h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hin)]
      rw [List.setSlice!_getElem?_same bs1.val s8.val bStart.val _ (by
          rw [hbStartv, hblocksv, hs8_vlen]; omega),
        hbs1_eq, Slice.setSlice!_val,
        List.setSlice!_getElem?_suffix bs.val data.val data_at.val _ (by
          show data_at.val + data.length ≤ _; rw [hda_eq]; unfold slotBlocksOff; omega)]
  have hbs_other : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]? := by
    intro j hjne p hp1 hp2
    rw [hbs'_eq, setSlice_preserves_other_slot hjne
        (by rw [hbStartv, hblocksv]; unfold slotBlocksOff; omega)
        (by rw [hbStartv, hblocksv, hs8_vlen]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2,
      hbs1_eq, setSlice_preserves_other_slot hjne
        (by rw [hda_eq]; omega)
        (by show data_at.val + data.length ≤ slotBase r.data_max.val (idx.val + 1); rw [hda_eq]; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2]
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let newReach : Usize := if en > sl.reach then en else sl.reach
  have hnr_val : newReach.val = max sl.reach.val (start.val + data.length) := by
    dsimp only [newReach]
    split_ifs with hgt
    · have : sl.reach.val < en.val := hgt
      rw [hend_val] at this ⊢; omega
    · have : en.val ≤ sl.reach.val := Nat.le_of_not_lt hgt
      rw [hend_val] at this; omega
  let newSl : reasm.Slot := { sl with reach := newReach }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  have hph_sl : sl.phase = .Gathering := by rw [hslv]; exact hph_g hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hph_g hidx_vl]; intro h; cases h
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb :=
    { r with memory := backB2 bs', slots := backS ss' }
  have hdo_eq : (do
      let i5 ← reasm.Reassembly.base mem r idx
      let i6 ← i5 + reasm.HEAD
      let data_at ← i6 + start
      let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
      let i7 := Slice.len data
      let i8 ← data_at + i7
      let (s3, index_mut_back) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
          { start := data_at, «end» := i8 }
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data
      let s5 := index_mut_back s4
      let t := as_mut_back s5
      let (s6, as_mut_back1) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut t
      let i3 ← blocks + first
      let i4 ← blocks + last
      let (s7, index_mut_back1) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s6
          { start := i3, «end» := i4 }
      let s8 ← core.slice.Slice.fill core.clone.CloneU8 s7 1#u8
      let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
      let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
      if en > slot.reach then
        ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 { slot with reach := en }) })
      else
        ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 slot) })) = ok (reasm.Placed.In, r') := by
    rw [hi5, bind_ok, hi6, bind_ok, hda, bind_ok, hmutB1, bind_ok]
    show (Std.bind (data_at + Slice.len data) _) = _
    rw [hi8, bind_ok]
    show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs { start := data_at, «end» := i8 }) _) = _
    rw [hidx1, bind_ok]
    show (Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data) _) = _
    rw [hcopy, bind_ok]
    show (Std.bind (mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut (backB1 bs1)) _) = _
    rw [hmutB2, bind_ok]
    show (Std.bind (blocks + first) _) = _
    rw [hbStart, bind_ok, hbEnd, bind_ok]
    show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs1 { start := bStart, «end» := bEnd }) _) = _
    rw [hidx2, bind_ok]
    show (Std.bind (core.slice.Slice.fill core.clone.CloneU8 s7 1#u8) _) = _
    rw [hfill, bind_ok, hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show (if en > sl.reach then
      ok (reasm.Placed.In, { r with memory := backB2 (idxBack2 s8), slots := backS (idxBackS { sl with reach := en }) })
    else
      ok (reasm.Placed.In, { r with memory := backB2 (idxBack2 s8), slots := backS (idxBackS sl) })) = ok (reasm.Placed.In, r')
    rw [hidxBackS]
    dsimp only [bs', ss', r', newSl, newReach]
    split_ifs <;> rfl
  have hwf' : ReasmWfExc mem r' idx.val := by
    refine
      { hwf with
        memSlices := ⟨ss', bs',
          { slots_ref := hss'_ref,
            memory_ref := hbs'_ref,
            count_le := by rw [hss'_len]; exact hcnt,
            memory_fit := by rw [hbs'_len]; exact hblen,
            slot_wf := ?_,
            held_iff := ?_,
            keys_distinct := ?_ }⟩ }
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        refine ⟨
          { blocks01 := fun b hb => by
              rw [hbs_blk b hb]
              split_ifs
              · exact Or.inr rfl
              · exact hwas.blocks01 b hb
            freeClean := fun hf => by change sl.phase = .Free at hf; rw [hph_sl] at hf; cases hf
            reachBound := by
              show newReach.val ≤ r.data_max.val
              have := hwas.reachBound
              rw [hnr_val, hslv]; omega
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hne_free
            zeroBound := fun _ => by
              show sl.zero.val ≤ newReach.val
              have := hwas.zeroBound hne_free
              rw [hnr_val, hslv]; omega
            tailClean := fun _ b hge hb => by
              dsimp only [newSl] at hge
              rw [hbs_blk b hb]
              have hnot_in : ¬ (first.val ≤ b ∧ b < last.val) := by
                rw [hlastv]; intro ⟨_, hlt⟩
                have hle_nr : start.val + data.length ≤ newReach.val := by
                  rw [hnr_val]; exact Nat.le_max_right _ _
                have : ceilDiv8 (start.val + data.length) ≤ ceilDiv8 newReach.val := by
                  unfold ceilDiv8; omega
                omega
              simp only [hnot_in, ↓reduceIte]
              have hge_old : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ b := by
                have hle_nr : (ss.val[idx.val]'hidx_vl).reach.val ≤ newReach.val := by
                  rw [hnr_val, hslv]; exact Nat.le_max_left _ _
                have : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ ceilDiv8 newReach.val := by
                  unfold ceilDiv8; omega
                omega
              exact hwas.tailClean hne_free b hge_old hb
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hne_free },
          fun h => absurd rfl h⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact (slotWf_of_mem_eq halign (hbs_other i heq) (hswfs i hi)).toExc _
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
    · intro i j hi hj hne hacti hactj
      dsimp only [r'] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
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
  exact ⟨r', ss', bs',
    { ok_eq := hdo_eq
      wf := hwf'
      count_eq := rfl
      data_max_eq := rfl
      holding_eq := rfl
      earliest_eq := rfl
      slots_ref := hss'_ref
      memory_ref := hbs'_ref
      slots_len := hss'_len
      memory_len := hbs'_len
      slot_reach := fun h =>
        ⟨by rw [← hslv]; exact hnr_val, by rw [hss'_val]; simp only [newSl, newReach, hslv]⟩
      head_same := hbs_hdr
      data_written := hbs_data
      blocks_written := hbs_blk
      others_same := hbs_other }⟩

/-- What `place` of an empty fragment leaves: the octets as they were and slot `idx`'s `reach` raised to
the fragment's start. -/
structure PlaceEmptyPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (ss : Slice reasm.Slot) (idx start : Usize)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ss' : Slice reasm.Slot) : Prop where
  ok_eq :
    (do
      let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
      let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
      if start > slot.reach then
        ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 { slot with reach := start }) })
      else
        ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 slot) })) =
      ok (reasm.Placed.In, r')
  wf : ReasmWfExc mem r' idx.val
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  memory_eq : r'.memory = r.memory
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss'
  slots_len : ss'.length = ss.length
  /-- Slot `idx` is the old one with its `reach` raised to the fragment's start. -/
  slot_reach : ∀ (h : idx.val < ss.val.length),
      let sl := ss.val[idx.val]'h
      ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
        ss'.val = ss.val.set idx.val { sl with reach := newReach }

/-- `place` of an empty fragment (`end = start`): the octets and blocks stay as they were, the
slot's `reach` rises to the fragment's end. -/
theorem place_empty_step
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (ss : Slice reasm.Slot) (idx start : Usize) (data : Slice U8)
    (hwf : ReasmWf mem r)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hidx : idx.val < r.count.val)
    (hph_g : ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    (hdata0 : data.length = 0)
    (hfit : start.val + data.length ≤ r.data_max.val) :
    ∃ r' ss', PlaceEmptyPost mem r ss idx start r' ss' := by
  obtain ⟨ss0, bs0, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  have hheld := hsl0.held_iff
  have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let newReach : Usize := if start > sl.reach then start else sl.reach
  have hnr_val : newReach.val = max sl.reach.val start.val := by
    dsimp only [newReach]
    split_ifs with hgt
    · have : sl.reach.val < start.val := by scalar_tac
      omega
    · have : start.val ≤ sl.reach.val := by scalar_tac
      omega
  let newSl : reasm.Slot := { sl with reach := newReach }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  have hph_sl : sl.phase = .Gathering := by rw [hslv]; exact hph_g hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hph_g hidx_vl]; intro h; cases h
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb := { r with slots := backS ss' }
  have hdo_eq : (do
      let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
      let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
      if start > slot.reach then
        ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 { slot with reach := start }) })
      else
        ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 slot) })) =
      ok (reasm.Placed.In, r') := by
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show (if start > sl.reach then
      ok (reasm.Placed.In, { r with slots := backS (idxBackS { sl with reach := start }) })
    else
      ok (reasm.Placed.In, { r with slots := backS (idxBackS sl) })) = ok (reasm.Placed.In, r')
    rw [hidxBackS]
    dsimp only [ss', r', newSl, newReach]
    split_ifs <;> rfl
  have hwf' : ReasmWfExc mem r' idx.val := by
    refine
      { hwf with
        memSlices := ⟨ss', bs0,
          { slots_ref := hss'_ref,
            memory_ref := hbs0,
            count_le := by rw [hss'_len]; exact hcnt,
            memory_fit := hblen,
            slot_wf := ?_,
            held_iff := ?_,
            keys_distinct := ?_ }⟩ }
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        refine ⟨
          { blocks01 := hwas.blocks01
            freeClean := fun hf => by change sl.phase = .Free at hf; rw [hph_sl] at hf; cases hf
            reachBound := by
              show newReach.val ≤ r.data_max.val
              have := hwas.reachBound
              rw [hnr_val, hslv]; omega
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hne_free
            zeroBound := fun _ => by
              show sl.zero.val ≤ newReach.val
              have := hwas.zeroBound hne_free
              rw [hnr_val, hslv]; omega
            tailClean := fun _ b hge hb => by
              have hge_old : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ b := by
                have hle_nr : (ss.val[idx.val]'hidx_vl).reach.val ≤ newReach.val := by
                  rw [hnr_val, hslv]; exact Nat.le_max_left _ _
                have : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ ceilDiv8 newReach.val := by
                  unfold ceilDiv8; omega
                exact Nat.le_trans this hge
              exact hwas.tailClean hne_free b hge_old hb
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hne_free },
          fun h => absurd rfl h⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact (hswfs i hi).toExc _
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
    · intro i j hi hj hne hacti hactj
      dsimp only [r'] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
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
  exact ⟨r', ss',
    { ok_eq := hdo_eq
      wf := hwf'
      count_eq := rfl
      data_max_eq := rfl
      holding_eq := rfl
      earliest_eq := rfl
      memory_eq := rfl
      slots_ref := hss'_ref
      slots_len := hss'_len
      slot_reach := fun h =>
        ⟨newReach, by rw [← hslv]; exact hnr_val, by rw [hss'_val]; simp only [newSl, newReach, hslv]⟩ }⟩

theorem slotTotalOk_reach {dm : Nat} {sl : reasm.Slot} {nr : Usize} {e : Nat}
    (hok : SlotTotalOk dm sl) (hnr : nr.val = max sl.reach.val e)
    (hfit : sl.total = reasm.UNKNOWN ∨ e ≤ sl.total.val) :
    SlotTotalOk dm { sl with reach := nr } := by
  intro hne
  rcases hok hne with hu | ⟨_, htle⟩
  · exact Or.inl hu
  · rcases hfit with hu | hend
    · exact Or.inl hu
    · exact Or.inr ⟨by show nr.val ≤ sl.total.val; rw [hnr]; omega, htle⟩

end Engine

end IpLayerReassemble
