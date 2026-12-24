import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Inv.Reasm.Builders
import IpLayer.Lemmas.Arrive.SlotsMove

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_place_exc_spec`, `reasm_place_spec`, `place_overlap_rfc`, `place_no_overlap_rfc`, `reasm_keep_headers_spec`, `reasm_complete_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- What `reasm.Reassembly.place` returns before `ends`: `r'` well-formed except for slot `idx`'s end, of
the same size, holding, and `earliest` as `r`. -/
structure PlaceExcPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start : Usize) (data : Slice U8) (overlaps : reasm.Overlaps)
    (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.place mem r idx start data overlaps = ok (placed, r')
  wf : ReasmWfExc mem r' idx.val
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  /-- An empty fragment only raises the slot's `reach` to its start. -/
  on_empty : data.length = 0 → placed = .In ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          let sl := ss.val[idx.val]'h
          ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
            ss'.val = ss.val.set idx.val { sl with reach := newReach }
  /-- A fragment with data is refused on an overlap the slot does not allow, and otherwise written. -/
  on_data : 0 < data.length →
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        (placed = .Overlap ↔
          overlaps = .Refused ∧
          ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
            bs.val[slotBlocksOff r.data_max.val idx.val + b]? = some 1#u8) ∧
        (placed = .Overlap → r' = r) ∧
        (placed = .In →
          ss'.length = ss.length ∧ bs'.length = bs.length ∧
          (∀ (h : idx.val < ss.val.length),
            let sl := ss.val[idx.val]'h
            ∃ newReach : Usize,
              newReach.val = max sl.reach.val (start.val + data.length) ∧
              ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
          (∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
            bs'.val[p]? = bs.val[p]?) ∧
          (∀ pos < r.data_max.val,
            bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
              if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
              else bs.val[slotBase r.data_max.val idx.val + 128 + pos]?) ∧
          (∀ b < r.data_max.val / 8,
            bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
              if start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) then some 1#u8
              else bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
          (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
            p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?))

/-- Specification of `reasm.Reassembly.place` without the bound of the slot's end: the result is `ReasmWfExc`,
well-formed except that the slot's `total` may lie below its new `reach`. -/
theorem reasm_place_exc_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start : Usize) (data : Slice U8) (overlaps : reasm.Overlaps)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    :
    ∃ (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      PlaceExcPost mem r idx start data overlaps placed r' := by
  obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hum := usize_max_ge
  have hdm := hwf.dataMaxBound
  have halign := hwf.dataMaxAligned
  obtain ⟨en, hen, henv⟩ := usize_add_ok start (Slice.len data) (by show start.val + data.length ≤ _; omega)
  have hdl_val : (Slice.len data).val = data.length := rfl
  by_cases hzero : en = start
  · have hdl0 : data.length = 0 := by
      have : en.val = start.val := congrArg UScalar.val hzero
      rw [henv, hdl_val] at this; omega
    obtain ⟨r', ss', hempty_post⟩ :=
      place_empty_step mem r ss idx start data hwf hss hidx (hgath ss hss)
        hdl0 hfit
    refine ⟨.In, r', { hempty_post with
      ok_eq := ?_
      on_empty := fun _ => ⟨rfl, hempty_post.memory_eq, ?_⟩
      on_data := fun hpos => by omega }⟩
    · unfold reasm.Reassembly.place
      simp only [hen, bind_ok, hzero, ↓reduceIte]
      exact hempty_post.ok_eq
    · intro ss1 ss1' h1 h1'
      rw [hss, Result.ok.injEq] at h1; subst h1
      rw [hempty_post.slots_ref, Result.ok.injEq] at h1'; subst h1'
      exact ⟨hempty_post.slots_len, hempty_post.slot_reach⟩
  · have hdl_pos : 0 < data.length := by
      have : en.val ≠ start.val := fun e => hzero (UScalar.eq_of_val_eq e)
      rw [henv, hdl_val] at this; omega
    have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
    have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
    have hbs_max : bs.length ≤ Usize.max := bs.property
    have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
        slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
      unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
    obtain ⟨first, hfirst, hfirstv⟩ := usize_div8_ok start
    obtain ⟨last, hlast, hlastv⟩ := ceilDiv8_spec en
    have hlastv' : last.val = ceilDiv8 (start.val + data.length) := by rw [hlastv, henv]; rfl
    have hfl_le : first.val ≤ last.val ∧ last.val ≤ r.data_max.val / 8 := by
      rw [hfirstv, hlastv']; unfold ceilDiv8; omega
    obtain ⟨i1, hi1, hi1v⟩ := base_spec mem r idx hdm (by unfold slotBase at hmul_eq; omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok i1 reasm.HEAD (by rw [hi1v, head_val]; omega)
    obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i2 r.data_max (by rw [hi2v, hi1v, head_val]; omega)
    have hblocksv' : blocks.val = slotBlocksOff r.data_max.val idx.val := by
      unfold slotBlocksOff; rw [hblocksv, hi2v, hi1v, head_val]
    cases overlaps with
    | Allowed =>
      obtain ⟨r', ss', bs', hwrite_post⟩ :=
        place_write_step mem r ss bs idx start en blocks first last data hwf hss hbs hidx
          (hgath ss hss) (by rw [henv]; rfl) hdl_pos hfit hblocksv' hfirstv hlastv'
      refine ⟨.In, r', { hwrite_post with
        ok_eq := ?_
        on_empty := fun h0 => by omega
        on_data := ?_ }⟩
      · unfold reasm.Reassembly.place
        simp only [hen, hzero, ↓reduceIte, hfirst, hlast, hi1, hi2, hblocks, bind_ok, Bool.false_eq_true]
        simpa only [hi1, hi2, bind_ok] using hwrite_post.ok_eq
      · intro _ ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hbs, Result.ok.injEq] at hb1; subst hb1
        rw [hwrite_post.slots_ref, Result.ok.injEq] at h1'; subst h1'
        rw [hwrite_post.memory_ref, Result.ok.injEq] at hb1'; subst hb1'
        refine ⟨⟨(fun h => nomatch h), fun h => nomatch h.1⟩, (fun h => nomatch h), fun _ => ?_⟩
        refine ⟨hwrite_post.slots_len, hwrite_post.memory_len, fun h => ?_, hwrite_post.head_same,
          hwrite_post.data_written, ?_, hwrite_post.others_same⟩
        · obtain ⟨hnr, hset⟩ := hwrite_post.slot_reach h
          exact ⟨_, hnr, hset⟩
        · intro b hb; rw [hwrite_post.blocks_written b hb, hfirstv, hlastv']
    | Refused =>
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok blocks first (by rw [hblocksv']; unfold slotBlocksOff; omega)
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok blocks last (by rw [hblocksv']; unfold slotBlocksOff; omega)
      obtain ⟨s1, hs1, hs1v, hs1l⟩ := slice_range_index_ok bs i3 i4
        (by rw [hi3v, hi4v]; omega) (by rw [hi4v, hblocksv']; unfold slotBlocksOff; omega)
      have hs1_room : s1.length + 8 ≤ Usize.max := by rw [hs1l, hi4v, hi3v]; omega
      obtain ⟨b1, hb1, hb1iff⟩ := any_marked_spec s1 hs1_room
      have h01 := (hswfs idx.val hidx).blocks01
      have hov_iff : b1 = true ↔ ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
          bs.val[slotBlocksOff r.data_max.val idx.val + b]? = some 1#u8 := by
        rw [hb1iff]
        constructor
        · rintro ⟨j, hj, hjne⟩
          have hj' : j < last.val - first.val := by rw [hs1l, hi4v, hi3v] at hj; omega
          have hge : first.val + j < r.data_max.val / 8 := by omega
          have hget : s1.val[j]? = bs.val[slotBlocksOff r.data_max.val idx.val + (first.val + j)]? := by
            rw [hs1v, List.getElem?_slice i3.val i4.val j bs.val ⟨by simp only [Slice.length] at hsb_bound; rw [hi4v, hblocksv']; unfold slotBlocksOff; omega, by rw [hi3v, hi4v]; omega⟩]
            congr 1; rw [hi3v, hblocksv']; omega
          rw [hget] at hjne
          rcases h01 (first.val + j) hge with h0 | h1
          · exact absurd h0 hjne
          · exact ⟨first.val + j, by rw [← hfirstv]; omega, by rw [← hlastv']; omega, h1⟩
        · rintro ⟨b, hb1', hb2', hbm⟩
          refine ⟨b - first.val, by rw [hs1l, hi4v, hi3v]; omega, ?_⟩
          have hget : s1.val[b - first.val]? = bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
            rw [hs1v, List.getElem?_slice i3.val i4.val (b - first.val) bs.val ⟨by simp only [Slice.length] at hsb_bound; rw [hi4v, hblocksv']; unfold slotBlocksOff; omega, by rw [hi3v, hi4v]; omega⟩]
            congr 1; rw [hi3v, hblocksv']; omega
          rw [hget, hbm]
          intro heq
          exact u8_zero_ne_one.symm (Option.some.inj heq)
      cases hb1_val : b1 with
      | true =>
        refine ⟨.Overlap, r,
          { ok_eq := ?_
            wf := hwf.toExc _
            count_eq := rfl
            data_max_eq := rfl
            holding_eq := rfl
            earliest_eq := rfl
            on_empty := fun h0 => by omega
            on_data := ?_ }⟩
        · unfold reasm.Reassembly.place
          simp only [hen, hzero, ↓reduceIte, hfirst, hlast, hi1, hi2, hblocks, hbs, hi3, hi4, hs1,
            hb1, hb1_val, bind_ok]
        · intro _ ss1 bs1 ss1' bs1' h1 hbm1 h1' hbm1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hbs, Result.ok.injEq] at hbm1; subst hbm1
          refine ⟨⟨fun _ => ⟨rfl, hov_iff.mp hb1_val⟩, fun _ => rfl⟩, fun _ => rfl, fun h => by cases h⟩
      | false =>
        obtain ⟨r', ss', bs', hwrite_post⟩ :=
          place_write_step mem r ss bs idx start en blocks first last data hwf hss hbs hidx
            (hgath ss hss) (by rw [henv]; rfl) hdl_pos hfit hblocksv' hfirstv hlastv'
        have hdo' : (do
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
          simpa only [hi3, hi4, bind_ok] using hwrite_post.ok_eq
        refine ⟨.In, r', { hwrite_post with
          ok_eq := ?_
          on_empty := fun h0 => by omega
          on_data := ?_ }⟩
        · unfold reasm.Reassembly.place
          simp only [hen, hzero, ↓reduceIte, hfirst, hlast, hi1, hi2, hblocks, hbs, hi3, hi4, hs1,
            hb1, hb1_val, Bool.false_eq_true, bind_ok]
          simpa only [hi1, hi2, bind_ok] using hdo'
        · intro _ ss1 bs1 ss1' bs1' h1 hbm1 h1' hbm1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hbs, Result.ok.injEq] at hbm1; subst hbm1
          rw [hwrite_post.slots_ref, Result.ok.injEq] at h1'; subst h1'
          rw [hwrite_post.memory_ref, Result.ok.injEq] at hbm1'; subst hbm1'
          refine ⟨⟨(fun h => nomatch h), fun ⟨_, hex⟩ => by
            have := hov_iff.mpr hex; rw [hb1_val] at this; cases this⟩,
            (fun h => nomatch h), fun _ => ?_⟩
          refine ⟨hwrite_post.slots_len, hwrite_post.memory_len, fun h => ?_, hwrite_post.head_same,
            hwrite_post.data_written, ?_, hwrite_post.others_same⟩
          · obtain ⟨hnr, hset⟩ := hwrite_post.slot_reach h
            exact ⟨_, hnr, hset⟩
          · intro b hb; rw [hwrite_post.blocks_written b hb, hfirstv, hlastv']

/-- What `reasm.Reassembly.place` returns: a well-formed `r'` of the same size, holding, and `earliest` as
`r`. -/
structure PlacePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start : Usize) (data : Slice U8) (overlaps : reasm.Overlaps)
    (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.place mem r idx start data overlaps = ok (placed, r')
  wf : ReasmWf mem r'
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  /-- An empty fragment only raises the slot's `reach` to its start. -/
  on_empty : data.length = 0 → placed = .In ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          let sl := ss.val[idx.val]'h
          ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
            ss'.val = ss.val.set idx.val { sl with reach := newReach }
  /-- A fragment with data is refused on an overlap the slot does not allow, and otherwise written. -/
  on_data : 0 < data.length →
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        (placed = .Overlap ↔
          overlaps = .Refused ∧
          ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
            bs.val[slotBlocksOff r.data_max.val idx.val + b]? = some 1#u8) ∧
        (placed = .Overlap → r' = r) ∧
        (placed = .In →
          ss'.length = ss.length ∧ bs'.length = bs.length ∧
          (∀ (h : idx.val < ss.val.length),
            let sl := ss.val[idx.val]'h
            ∃ newReach : Usize,
              newReach.val = max sl.reach.val (start.val + data.length) ∧
              ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
          (∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
            bs'.val[p]? = bs.val[p]?) ∧
          (∀ pos < r.data_max.val,
            bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
              if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
              else bs.val[slotBase r.data_max.val idx.val + 128 + pos]?) ∧
          (∀ b < r.data_max.val / 8,
            bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
              if start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) then some 1#u8
              else bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
          (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
            p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?))

/-- Full specification of `reasm.Reassembly.place`. -/
theorem reasm_place_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start : Usize) (data : Slice U8) (overlaps : reasm.Overlaps)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    (htot_fit : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).total = reasm.UNKNOWN ∨ start.val + data.length ≤ (ss.val[idx.val]'h).total.val) :
    ∃ (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      PlacePost mem r idx start data overlaps placed r' := by
  obtain ⟨placed, r', hplace_post⟩ :=
    reasm_place_exc_spec mem r idx start data overlaps hwf hidx hfit hgath
  have hwfx := hplace_post.wf
  have hdm := hplace_post.data_max_eq
  have h0 := hplace_post.on_empty
  have hpos := hplace_post.on_data
  refine ⟨placed, r', { hplace_post with wf := ?_ }⟩
  obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt0 := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt0; omega
  have hok0 : SlotTotalOk r.data_max.val (ss.val[idx.val]'hidx_vl) := (hswfs idx.val hidx).totalBound
  have hfit0 := htot_fit ss hss hidx_vl
  refine hwfx.toWf ?_
  intro ss' hss' hl
  rw [hdm]
  obtain ⟨ss2, bs', hsl2⟩ := hwfx.memSlices
  have hss2 := hsl2.slots_ref
  have hbs' := hsl2.memory_ref
  have hss2_eq : ss2 = ss' := by
    have := hss2.symm.trans hss'
    rw [Result.ok.injEq] at this
    exact this
  subst hss2_eq
  by_cases hd0 : data.length = 0
  · obtain ⟨_, _, hupd⟩ := h0 hd0
    obtain ⟨_, hset⟩ := hupd ss ss2 hss hss'
    obtain ⟨nr, hnr, hset'⟩ := hset hidx_vl
    have hget : ss2.val[idx.val]'hl = { ss.val[idx.val]'hidx_vl with reach := nr } := by
      simp only [hset', List.getElem_set_self]
    rw [hget]
    exact slotTotalOk_reach hok0 hnr (by simpa [hd0] using hfit0)
  · obtain ⟨_, hov_eq, hin⟩ := hpos (by omega) ss bs ss2 bs' hss hbs hss' hbs'
    cases placed with
    | Overlap =>
      have hr := hov_eq rfl
      subst hr
      have hss_eq : ss2 = ss := by
        have := hss'.symm.trans hss
        rw [Result.ok.injEq] at this
        exact this
      subst hss_eq
      exact hok0
    | In =>
      obtain ⟨_, _, hset, _⟩ := hin rfl
      obtain ⟨nr, hnr, hset'⟩ := hset hidx_vl
      have hget : ss2.val[idx.val]'hl = { ss.val[idx.val]'hidx_vl with reach := nr } := by
        simp only [hset', List.getElem_set_self]
      rw [hget]
      exact slotTotalOk_reach hok0 hnr hfit0

/-- Block-table overlap implies RFC `Host.Overlap` (no false positives for `Overlaps.Refused`). -/
theorem place_overlap_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (g : Fragment) (hstart8 : g.start % 8 = 0) (hpos : g.start < g.finish)
    (hfit : g.finish ≤ dataMax) (halign : dataMax % 8 = 0)
    (hblk : ∃ b, g.start / 8 ≤ b ∧ b < ceilDiv8 g.finish ∧
      bs.val[slotBlocksOff dataMax i + b]? = some 1#u8) :
    ∃ f ∈ q.fragments, Overlap g f := by
  have hG := hm.gathering hg
  have hfrags := hG.fragments_ok
  have hblks := hG.blocks_marked
  obtain ⟨b, hb1, hb2, hmarked⟩ := hblk
  have hblt : b < dataMax / 8 := by unfold ceilDiv8 at hb2; omega
  obtain ⟨f, hf, hfpos, hfb1, hfb2⟩ := (hblks b hblt).mp hmarked
  have hf8 := (hfrags f hf).2.1
  have hg_lo : g.start ≤ 8 * b := by omega
  have hg_hi : 8 * b < g.finish := by unfold ceilDiv8 at hb2; omega
  have hf_lo : f.start ≤ 8 * b := by omega
  have hf_hi : 8 * b < f.finish := by unfold ceilDiv8 at hfb2; omega
  exact ⟨f, hf, Or.inl ⟨hpos, hfpos, by omega, by omega⟩⟩

/-- No marked blocks in `[g.start / 8 .. ceilDiv8 g.finish)` implies `g` does not overlap
any existing non-empty fragment in `q.fragments` (no false negatives for non-empty fragments). -/
theorem place_no_overlap_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (g : Fragment) (hstart8 : g.start % 8 = 0) (hpos : g.start < g.finish)
    (halign : dataMax % 8 = 0)
    (hnone : ∀ b, g.start / 8 ≤ b → b < ceilDiv8 g.finish →
      bs.val[slotBlocksOff dataMax i + b]? ≠ some 1#u8) :
    ∀ f ∈ q.fragments, f.start < f.finish → ¬ (g.start < f.finish ∧ f.start < g.finish) := by
  have hG := hm.gathering hg
  have hfrags := hG.fragments_ok
  have hblks := hG.blocks_marked
  intro f hf hfpos ⟨h1, h2⟩
  have hf8 := (hfrags f hf).2.1
  have hffin := (hfrags f hf).2.2.1
  let pos := max g.start f.start
  have hpos8 : pos % 8 = 0 := by
    dsimp only [pos]; rw [Nat.max_def]; split_ifs <;> omega
  let b := pos / 8
  have hb_lt_dm : b < dataMax / 8 := by dsimp only [b, pos]; omega
  have hb_g1 : g.start / 8 ≤ b := by dsimp only [b, pos]; omega
  have hb_g2 : b < ceilDiv8 g.finish := by unfold ceilDiv8; dsimp only [b, pos]; omega
  have hb_f1 : f.start / 8 ≤ b := by dsimp only [b, pos]; omega
  have hb_f2 : b < ceilDiv8 f.finish := by unfold ceilDiv8; dsimp only [b, pos]; omega
  exact hnone b hb_g1 hb_g2 ((hblks b hb_lt_dm).mpr ⟨f, hf, hfpos, hb_f1, hb_f2⟩)

/-! ### `keep_headers` -/

/-- What `keep_headers` of `headers` in slot `idx` leaves of the slices `ss`/`bs` (now `ss'`/`bs'`): the
same lengths, the slot's `head` set to the headers' length, the headers written into the slot's head area,
and every other octet unchanged. -/
structure KeptHeaders (dataMax : Nat) (idx : Usize) (headers : Slice U8) (ss : Slice reasm.Slot)
    (bs : Slice U8) (ss' : Slice reasm.Slot) (bs' : Slice U8) : Prop where
  slots_len : ss'.length = ss.length
  memory_len : bs'.length = bs.length
  slot_set : ∀ (h : idx.val < ss.val.length),
      ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with head := Slice.len headers }
  head_written : slotHeadBytes bs' dataMax idx.val headers.length = headers.val
  data_same : ∀ p, slotBase dataMax idx.val + 128 ≤ p → p < slotBase dataMax (idx.val + 1) →
      bs'.val[p]? = bs.val[p]?
  others_same : ∀ j, j ≠ idx.val → ∀ p, slotBase dataMax j ≤ p →
      p < slotBase dataMax (j + 1) → bs'.val[p]? = bs.val[p]?

/-- What `reasm.Reassembly.keep_headers` returns: `r'` of the same size, holding, and `earliest`, whose
slot `idx` keeps `headers` in its header area and every other byte as it was. -/
structure KeepHeadersPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (headers : Slice U8)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.keep_headers mem r idx headers = ok r'
  wf : ReasmWf mem r'
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  slices_after : ∀ ss bs ss' bs',
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
      KeptHeaders r.data_max.val idx headers ss bs ss' bs'

theorem reasm_keep_headers_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx : Usize) (headers : Slice U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hhdr_le : headers.length ≤ 128)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ r', KeepHeadersPost mem r idx headers r' := by
  obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hblen := hsl.memory_fit
  have hswfs := hsl.slot_wf
  have hheld := hsl.held_iff
  have huniq := hsl.keys_distinct
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨en, hen, henv⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
  have hhdr_len_val : (Slice.len headers).val = headers.length := rfl
  obtain ⟨st, hst, hstv⟩ := usize_sub_ok en (Slice.len headers) (by rw [henv, hbiv, head_val, hhdr_len_val]; omega)
  obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨s1, idxBackB, hrange_post⟩ := slice_range_index_mut_ok bs st en
    (by rw [hstv]; omega) (by rw [henv, hbiv, head_val]; omega)
  have hidxB := hrange_post.ok_eq
  have hs1l := hrange_post.len_eq
  have hidxBackB := hrange_post.back_eq
  have hcopy_len : s1.length = headers.length := by
    rw [hs1l, hstv, hhdr_len_val, henv, hbiv, head_val]; omega
  have hcopy := slice_copy_u8_ok s1 headers hcopy_len
  let bs' := idxBackB headers
  have hbs'_eq : bs' = bs.setSlice! st.val headers.val := hidxBackB headers
  have hbs'_len : bs'.length = bs.length := by
    simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
  have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
    hrefB bs' hbs'_len
  have hstv' : st.val = slotBase r.data_max.val idx.val + 128 - headers.length := by
    rw [hstv, henv, hbiv, head_val, hhdr_len_val]
  have hhead_ok : slotHeadBytes bs' r.data_max.val idx.val headers.length = headers.val := by
    unfold slotHeadBytes
    have hbs'_vlen : bs'.val.length = bs.length := hbs'_len
    apply List.ext_getElem
    · rw [List.slice_length]
      show min (bs'.val.length - _) (_ - _) = headers.length; omega
    · intro k hk1 hk2
      have hk_lt : k < headers.length := hk2
      have hlen_bs' : slotBase r.data_max.val idx.val + 128 ≤ bs'.val.length := by omega
      have hget := List.getElem?_slice (slotBase r.data_max.val idx.val + 128 - headers.length)
        (slotBase r.data_max.val idx.val + 128) k bs'.val ⟨hlen_bs', by omega⟩
      rw [List.getElem?_eq_getElem hk1] at hget
      have hget_rhs : bs'.val[slotBase r.data_max.val idx.val + 128 - headers.length + k]? =
          (bs.val.setSlice! st.val headers.val)[st.val + k]? := by
        rw [hbs'_eq, Slice.setSlice!_val, ← hstv']
      rw [hget_rhs] at hget
      have hmid : st.val ≤ st.val + k ∧ st.val + k - st.val < headers.val.length ∧ st.val + k < bs.val.length := by
        show st.val ≤ st.val + k ∧ st.val + k - st.val < headers.length ∧ st.val + k < bs.length
        rw [hstv']; omega
      rw [List.setSlice!_getElem?_middle bs.val headers.val st.val _ hmid,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk2] at hget
      exact Option.some.inj hget
  have htail_eq : ∀ p, slotBase r.data_max.val idx.val + 128 ≤ p →
      p < slotBase r.data_max.val (idx.val + 1) → bs'.val[p]? = bs.val[p]? := by
    intro p hp1 _
    rw [hbs'_eq, Slice.setSlice!_val]
    apply List.setSlice!_getElem?_suffix
    show st.val + headers.length ≤ p; rw [hstv']; omega
  have hother_mem : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]? := by
    intro j hjne p hp1 hp2
    rw [hbs'_eq]
    exact setSlice_preserves_other_slot hjne
      (by rw [hstv']; omega)
      (by show st.val + headers.length ≤ slotBase r.data_max.val (idx.val + 1); rw [hstv']; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidx_post⟩ := slice_index_mut_ok ss idx hidx_sl
  have hidxMutS := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBackS := hidx_post.back_eq
  let newSl : reasm.Slot := { sl with head := Slice.len headers }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  have hph_sl : sl.phase = .Gathering := by rw [hslv]; exact hgath ss hss hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hgath ss hss hidx_vl]; intro h; cases h
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    { r with memory := backB bs', slots := backS ss' }
  have hwf' : ReasmWf mem r' := by
    refine hwf.with_memory_slots hsl ss' bs'
        ?slotsRef ?memoryRef ?countLe ?memoryFit ?slotWf ?heldIff ?keysDistinct
    case slotsRef => exact hss'_ref
    case memoryRef => exact hbs'_ref
    case countLe => rw [hss'_len]; exact hcnt
    case memoryFit => rw [hbs'_len]; exact hblen
    case slotWf =>
      intro i hi hil'
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        have hblk_same : ∀ b < r.data_max.val / 8,
            bs'.val[slotBlocksOff r.data_max.val idx.val + b]? = bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
          intro b hb
          exact htail_eq _ (by unfold slotBlocksOff; omega)
            (by unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega)
        refine hwas.frame [.slot .head] (by reasm_same [hslv, hblk_same]) ?_
        reasm_rest
        case headBound => exact fun _ => hhdr_le
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact slotWf_of_mem_eq halign (hother_mem i heq) (hswfs i hi)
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
  refine ⟨r', { ok_eq := ?_, wf := hwf', count_eq := rfl, data_max_eq := rfl, holding_eq := rfl,
                earliest_eq := rfl, slices_after := ?_ }⟩
  · unfold reasm.Reassembly.keep_headers
    rw [hbi, bind_ok, hen, bind_ok]
    show (Std.bind (en - Slice.len headers) _) = _
    rw [hst, bind_ok, hmutB, bind_ok]
    show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs { start := st, «end» := en }) _) = _
    rw [hidxB, bind_ok]
    show (Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 headers) _) = _
    rw [hcopy, bind_ok, hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show ok { r with memory := backB (idxBackB headers), slots := backS (idxBackS { sl with head := Slice.len headers }) } = ok r'
    rw [hidxBackS]
  · intro ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hbs, Result.ok.injEq] at hb1; subst hb1
    rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
    rw [hbs'_ref, Result.ok.injEq] at hb1'; subst hb1'
    refine { slots_len := hss'_len, memory_len := hbs'_len, slot_set := (fun h => ?_), head_written := hhead_ok,
             data_same := htail_eq, others_same := hother_mem }
    rw [hss'_val]; simp only [newSl, hslv]

/-! ### `complete` -/

theorem reasm_complete_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (b : Bool),
        let sl := ss.val[idx.val]'h
        reasm.Reassembly.complete mem r idx = ok b ∧
        (b = true ↔ sl.head.val ≠ 0 ∧ sl.total ≠ reasm.UNKNOWN ∧
          ∀ blk < ceilDiv8 sl.total.val, bs.val[slotBlocksOff r.data_max.val idx.val + blk]? = some 1#u8) := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  by_cases hhd0 : sl.head = 0#usize
  · refine ⟨hidx_vl, false, ?_, ?_⟩
    · unfold reasm.Reassembly.complete
      simp only [hss, hsl, bind_ok, hhd0, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and]
      intro hne; exact absurd (by rw [← hslv, hhd0]; scalar_tac) hne
  · have hhd_ne : sl.head.val ≠ 0 := fun e => hhd0 (UScalar.eq_of_val_eq (by rw [e]; scalar_tac))
    by_cases htotu : sl.total = reasm.UNKNOWN
    · refine ⟨hidx_vl, false, ?_, ?_⟩
      · unfold reasm.Reassembly.complete
        simp only [hss, hsl, bind_ok, hhd0, htotu, ↓reduceIte]
      · simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ hne; exact absurd (by rw [← hslv, htotu]) hne
    · have hnf := hnotfree ss hss hidx_vl
      have htot_le : sl.total.val ≤ r.data_max.val := by
        rcases (hswfs idx.val hidx).totalBound hnf with hu | ⟨_, hle⟩
        · exact absurd (by rw [hslv]; exact hu) htotu
        · rw [hslv]; exact hle
      have hdm := hwf.dataMaxBound
      have halign := hwf.dataMaxAligned
      have hum := usize_max_ge
      have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
      have hceil_tot : ceilDiv8 sl.total.val ≤ r.data_max.val / 8 := by unfold ceilDiv8; omega
      have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
      have hbs_max : bs.length ≤ Usize.max := bs.property
      have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
          slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
        unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
      obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hdm (by unfold slotBase at hmul_eq; omega)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
      obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i1 r.data_max (by rw [hi1v, hbiv, head_val]; omega)
      have hblocksv' : blocks.val = slotBlocksOff r.data_max.val idx.val := by
        unfold slotBlocksOff; rw [hblocksv, hi1v, hbiv, head_val]
      obtain ⟨i2, hi2, hi2v⟩ := ceilDiv8_spec sl.total
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok blocks i2 (by rw [hblocksv', hi2v]; unfold slotBlocksOff; omega)
      obtain ⟨s2, hs2, hs2v, hs2l⟩ := slice_range_index_ok bs blocks i3
        (by rw [hi3v]; omega) (by rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega)
      have hs2_len_eq : s2.length = ceilDiv8 sl.total.val := by rw [hs2l, hi3v, hi2v]; omega
      have hs2_room : s2.length + 8 ≤ Usize.max := by rw [hs2_len_eq]; omega
      have hs2_01 : ∀ j < s2.length, s2.val[j]? = some 0#u8 ∨ s2.val[j]? = some 1#u8 := by
        intro j hj
        have hj' : j < ceilDiv8 sl.total.val := by omega
        have hget : s2.val[j]? = bs.val[slotBlocksOff r.data_max.val idx.val + j]? := by
          rw [hs2v, List.getElem?_slice blocks.val i3.val j bs.val
            ⟨by simp only [Slice.length] at hsb_bound; rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega,
             by rw [hi3v, hi2v]; omega⟩]
          congr 1; rw [hblocksv']
        rw [hget]
        exact (hswfs idx.val hidx).blocks01 j (by omega)
      obtain ⟨b, hb, hbiff⟩ := all_marked_spec s2 hs2_room hs2_01
      refine ⟨hidx_vl, b, ?_, ?_⟩
      · unfold reasm.Reassembly.complete
        simp only [hss, hsl, hhd0, htotu, ↓reduceIte, hbi, hi1, hblocks, hbs, hi2, hi3, hs2, hb, bind_ok]
      · rw [hbiff, hs2_len_eq]
        constructor
        · intro hall
          refine ⟨by rw [← hslv]; exact hhd_ne, by rw [← hslv]; exact htotu, ?_⟩
          intro blk hblk
          rw [← hslv] at hblk
          have h1 := hall blk hblk
          have hget : s2.val[blk]? = bs.val[slotBlocksOff r.data_max.val idx.val + blk]? := by
            rw [hs2v, List.getElem?_slice blocks.val i3.val blk bs.val
              ⟨by simp only [Slice.length] at hsb_bound; rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega,
               by rw [hi3v, hi2v]; omega⟩]
            congr 1; rw [hblocksv']
          rw [← hget]; exact h1
        · rintro ⟨_, _, hall⟩ blk hblk
          have hget : s2.val[blk]? = bs.val[slotBlocksOff r.data_max.val idx.val + blk]? := by
            rw [hs2v, List.getElem?_slice blocks.val i3.val blk bs.val
              ⟨by simp only [Slice.length] at hsb_bound; rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega,
               by rw [hi3v, hi2v]; omega⟩]
            congr 1; rw [hblocksv']
          rw [hget]
          exact hall blk (by rw [← hslv]; exact hblk)

/-- Semantic bridge for `complete`: when a `Gathering` slot matching `(k, q)` reports
complete, `Finished q sl.total.val z` and `Reassembles q.fragments sl.total.val` hold
for the slot's data octets. -/
theorem reasm_complete_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (halign : dataMax % 8 = 0) (hblen : slotBase dataMax (i + 1) ≤ bs.val.length)
    (hhd : sl.head.val ≠ 0) (htot : sl.total ≠ reasm.UNKNOWN) (htot_le : sl.total.val ≤ dataMax)
    (hall : ∀ blk < ceilDiv8 sl.total.val, bs.val[slotBlocksOff dataMax i + blk]? = some 1#u8) :
    ∃ z, Finished q sl.total.val z ∧
      Reassembles q.fragments sl.total.val (wire (slotDataBytes bs dataMax i sl.total.val)) := by
  have hG := hm.gathering hg
  have htot_m := hG.total_last
  have hfrags := hG.fragments_ok
  have hblks := hG.blocks_marked
  have hdat := hG.data_held
  have hhd0 := hG.head_zero_iff
  have hlast : q.last = some sl.total.val := by
    rcases htot_m with ⟨hu, _⟩ | ⟨_, hs⟩
    · exact absurd hu htot
    · exact hs
  have hzero_ex : ∃ z, q.zero = some z := by
    cases hz : q.zero with
    | none => exact absurd (hhd0.mpr hz) hhd
    | some z => exact ⟨z, rfl⟩
  obtain ⟨z, hz⟩ := hzero_ex
  have hcov : ∀ pos < sl.total.val, ∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish := by
    intro pos hpos
    let blk := pos / 8
    have hblk_lt : blk < ceilDiv8 sl.total.val := by unfold ceilDiv8; dsimp only [blk]; omega
    have hblk_dm : blk < dataMax / 8 := by unfold ceilDiv8 at hblk_lt; omega
    obtain ⟨f, hf, _, hfb1, hfb2⟩ := (hblks blk hblk_dm).mp (hall blk hblk_lt)
    obtain ⟨hfal, hf8, _, _, hflast⟩ := hfrags f hf
    have hlo : f.start ≤ pos := by dsimp only [blk] at hfb1; omega
    have hhi : pos < f.finish := by
      cases hfm : f.more with
      | true =>
        have hlen8 : f.bytes.length % 8 = 0 := hfal hfm
        have hfin8 : f.finish % 8 = 0 := by unfold Fragment.finish; omega
        unfold ceilDiv8 at hfb2; dsimp only [blk] at hfb2; omega
      | false =>
        have hfeq := hflast hfm
        rw [hlast] at hfeq
        have : sl.total.val = f.finish := Option.some.inj hfeq
        omega
    exact ⟨f, hf, hlo, hhi⟩
  have hfin : Finished q sl.total.val z := ⟨hlast, ⟨sl.total.val, hlast, hcov⟩, hz⟩
  have hdata_end : slotBase dataMax i + 128 + sl.total.val ≤ bs.val.length := by
    have : slotBase dataMax (i + 1) = slotBase dataMax i + 128 + dataMax + dataMax / 8 := by
      unfold slotBase slotBytesNat ceilDiv8; rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hreasm : Reassembles q.fragments sl.total.val (wire (slotDataBytes bs dataMax i sl.total.val)) := by
    refine ⟨?_, ?_⟩
    · rw [wire_length]; unfold slotDataBytes; rw [List.slice_length]; omega
    · intro pos byte hget
      have hpos : pos < sl.total.val := by
        have hlt := List.getElem?_eq_some_iff.mp hget
        obtain ⟨h1, _⟩ := hlt
        rw [wire_length] at h1; unfold slotDataBytes at h1; rw [List.slice_length] at h1; omega
      obtain ⟨f, hf, u, hu, hfb⟩ := hdat pos (hcov pos hpos)
      have hget_u : (slotDataBytes bs dataMax i sl.total.val)[pos]? = some u := by
        unfold slotDataBytes
        rw [List.getElem?_slice _ _ _ _ ⟨hdata_end, by omega⟩]
        exact hu
      have hget_w : (wire (slotDataBytes bs dataMax i sl.total.val))[pos]? =
          some (UInt8.ofBitVec u.bv) := by
        simp only [wire, List.getElem?_map, hget_u, Option.map_some]
      rw [hget_w] at hget
      cases hget
      exact ⟨f, hf, hfb⟩
  exact ⟨z, hfin, hreasm⟩

/-- The converse of `reasm_complete_rfc`: when `Reasm::complete` says no, the entry is not finished. -/
theorem reasm_incomplete_unfinished {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (halign : dataMax % 8 = 0) (htot_le : sl.total ≠ reasm.UNKNOWN → sl.total.val ≤ dataMax)
    (hnot : ¬ (sl.head.val ≠ 0 ∧ sl.total ≠ reasm.UNKNOWN ∧
      ∀ blk < ceilDiv8 sl.total.val, bs.val[slotBlocksOff dataMax i + blk]? = some 1#u8)) :
    ¬ ∃ n z, Finished q n z := by
  rintro ⟨n, z, hfin⟩
  obtain ⟨hlast, ⟨n', hlast', hcov⟩, hz⟩ := hfin
  have hG := hm.gathering hg
  have htot_m := hG.total_last
  have hblks := hG.blocks_marked
  have hhd0 := hG.head_zero_iff
  have hn' : n' = n := by rw [hlast] at hlast'; exact (Option.some.inj hlast').symm
  subst hn'
  have htot_ne : sl.total ≠ reasm.UNKNOWN := by
    rcases htot_m with ⟨_, hl⟩ | ⟨hne, _⟩
    · rw [hl] at hlast; cases hlast
    · exact hne
  have htot_val : sl.total.val = n' := by
    rcases htot_m with ⟨hu, _⟩ | ⟨_, hl⟩
    · exact absurd hu htot_ne
    · rw [hl] at hlast; exact Option.some.inj hlast
  have hhd : sl.head.val ≠ 0 := by
    intro h0
    have := hhd0.mp h0
    rw [hz] at this; cases this
  apply hnot
  refine ⟨hhd, htot_ne, fun blk hblk => ?_⟩
  have hle := htot_le htot_ne
  unfold ceilDiv8 at hblk
  have hpos : blk * 8 < n' := by omega
  obtain ⟨f, hf, hlo, hhi⟩ := hcov (blk * 8) hpos
  have hblk_dm : blk < dataMax / 8 := by omega
  exact (hblks blk hblk_dm).mpr ⟨f, hf, by omega, by omega, by unfold ceilDiv8; omega⟩

/-! ### `unit` and `unit_mut` -/

/-- What `reasm.Reassembly.unit` returns for slot `idx` (read as `sl`, its data `len` bytes long): the slot's
kept headers followed by its data. -/
structure UnitPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (bs : Slice U8)
    (u : Slice U8) (sl : reasm.Slot) (len : Nat) : Prop where
  ok_eq : reasm.Reassembly.unit mem r idx = ok u
  val_eq : u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val len
  val_append : u.val = slotHeadBytes bs r.data_max.val idx.val sl.head.val ++
      slotDataBytes bs r.data_max.val idx.val len
  len_eq : u.length = sl.head.val + len

theorem reasm_unit_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8),
        let sl := ss.val[idx.val]'h
        let len := if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val
        UnitPost mem r idx bs u sl len := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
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
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
  obtain ⟨st, hst, hstv⟩ := usize_sub_ok i1 sl.head (by rw [hi1v, hbiv, head_val]; omega)
  obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok i1 lenU (by rw [hi1v, hbiv, head_val]; omega)
  obtain ⟨u, hu, huv, hul⟩ := slice_range_index_ok bs st i3
    (by rw [hstv, hi3v]; omega) (by rw [hi3v, hi1v, hbiv, head_val]; omega)
  have hstv' : st.val = slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val := by
    rw [hstv, hi1v, hbiv, head_val, hslv]
  have hi3v' : i3.val = slotBase r.data_max.val idx.val + 128 + lenU.val := by
    rw [hi3v, hi1v, hbiv, head_val]
  refine ⟨hidx_vl, u, { ok_eq := ?_, val_eq := ?_, val_append := ?_, len_eq := ?_ }⟩
  · unfold reasm.Reassembly.unit
    simp only [hss, hsl, hbi, hi1, hst, hlenU_ok, hbs, hi3, hu, bind_ok]
  · unfold slotUnitBytes
    rw [huv, hstv', hi3v', hlenU_val]
  · rw [huv, hstv', hi3v', hlenU_val]
    exact slotUnitBytes_eq_append bs r.data_max.val idx.val _ _
      (by rw [← hslv]; exact hhd_le)
      (by simp only [Slice.length] at hsb_bound; rw [← hlenU_val]; omega)
  · rw [hul, hi3v', hstv', hlenU_val]
    have : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
    omega

end Engine

end IpLayerReassemble

/-! ### What these calls may do to the reassembly slots -/

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_keep_headers_slots (laws : MemLaws mem) {i : Usize} {headers : Slice U8}
    (ran : reasm.Reassembly.keep_headers mem r i headers = ok r') : SlotsEdited mem r.slots r'.slots := by
  walk ran r'
  unfold reasm.Reassembly.keep_headers
  answer_steps
  (refine slot_edited laws (by assumption) (by assumption) ?_ ?_ <;> [exact ⟨rfl, rfl, rfl, rfl⟩; rfl])

theorem reasm_place_slots (laws : MemLaws mem) {i start : Usize} {data : Slice U8}
    {overlaps : reasm.Overlaps} {b : reasm.Placed}
    (ran : reasm.Reassembly.place mem r i start data overlaps = ok (b, r')) : SlotsEdited mem r.slots r'.slots := by
  suffices all : ∀ out, reasm.Reassembly.place mem r i start data overlaps = ok out → SlotsEdited mem r.slots out.2.slots from
    all _ ran
  unfold reasm.Reassembly.place
  answer_steps
  all_goals first
    | exact .refl _
    | (refine slot_edited laws (by assumption) (by assumption) ?_ ?_ <;> [exact ⟨rfl, rfl, rfl, rfl⟩; rfl])

end IpLayerMoves
