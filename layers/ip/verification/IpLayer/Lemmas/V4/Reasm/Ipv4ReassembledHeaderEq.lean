import IpLayer.Lemmas.V4.Reasm.Ipv4RejoinEqReassembledEcn4
import IpLayer.Lemmas.SpecFields.Storage
import IpLayer.Lemmas.WireMut

/-! # IP layer proofs: V4 Reasm

This file: `step_bind`, `reasm_hold_unit`, `reasm_unit_mut_local`, `ipv4_reassembled_header_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Direct RFC reassembly delivery (`reasm_hold_unit`, `reasm4_delivers_rfc`) -/

/-- What `reasm.Reassembly.hold` does to slot `idx` holding the reassembled `unit`: the
reassembly `r'` after it, with slots `ss'`, keeps the slot's key, cast, and unit. -/
structure HoldUnitPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize) (unit : Slice U8)
    (ss : Slice reasm.Slot) (hvl : idx.val < ss.val.length)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ss' : Slice reasm.Slot)
    (hvl' : idx.val < ss'.val.length) : Prop where
  run : reasm.Reassembly.hold mem r idx = ok r'
  count : r'.count = r.count
  holding : r'.holding = idx
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss'
  key : (ss'.val[idx.val]'hvl').key = (ss.val[idx.val]'hvl).key
  cast : (ss'.val[idx.val]'hvl').cast = (ss.val[idx.val]'hvl).cast
  unit_kept : reasm.Reassembly.unit mem r' idx = ok unit

/-- Holding slot `idx` when no slot is currently held (`r.holding = r.count`) marks
slot `idx` as `.Held` without altering its key, cast, header/total lengths, or data bytes,
so `reasm.Reassembly.unit` returns the exact same slice. -/
theorem reasm_hold_unit
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize) (unit : Slice U8)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hidx : idx.val < r.count.val)
    (hhold : r.holding = r.count)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hcnt_le : r.count.val ≤ ss.length)
    (hvl : idx.val < ss.val.length)
    (hunit : reasm.Reassembly.unit mem r idx = ok unit) :
    ∃ r' ss', ∃ (hvl' : idx.val < ss'.val.length), HoldUnitPost mem r idx unit ss hvl r' ss' hvl' := by
  have hnotlt : ¬ (r.holding < r.count) := by
    rw [hhold]; intro h; have : r.count.val < r.count.val := h; omega
  obtain ⟨sm, backS, hlawS⟩ := hSl.fields_at r.slots
  have hrefS := hlawS.ref_eq; have hmutS := hlawS.mut_eq; have hbackS := hlawS.back_ref
  rw [hss, Result.ok.injEq] at hrefS; subst hrefS
  obtain ⟨⟨sl0, backI⟩, himut, hsl0, hbackI⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec ss idx (by simpa [Slice.length] using hvl))
  let ss' := backI { sl0 with phase := .Held }
  have hss'_val : ss'.val = ss.val.set idx.val { sl0 with phase := .Held } := by
    show (backI { sl0 with phase := .Held }).val = _
    rw [hbackI]; simp only [Slice.set, Slice.setAtNat, Slice.from_val]
  have hss'_len : ss'.length = ss.length := by
    show ss'.val.length = ss.val.length; rw [hss'_val, List.length_set]
  have hvl' : idx.val < ss'.val.length := by rw [hss'_val, List.length_set]; exact hvl
  have hss'_at : ss'.val[idx.val]'hvl' = { sl0 with phase := .Held } := by
    simp only [hss'_val, List.getElem_set_self]
  let t := backS ss'
  have ht_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref t = ok ss' :=
    hbackS ss' hss'_len
  obtain ⟨e, hrec, _⟩ := reasm_recount_spec mem { r with slots := t, holding := idx } ss' ht_ref
    (by rw [hss'_len]; exact hcnt_le)
  have hhold_ok : reasm.Reassembly.hold mem r idx = ok { r with slots := t, holding := idx, earliest := e } := by
    unfold reasm.Reassembly.hold
    simp only [hnotlt, ↓reduceIte, bind_ok]
    refine step_bind hmutS ?_
    exact step_bind himut hrec
  have hidx_old : Slice.index_usize ss idx = ok sl0 := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv, hsl0]
  have hidx_new : Slice.index_usize ss' idx = ok { sl0 with phase := .Held } := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss' idx (by simpa [Slice.length] using hvl'))
    rw [hx, hxv, hss'_at]
  have hunit' : reasm.Reassembly.unit mem { r with slots := t, holding := idx, earliest := e } idx = ok unit := by
    rw [← hunit]
    unfold reasm.Reassembly.unit reasm.Reassembly.base
    simp only [ht_ref, hss, bind_ok, hidx_new, hidx_old]
  refine ⟨{ r with slots := t, holding := idx, earliest := e }, ss', hvl', {
    run := hhold_ok,
    count := rfl,
    holding := rfl,
    slots_ref := ht_ref,
    key := ?_,
    cast := ?_,
    unit_kept := hunit' }⟩
  · rw [hss'_at, hsl0]
  · rw [hss'_at, hsl0]

/-- What a write-back `r'` of slot `idx`'s unit `u'` keeps: the slots, count, size and held
slot, and `unit` then reads `u'`. -/
structure UnitWriteBack
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (u' : Slice U8) : Prop where
  slots_eq : r'.slots = r.slots
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  unit_eq : reasm.Reassembly.unit mem r' idx = ok u'

/-- What `reasm_unit_mut_local` gives for slot `idx`: the slot, the unit `u` and its
write-back `back`, by name. -/
structure UnitMutLocalPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8) (hvl : idx.val < ss.val.length)
    (u : Slice U8) (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  slot : let sl := ss.val[idx.val]'hvl
         reasm.Reassembly.slot mem r idx = ok sl
  unit_mut : reasm.Reassembly.unit_mut mem r idx = ok (u, back)
  unit_val : let sl := ss.val[idx.val]'hvl
             u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val sl.total.val
  unit_length : let sl := ss.val[idx.val]'hvl
                u.length = sl.head.val + sl.total.val
  write_back : ∀ (u' : Slice U8), u'.length = u.length →
                 let r' := back u'
                 UnitWriteBack mem r idx r' u'

/-- Local `slot` / `unit_mut` / write-back `unit` spec for a single slot `idx` with known `total`,
requiring only `SliceLawful` on `memory` and local arena bounds (no full `ReasmWf`). -/
theorem reasm_unit_mut_local
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (idx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hdm_le : r.data_max.val ≤ 65472)
    (hdm_mod : r.data_max.val % 8 = 0)
    (hidx : idx.val < r.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hcnt_le : r.count.val ≤ ss.length)
    (hblen : r.count.val * (128 + r.data_max.val + r.data_max.val / 8) ≤ bs.length)
    (hvl : idx.val < ss.val.length)
    (hhd_le : (ss.val[idx.val]'hvl).head.val ≤ 128)
    (htot_ne : (ss.val[idx.val]'hvl).total ≠ reasm.UNKNOWN)
    (htot_le : (ss.val[idx.val]'hvl).total.val ≤ r.data_max.val) :
    ∃ (u : Slice U8) (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      UnitMutLocalPost mem r idx ss bs hvl u back := by
  let sl := ss.val[idx.val]'hvl
  have hhd_sl : sl.head.val ≤ 128 := hhd_le
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  have htot_le_sl : sl.total.val ≤ r.data_max.val := htot_le
  have hidx_sl : idx.val < ss.length := by simpa [Slice.length] using hvl
  obtain ⟨sl0, hsl, hslv⟩ := ok_of_spec (Slice.index_usize_spec ss idx hidx_sl)
  have hsl_eq : sl0 = sl := hslv
  subst hsl_eq
  have hslot_ok : reasm.Reassembly.slot mem r idx = ok sl := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hsl]
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_eq : slotBytesNat r.data_max.val = 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBytesNat; rw [hceil_dm]
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length := by
    rw [hsb_eq]; exact Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase; rw [Nat.add_mul, Nat.one_mul, hsb_eq]; omega
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hdm_le (by unfold slotBase at hmul_eq; omega)
  obtain ⟨bm0, backB, hlawB⟩ := hRe.fields_at r.memory
  have hbm0 := hlawB.ref_eq; have hmutB := hlawB.mut_eq; have hrefB := hlawB.back_ref
  rw [hbs, Result.ok.injEq] at hbm0; subst hbm0
  have head_v : reasm.HEAD.val = 128 := by simp [reasm.HEAD]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := bi) (y := reasm.HEAD) (by rw [hbiv, head_v]; omega))
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (Usize.sub_spec (x := i) (y := sl.head) (by rw [hiv, hbiv, head_v]; omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := sl.total) (by rw [hiv, hbiv, head_v]; omega))
  have hlenU_ok : (if sl.total = reasm.UNKNOWN then ok sl.reach else ok sl.total) = ok sl.total := by
    simp only [htot_sl, ↓reduceIte]
  obtain ⟨u, idxBackB, hidxB, hwinB⟩ := slice_range_mut_ok bs { start := i1, «end» := i2 }
    (by show i1.val ≤ i2.val; scalar_tac) (by show i2.val ≤ bs.length; rw [hi2v, hiv, hbiv, head_v]; omega)
  have huv := hwinB.val_eq; have hul := hwinB.length_eq; have hidxBackB := hwinB.back_eq
  have hi1v' : i1.val = slotBase r.data_max.val idx.val + 128 - sl.head.val := by
    rw [hi1v, hiv, hbiv, head_v]
  have hi2v' : i2.val = slotBase r.data_max.val idx.val + 128 + sl.total.val := by
    rw [hi2v, hiv, hbiv, head_v]
  have hul' : u.length = sl.head.val + sl.total.val := by rw [hul, hi2v', hi1v']; omega
  let back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb :=
    fun s3 => { r with memory := backB (idxBackB s3) }
  refine ⟨u, back, {
    slot := hslot_ok
    unit_mut := ?_
    unit_val := ?_
    unit_length := hul'
    write_back := ?_ }⟩
  · unfold reasm.Reassembly.unit_mut
    rw [hss, bind_ok, hsl, bind_ok, hbi, bind_ok, hlenU_ok, bind_ok, hmutB, bind_ok]
    show (Std.bind (bi + reasm.HEAD) _) = _
    rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hidxB, bind_ok]
    rfl
  · unfold slotUnitBytes; rw [huv, hi1v', hi2v']
  · intro u' hu'len
    let bs' := idxBackB u'
    have hbs'_eq : bs'.val = bs.val.setSlice! i1.val u'.val := hidxBackB u'
    have hbs'_len : bs'.length = bs.length := by
      simp only [Slice.length, hbs'_eq, List.length_setSlice!]
    have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
      hrefB bs' hbs'_len
    obtain ⟨uRes, hidxR0, huRes_val, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := i1, «end» := i2 } bs' (by scalar_tac) (by rw [hbs'_len, hi2v, hiv, hbiv, head_v]; omega))
    have hidxR : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bs' { start := i1, «end» := i2 } = ok uRes := by
      rw [Slice.index_SliceIndexRangeUsizeSliceInst]; exact hidxR0
    have hunit_eq : reasm.Reassembly.unit mem (back u') idx = ok u' := by
      have hbi' : reasm.Reassembly.base mem (back u') idx = ok bi := hbi
      have hrun_u : reasm.Reassembly.unit mem (back u') idx = ok uRes := by
        unfold reasm.Reassembly.unit
        dsimp only [back]
        rw [hss, bind_ok, hsl, bind_ok, hbi', bind_ok]
        show (Std.bind (bi + reasm.HEAD) _) = _
        rw [hi, bind_ok, hi1, bind_ok, hlenU_ok, bind_ok, hbs'_ref, bind_ok]
        simp only [bind_ok, hi2, hidxR]
      rw [hrun_u]; congr 1; apply Aeneas.Std.Slice.ext
      rw [huRes_val]
      have hbs'_vlen : bs'.val.length = bs.length := hbs'_len
      apply List.ext_getElem
      · dsimp only; rw [List.slice_length]; show min (bs'.val.length - _) (_ - _) = u'.length
        rw [hu'len, hul', hi2v', hi1v']; omega
      · intro k hk1 hk2
        dsimp only at hk1 ⊢
        have h1_le : i2.val ≤ bs'.val.length := by rw [hbs'_vlen, hi2v']; omega
        have hk_len : i1.val + k < i2.val := by
          have : k < u'.length := hk2
          rw [hu'len, hul'] at this; rw [hi2v', hi1v']; omega
        have hget := List.getElem?_slice i1.val i2.val k bs'.val ⟨h1_le, hk_len⟩
        rw [hbs'_eq] at hget
        have hmid : i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.val.length ∧ i1.val + k < bs.val.length := by
          show i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.length ∧ i1.val + k < bs.length
          rw [hi1v', hu'len, hul'] at *; omega
        rw [List.setSlice!_getElem?_middle bs.val u'.val i1.val _ hmid,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk2] at hget
        rw [← hbs'_eq] at hget
        rw [List.getElem?_eq_getElem hk1] at hget
        exact Option.some.inj hget
    exact {
      slots_eq := rfl
      count_eq := rfl
      data_max_eq := rfl
      holding_eq := rfl
      unit_eq := hunit_eq }

theorem ipv4_reassembled_header_eq (hdr body : Bytes) (code : Nat)
    (first d : Ipv4Datagram)
    (h20 : 20 ≤ hdr.length) (h60 : hdr.length ≤ 60)
    (hmax : hdr.length + body.length ≤ 65535)
    (hcode : code < 4)
    (hihl : v4Ihl hdr * 4 = hdr.length)
    (hfirst_m : ipv4Meaning (hdr ++ first.payload) = some first)
    (hfull_m : ipv4Meaning (reassembledEcn4 hdr body.length code ++ body) = some d) :
    d.header.tos.toNat % 4 = code ∧
    d.header.tos.toNat / 4 = first.header.tos.toNat / 4 ∧
    d.header = { first.header with
      mf := false, fragmentOffset := 0, tos := d.header.tos,
      totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + body.length),
      checksum := d.header.checksum } ∧
    d.payload = body := by
  let raw := (((hdr.set 2 (UInt8.ofNat ((hdr.length + body.length) / 256))).set 3
      (UInt8.ofNat (hdr.length + body.length))).set 6 (UInt8.ofNat (byteAt hdr 6 / 64 * 64))).set 7 0
  let raw1 := raw.set 1 (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + code))
  have hre_eq : reassembledEcn4 hdr body.length code = withChecksum raw1 10 := by
    unfold reassembledEcn4 reassembled4
    change withChecksum ((withChecksum raw 10).set 1 (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + code))) 10 = _
    exact withChecksum_set1 raw _ (by simp [raw]; omega)
  have hraw1_len : raw1.length = hdr.length := by simp [raw1, raw]
  have hwc_len : (withChecksum raw1 10).length = hdr.length := by
    unfold withChecksum overwrite
    have hnl : (natBytes 2 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])))).length = 2 := rfl
    simp [hraw1_len, hnl]; omega
  have hre_len : (reassembledEcn4 hdr body.length code).length = hdr.length := by rw [hre_eq, hwc_len]
  have hov_get : ∀ (l x : Bytes) (off i : Nat), off + x.length ≤ l.length →
      (i < off ∨ off + x.length ≤ i) → (overwrite l off x)[i]? = l[i]? := by
    intro l x off i hfit hor
    unfold overwrite
    rcases hor with hlt | hge
    · rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega),
          List.getElem?_take_of_lt hlt]
    · have hplen : (l.take off ++ x).length = off + x.length := by simp; omega
      rw [List.getElem?_append_right (by omega), hplen, List.getElem?_drop,
          Nat.add_sub_cancel' hge]
  have hwc_get : ∀ i, i < hdr.length → i ≠ 10 → i ≠ 11 →
      byteAt (withChecksum raw1 10) i = byteAt raw1 i := by
    intro i hi h10 h11
    have hor : i < 10 ∨ 10 + 2 ≤ i := by omega
    have hnl : (natBytes 2 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])))).length = 2 := rfl
    have hov0_len : (overwrite raw1 10 [0, 0]).length = hdr.length := by
      unfold overwrite; simp [hraw1_len]; omega
    unfold withChecksum byteAt
    dsimp only
    rw [hov_get _ _ 10 i (by rw [hnl, hov0_len]; omega) (by rw [hnl]; exact hor),
        hov_get _ _ 10 i (by simp [hraw1_len]; omega) (by simpa using hor)]
  have hba_lt256 : ∀ (l : Bytes) (i : Nat), byteAt l i < 256 := by
    intro l i; unfold byteAt
    cases h : l[i]? with
    | none => simp
    | some b => simp; exact UInt8.toNat_lt b
  have hba_re : ∀ i, i < hdr.length →
      i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 11 →
      byteAt (reassembledEcn4 hdr body.length code ++ body) i = byteAt (hdr ++ first.payload) i := by
    intro i hi h1 h2 h3 h6 h7 h10 h11
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; exact hi),
        List.getElem?_append_left hi]
    change byteAt (reassembledEcn4 hdr body.length code) i = byteAt hdr i
    rw [hre_eq, hwc_get i hi h10 h11]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h7.symm, List.getElem?_set_ne h6.symm,
        List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm]
  have hba_re1 : byteAt (reassembledEcn4 hdr body.length code ++ body) 1 =
      byteAt hdr 1 / 4 * 4 + code := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 1 = _
    rw [hre_eq, hwc_get 1 (by omega) (by decide) (by decide)]
    unfold byteAt raw1
    rw [List.getElem?_set_self (by simp [raw]; omega)]
    have hlt256 := hba_lt256 hdr 1
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hba_re2 : byteAt (reassembledEcn4 hdr body.length code ++ body) 2 =
      (hdr.length + body.length) / 256 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 2 = _
    rw [hre_eq, hwc_get 2 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_self (by omega)]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hba_re3 : byteAt (reassembledEcn4 hdr body.length code ++ body) 3 =
      (hdr.length + body.length) % 256 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 3 = _
    rw [hre_eq, hwc_get 3 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; omega)]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
  have hba_re6 : byteAt (reassembledEcn4 hdr body.length code ++ body) 6 =
      byteAt hdr 6 / 64 * 64 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 6 = _
    rw [hre_eq, hwc_get 6 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; omega)]
    have hlt256 := hba_lt256 hdr 6
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hba_re7 : byteAt (reassembledEcn4 hdr body.length code ++ body) 7 = 0 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 7 = _
    rw [hre_eq, hwc_get 7 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by simp; omega)]
    rfl
  have hba_first : ∀ i, i < hdr.length → byteAt (hdr ++ first.payload) i = byteAt hdr i := by
    intro i hi; unfold byteAt; rw [List.getElem?_append_left hi]
  have hslice_opts : slice (reassembledEcn4 hdr body.length code ++ body) 20 (hdr.length - 20) =
      slice (hdr ++ first.payload) 20 (hdr.length - 20) := by
    apply List.ext_getElem
    · simp only [slice, List.length_take, List.length_drop, List.length_append, hre_len]; omega
    · intro i hi1 hi2
      have hi_lt : i < hdr.length - 20 := by
        simp only [slice, List.length_take, List.length_drop, List.length_append, hre_len] at hi1; omega
      have hba := hba_re (20 + i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [slice, List.getElem_take, List.getElem_drop]
      unfold byteAt at hba
      rw [List.getElem?_eq_getElem (by simp [hre_len]; omega),
          List.getElem?_eq_getElem (by simp; omega)] at hba
      simp only [Option.map_some, Option.getD_some] at hba
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hba)
  set full := reassembledEcn4 hdr body.length code ++ body
  have hihl_full : v4Ihl full = v4Ihl hdr := by
    unfold v4Ihl; rw [hba_re 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hba_first 0 (by omega)]
  have hihl_first : v4Ihl (hdr ++ first.payload) = v4Ihl hdr := by
    unfold v4Ihl; rw [hba_first 0 (by omega)]
  have htl_full : v4TotalLength full = hdr.length + body.length := by
    unfold v4TotalLength be16 beNat
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [hba_re2, hba_re3]; omega
  unfold ipv4Meaning at hfirst_m hfull_m
  dsimp only at hfirst_m hfull_m
  split at hfirst_m; swap; · cases hfirst_m
  split at hfull_m; swap; · cases hfull_m
  rename_i hc_f hc_d
  have hhl_f : v4HeaderLen (hdr ++ first.payload) = hdr.length := by
    unfold v4HeaderLen; rw [hihl_first]; exact hihl
  have hhl_d : v4HeaderLen full = hdr.length := by
    unfold v4HeaderLen; rw [hihl_full]; exact hihl
  rw [hhl_f] at hfirst_m
  rw [hhl_d, hslice_opts] at hfull_m
  cases hopt : interpretAll (frameIpv4Options 20 (slice (hdr ++ first.payload) 20 (hdr.length - 20))).items false true with
  | error _ => rw [hopt] at hfirst_m; cases hfirst_m
  | ok opts =>
    rw [hopt] at hfirst_m hfull_m
    simp only [Option.some.injEq] at hfirst_m hfull_m
    have hfirst_hdr : first.header =
        { ihl := BitVec.ofNat 4 (v4Ihl (hdr ++ first.payload)), tos := BitVec.ofNat 8 (v4Tos (hdr ++ first.payload)),
          totalLength := BitVec.ofNat 16 (v4TotalLength (hdr ++ first.payload)),
          identification := BitVec.ofNat 16 (v4Identification (hdr ++ first.payload)),
          reservedFlag := v4ReservedFlag (hdr ++ first.payload), df := v4DF (hdr ++ first.payload),
          mf := v4MF (hdr ++ first.payload), fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset (hdr ++ first.payload)),
          ttl := BitVec.ofNat 8 (v4Ttl (hdr ++ first.payload)), protocol := BitVec.ofNat 8 (v4Protocol (hdr ++ first.payload)),
          checksum := BitVec.ofNat 16 (v4Checksum (hdr ++ first.payload)),
          src := BitVec.ofNat 32 (v4Src (hdr ++ first.payload)), dst := BitVec.ofNat 32 (v4Dst (hdr ++ first.payload)),
          options := opts.map Prod.snd } := (congrArg Ipv4Datagram.header hfirst_m).symm
    subst hfull_m
    have hihl_nat : (BitVec.ofNat 4 (v4Ihl (hdr ++ first.payload))).toNat * 4 = hdr.length := by
      rw [BitVec.toNat_ofNat, hihl_first, Nat.mod_eq_of_lt (by unfold v4Ihl; omega)]; exact hihl
    have htos_d : (BitVec.ofNat 8 (v4Tos full)).toNat = byteAt hdr 1 / 4 * 4 + code := by
      unfold v4Tos; rw [hba_re1, BitVec.toNat_ofNat]
      have hlt256 := hba_lt256 hdr 1
      exact Nat.mod_eq_of_lt (by omega)
    have htos_f : (BitVec.ofNat 8 (v4Tos (hdr ++ first.payload))).toNat = byteAt hdr 1 := by
      unfold v4Tos; rw [hba_first 1 (by omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hba_lt256 hdr 1)
    have h_id : v4Identification full = v4Identification (hdr ++ first.payload) := by
      unfold v4Identification be16 beNat
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_res : v4ReservedFlag full = v4ReservedFlag (hdr ++ first.payload) := by
      unfold v4ReservedFlag; rw [hba_re6, hba_first 6 (by omega)]
      have : (byteAt hdr 6 / 64 * 64) / 128 % 2 = byteAt hdr 6 / 128 % 2 := by omega
      rw [this]
    have h_df : v4DF full = v4DF (hdr ++ first.payload) := by
      unfold v4DF; rw [hba_re6, hba_first 6 (by omega)]
      have : (byteAt hdr 6 / 64 * 64) / 64 = byteAt hdr 6 / 64 := by omega
      rw [this]
    have h_mf : v4MF full = false := by
      unfold v4MF; rw [hba_re6]; simp; omega
    have h_fo : BitVec.ofNat 13 (v4FragmentOffset full) = 0 := by
      unfold v4FragmentOffset be16 beNat
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re6, hba_re7]
      have : (byteAt hdr 6 / 64 * 64 * 256 + 0) % 8192 = 0 := by omega
      rw [this]; rfl
    have h_ttl : v4Ttl full = v4Ttl (hdr ++ first.payload) := by
      unfold v4Ttl
      rw [hba_re 8 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_pr : v4Protocol full = v4Protocol (hdr ++ first.payload) := by
      unfold v4Protocol
      rw [hba_re 9 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_src : v4Src full = v4Src (hdr ++ first.payload) := by
      unfold v4Src be32 beNat
      rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re 12 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 13 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 15 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_dst : v4Dst full = v4Dst (hdr ++ first.payload) := by
      unfold v4Dst be32 beNat
      rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re 16 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 17 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 18 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 19 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hfirst_hdr]; dsimp only
    refine ⟨by rw [htos_d]; omega, by rw [htos_d, htos_f]; omega, ?_, ?_⟩
    · rw [hihl_full, ← hihl_first, htl_full, hihl_nat, h_id, h_res, h_df, h_mf, h_fo, h_ttl, h_pr, h_src, h_dst]
    · show slice full hdr.length (v4TotalLength full - hdr.length) = body
      rw [htl_full, Nat.add_sub_cancel_left]
      unfold slice full
      rw [← hre_len, List.drop_left, List.take_length]

end IpLayerV4
