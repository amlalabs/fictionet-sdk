import IpLayerReassembleFrame
import IpLayerReassembleSlots

/-! # Reassembly: `abandon`, `ends` and `mark_ecn`

Steps that change one slot's fields and no octet of the arena. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The slot `idx` of `ss` and the step that writes a slot there. -/
theorem slot_mut_ok {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (hwf : ReasmWf mem r)
    {ss : Slice reasm.Slot} (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (idx : Usize) (hidx : idx.val < ss.length) :
    ∃ (back : Slice reasm.Slot → Sl),
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots = ok (ss, back) ∧
      Slice.index_mut_usize ss idx = ok (ss.val[idx.val]'hidx, Slice.set ss idx) ∧
      ∀ sl' : reasm.Slot, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (back (ss.set idx sl')) =
        ok (ss.set idx sl') ∧ (ss.set idx sl').val = ss.val.set idx.val sl' := by
  obtain ⟨back, hmut, hback⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, ib, hib, hslv, hibv⟩ := slice_index_mut_ok ss idx hidx
  subst hslv hibv
  refine ⟨back, hmut, hib, fun sl' => ⟨hback _ ?_, Slice.set_val_eq ss idx sl'⟩⟩
  simp only [Slice.length, Slice.set_val_eq, List.length_set]

theorem reasm_abandon_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r', reasm.Reassembly.abandon mem r idx = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with phase := .Abandoned } := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hwf.memSlices
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  obtain ⟨back, hmut, hix, hset⟩ := slot_mut_ok hwf hss idx hidx_vl
  let sl := ss.val[idx.val]'hidx_vl
  have hsact : sl.phase.isActive = true := hact ss hss hidx_vl
  have hnf : sl.phase ≠ .Free := by intro h; rw [h] at hsact; cases hsact
  have hnh : sl.phase ≠ .Held := by intro h; rw [h] at hsact; cases hsact
  let sl' : reasm.Slot := { sl with phase := .Abandoned }
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { r with slots := back (ss.set idx sl') }
  obtain ⟨hss', hss'v⟩ := hset sl'
  have hswf : SlotWf r.data_max.val bs r.pages.val sl := hm.slots idx.val hidx
  refine ⟨r', ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.abandon
    simp only [hmut, bind_ok, uncurry_apply_pair, hix]
    rfl
  · refine ReasmWf.setSlot hwf rfl rfl rfl rfl rfl rfl rfl ss (ss.set idx sl') hss hss' idx.val hidx sl'
      hss'v (fun bs1 hbs1 => ?_) ?_ ?_ (fun _ => rfl)
    · rw [hbs, Result.ok.injEq] at hbs1; subst hbs1
      exact { hswf with
        inactiveEmpty := fun h => (nomatch h)
        headBound := fun _ => hswf.headBound hnf
        zeroBound := fun _ => hswf.zeroBound hnf
        tailClean := fun _ => hswf.tailClean hnf
        keyCanon := fun _ => hswf.keyCanon hnf
        totalBound := fun _ => hswf.totalBound hnf }
    · exact ⟨fun h => (nomatch h), fun h => absurd ((hm.heldIff idx.val hidx (by omega)).mpr h) hnh⟩
    · intro _ j hj hjl hne hactj
      exact hm.keysDistinct j idx.val hj hidx hne hactj hsact
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hss', Result.ok.injEq] at h1'; subst h1'
    refine ⟨by simp only [Slice.length, hss'v, List.length_set], fun _ => hss'v⟩

/-- `ReasmWf` after writing slot `idx` back unchanged, or with a field that `SlotWf`,
the held slot and the keys do not read changed. -/
theorem ReasmWf.setLike {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (hwf : ReasmWf mem r)
    (t : Sl) (ss ss' : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hss'r : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref t = ok ss')
    (idx : Nat) (hidx : idx < r.count.val) (hidx_vl : idx < ss.val.length) (sl' : reasm.Slot)
    (hss' : ss'.val = ss.val.set idx sl')
    (hwfidx : ∀ bs, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      SlotWf r.data_max.val bs r.pages.val (ss.val[idx]'hidx_vl) →
      SlotWf r.data_max.val bs r.pages.val sl')
    (hphase : sl'.phase = (ss.val[idx]'hidx_vl).phase) (hkey : sl'.key = (ss.val[idx]'hidx_vl).key)
    (hpages : sl'.pages = (ss.val[idx]'hidx_vl).pages) :
    ReasmWf mem { r with slots := t } := by
  obtain ⟨ss0, bs0, hss0, hbs0, hm⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  refine ReasmWf.setSlot hwf rfl rfl rfl rfl rfl rfl rfl ss ss' hss hss'r idx hidx sl' hss'
    (fun bs1 hbs1 => ?_) ?_ ?_ (fun _ => hpages)
  · rw [hbs0, Result.ok.injEq] at hbs1; subst hbs1
    exact hwfidx bs0 hbs0 (hm.slots idx hidx)
  · rw [hphase]; exact hm.heldIff idx hidx (by omega)
  · intro ha j hj hjl hne hactj
    rw [hkey]; rw [hphase] at ha
    exact hm.keysDistinct j idx hj hidx hne hactj ha

theorem reasm_ends_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx endPos : Usize) (more : Bool)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hend : endPos.val ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.ends mem r idx endPos more = ok (okFlag, r') ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          let sl := ss.val[idx.val]'h
          (more = true →
            (okFlag = true ↔ sl.total = reasm.UNKNOWN ∨ endPos.val ≤ sl.total.val) ∧
            ss'.val = ss.val) ∧
          (more = false →
            (okFlag = true ↔ (sl.total = reasm.UNKNOWN ∨ sl.total = endPos) ∧ sl.reach.val ≤ endPos.val) ∧
            (okFlag = false → ss'.val = ss.val) ∧
            (okFlag = true → ss'.val = ss.val.set idx.val { sl with total := endPos } ∧
              endPos ≠ reasm.UNKNOWN)) := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hwf.memSlices
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  obtain ⟨back, hmut, hix, hset⟩ := slot_mut_ok hwf hss idx hidx_vl
  let sl := ss.val[idx.val]'hidx_vl
  have hg : sl.phase = .Gathering := hgath ss hss hidx_vl
  have hnf : sl.phase ≠ .Free := by rw [hg]; intro h; cases h
  have hum := usize_max_ge
  have hend_ne : endPos ≠ reasm.UNKNOWN := by
    intro h
    have : endPos.val = Usize.max := by rw [h, unknown_val]
    have := hwf.dataMaxBound
    omega
  have hsame : (ss.set idx sl).val = ss.val := by
    rw [Slice.set_val_eq]; exact List.set_getElem_self _
  obtain ⟨hss_same, _⟩ := hset sl
  have hwf_same : ReasmWf mem { r with slots := back (ss.set idx sl) } :=
    ReasmWf.setLike hwf _ ss (ss.set idx sl) hss hss_same idx.val hidx hidx_vl sl
      (by rw [hsame]; exact (List.set_getElem_self _).symm) (fun _ _ h => h) rfl rfl rfl
  have hfin_same : ∀ ss1 ss1', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss1 →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (back (ss.set idx sl)) = ok ss1' →
      ss1 = ss ∧ ss1'.val = ss.val ∧ ss1'.length = ss.length := by
    intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1
    rw [hss_same, Result.ok.injEq] at h1'
    subst h1 h1'
    exact ⟨rfl, hsame, by simp only [Slice.length, hsame]⟩
  cases more with
  | true =>
    refine ⟨(sl.total = reasm.UNKNOWN) || (endPos <= sl.total), { r with slots := back (ss.set idx sl) },
      ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · unfold reasm.Reassembly.ends
      simp only [hmut, bind_ok, uncurry_apply_pair, hix, ↓reduceIte]
      rfl
    · intro ss1 ss1' h1 h1'
      obtain ⟨rfl, hv, hl⟩ := hfin_same ss1 ss1' h1 h1'
      refine ⟨hl, fun _ => ⟨fun _ => ⟨?_, hv⟩, fun h => (nomatch h)⟩⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by scalar_tac)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by scalar_tac)
  | false =>
    by_cases hbad : (sl.total != reasm.UNKNOWN && sl.total != endPos) = true
    · refine ⟨false, { r with slots := back (ss.set idx sl) }, ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · unfold reasm.Reassembly.ends
        simp only [hmut, bind_ok, uncurry_apply_pair, hix, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · rename_i h; exact absurd hbad h
      · intro ss1 ss1' h1 h1'
        obtain ⟨rfl, hv, hl⟩ := hfin_same ss1 ss1' h1 h1'
        refine ⟨hl, fun _ => ⟨fun h => (nomatch h), fun _ => ⟨?_, fun _ => hv, fun h => (nomatch h)⟩⟩⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbad
        simp only [Bool.false_eq_true, false_iff, not_and]
        rintro (h | h) <;> [exact absurd h hbad.1; exact absurd h hbad.2]
    · have hok1 : sl.total = reasm.UNKNOWN ∨ sl.total = endPos := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at hbad
        by_cases h : sl.total = reasm.UNKNOWN
        · exact Or.inl h
        · exact Or.inr (hbad h)
      by_cases hreach : sl.reach > endPos
      · refine ⟨false, { r with slots := back (ss.set idx sl) }, ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · unfold reasm.Reassembly.ends
          simp only [hmut, bind_ok, uncurry_apply_pair, hix, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i h; exact absurd h hbad
          · rfl
        · have hlt : endPos.val < (ss.val[idx.val]'hidx_vl).reach.val := hreach
          intro ss1 ss1' h1 h1'
          obtain ⟨rfl, hv, hl⟩ := hfin_same ss1 ss1' h1 h1'
          refine ⟨hl, fun _ => ⟨fun h => (nomatch h), fun _ => ⟨?_, fun _ => hv, fun h => (nomatch h)⟩⟩⟩
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _; omega
      · have hrle : sl.reach.val ≤ endPos.val := by have : ¬ (endPos.val < sl.reach.val) := hreach; omega
        let sl' : reasm.Slot := { sl with total := endPos }
        obtain ⟨hss', hss'v⟩ := hset sl'
        have hwf' : ReasmWf mem { r with slots := back (ss.set idx sl') } :=
          ReasmWf.setLike hwf _ ss (ss.set idx sl') hss hss' idx.val hidx hidx_vl sl' hss'v
            (fun _ _ h => { h with totalBound := fun _ => Or.inr ⟨hrle, hend⟩ }) rfl rfl rfl
        refine ⟨true, { r with slots := back (ss.set idx sl') }, ?_, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
        · unfold reasm.Reassembly.ends
          simp only [hmut, bind_ok, uncurry_apply_pair, hix, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i h; exact absurd h hbad
          · rfl
        · intro ss1 ss1' h1 h1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hss', Result.ok.injEq] at h1'; subst h1'
          refine ⟨by simp only [Slice.length, hss'v, List.length_set], fun _ =>
            ⟨fun h => (nomatch h), fun _ => ⟨⟨fun _ => ⟨hok1, hrle⟩, fun _ => rfl⟩, fun h => (nomatch h),
              fun _ => ⟨hss'v, hend_ne⟩⟩⟩⟩

theorem reasm_mark_ecn_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize) (code : U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∃ (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.mark_ecn mem r idx code = ok (okFlag, r') ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          ∃ ecn' : U8,
            ecn'.val = (ss.val[idx.val]'h).ecn.val ||| 2 ^ (code.val % 4) ∧
            ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with ecn := ecn' } ∧
            (okFlag = true ↔ (ecn'.val &&& 9) ≠ 9) := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hwf.memSlices
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  obtain ⟨back, hmut, hix, hset⟩ := slot_mut_ok hwf hss idx hidx_vl
  let sl := ss.val[idx.val]'hidx_vl
  let i : U8 := code &&& 3#u8
  have hiv : i.val = code.val % 4 := by
    simp only [i, UScalar.val_and]
    have : (3#u8).val = 2 ^ 2 - 1 := by scalar_tac
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hilt : i.val < 8 := by rw [hiv]; omega
  obtain ⟨i1, hi1, hi1v, _⟩ := Library.ok_of_spec (U8.ShiftLeft_spec 1#u8 i hilt)
  have hi1_eq : i1.val = 2 ^ (code.val % 4) := by
    have hpow : (1#u8).val <<< i.val = 2 ^ (code.val % 4) := by
      rw [hiv, show (1#u8).val = 1 by scalar_tac, Nat.shiftLeft_eq, Nat.one_mul]
    have hlt256 : 2 ^ (code.val % 4) < U8.size := by
      have hm4 : code.val % 4 < 4 := Nat.mod_lt _ (by decide)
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
  let sl' : reasm.Slot := { sl with ecn := i2 }
  obtain ⟨hss', hss'v⟩ := hset sl'
  have hwf' : ReasmWf mem { r with slots := back (ss.set idx sl') } :=
    ReasmWf.setLike hwf _ ss (ss.set idx sl') hss hss' idx.val hidx hidx_vl sl' hss'v
      (fun _ _ h => { h with }) rfl rfl rfl
  refine ⟨i3 != 9#u8, { r with slots := back (ss.set idx sl') }, ?_, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.mark_ecn
    simp only [hmut, bind_ok, uncurry_apply_pair, hix, lift]
    rw [show (1#u8 <<< (code &&& 3#u8)) = ok i1 from hi1, bind_ok]
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hss', Result.ok.injEq] at h1'; subst h1'
    refine ⟨by simp only [Slice.length, hss'v, List.length_set], fun _ => ⟨i2, hi2v, hss'v, ?_⟩⟩
    rw [bne_iff_ne]
    constructor
    · intro hne heqv
      exact hne (UScalar.eq_of_val_eq (by rw [hi3v, heqv]; scalar_tac))
    · intro hne heq
      exact hne (by rw [← hi3v, heq]; scalar_tac)

/-- `keep_headers`: the slot keeps `headers` against the end of its `headers` array. -/
theorem reasm_keep_headers_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx : Usize) (headers : Slice U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hhdr_le : headers.length ≤ 128)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ r', reasm.Reassembly.keep_headers mem r idx headers = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length), ∃ hd : Std.Array U8 128#usize,
          ss'.val = ss.val.set idx.val
            { ss.val[idx.val]'h with head := Slice.len headers, headers := hd } ∧
          headBytes { ss.val[idx.val]'h with head := Slice.len headers, headers := hd } =
            headers.val := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hwf.memSlices
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  obtain ⟨back, hmut, hix, hset⟩ := slot_mut_ok hwf hss idx hidx_vl
  let sl := ss.val[idx.val]'hidx_vl
  have hg : sl.phase = .Gathering := hgath ss hss hidx_vl
  have hnf : sl.phase ≠ .Free := by rw [hg]; intro h; cases h
  have hlenv : (Slice.len headers).val = headers.length := rfl
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok reasm.HEAD (Slice.len headers) (by rw [head_val, hlenv]; omega)
  rw [head_val, hlenv] at hi1v
  have hhl : headers.val.length ≤ 128 := hhdr_le
  have hi1v' : i1.val = 128 - headers.val.length := hi1v
  obtain ⟨⟨s1, hb⟩, hixh, hs1v, hs1l, hbv⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeFromUsizeSlice sl.headers { start := i1 } (by
      have h128 : (128#usize).val = 128 := rfl
      show i1.val ≤ (128#usize).val
      omega))
  have hs1l' : s1.val.length = 128 - i1.val := hs1l
  have hcopy := slice_copy_u8_ok s1 headers (by
    show s1.val.length = headers.val.length; rw [hs1l']; omega)
  let hd := hb headers
  have hdv : hd.val = sl.headers.val.setSlice! (128 - headers.length) headers.val := by
    rw [hbv headers]; dsimp only at hi1v ⊢; rw [hi1v]
  let sl' : reasm.Slot := { sl with head := Slice.len headers, headers := hd }
  obtain ⟨hss', hss'v⟩ := hset sl'
  have hhd : headBytes sl' = headers.val := by
    unfold headBytes
    show hd.val.drop (128 - headers.length) = headers.val
    rw [hdv]
    have hl : sl.headers.val.length = 128 := by simp
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_setSlice!, hl]; omega
    · intro k h1 h2
      rw [List.getElem_drop, List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by
        simp only [List.length_drop, List.length_setSlice!, hl] at h1; omega, by
        simp only [List.length_drop, List.length_setSlice!, hl] at h1; omega⟩]
      congr 1; omega
  have hwf' : ReasmWf mem { r with slots := back (ss.set idx sl') } :=
    ReasmWf.setLike hwf _ ss (ss.set idx sl') hss hss' idx.val hidx hidx_vl sl' hss'v
      (fun _ _ h => { h with headBound := fun _ => by show headers.length ≤ 128; exact hhdr_le })
      rfl rfl rfl
  refine ⟨{ r with slots := back (ss.set idx sl') }, ?_, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.keep_headers
    simp only [hmut, bind_ok, uncurry_apply_pair, hix, hi1]
    rw [hixh]
    simp only [bind_ok, uncurry_apply_pair, hcopy]
    rfl
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hss', Result.ok.injEq] at h1'; subst h1'
    exact ⟨by simp only [Slice.length, hss'v, List.length_set], fun _ => ⟨hd, hss'v, hhd⟩⟩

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


theorem reasm_abandon_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly)
        (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let k := keyOf (ss.val[idx.val]'h).key
        (k, q) ∈ qr ∧
        reasm.Reassembly.abandon mem r idx = ok r' ∧
        ReasmInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k)) ++ [(k, { q with abandoned := true })]) ∧
        r'.count = r.count ∧ r'.data_max = r.data_max := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hm0⟩ := hinv.wf.memSlices
  have hcnt : r.count.val ≤ ss0.length := hm0.countLe
  have huniq := hm0.keysDistinct
  have hswfs := hm0.slots
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hidx_act : (ss.val[idx.val]'hidx_vl).phase.isActive = true := hact ss hss hidx_vl
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  obtain ⟨q, hmem_q, hm_q⟩ := hact_qr idx.val hidx hidx_vl hidx_act
  obtain ⟨r', hab, hwf', hcnt', hdm', hhold', hearl', hmem', hss_rel⟩ :=
    reasm_abandon_wf_spec mem r idx hinv.wf hidx hact
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨hss'_len, hss'_set⟩ := hss_rel ss ss' hss hss'
  have hss'_val := hss'_set hidx_vl
  let k := keyOf (ss.val[idx.val]'hidx_vl).key
  let abSl : reasm.Slot := { ss.val[idx.val]'hidx_vl with phase := .Abandoned }
  let qr' := qr.filter (fun e => decide (e.1 ≠ k)) ++ [(k, { q with abandoned := true })]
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
  have hab_match : SlotMatches cfg r.data_max.val bs abSl k { q with abandoned := true } :=
    { keyEq := hm_q.keyEq
      keyCanon := hm_q.keyCanon
      phaseMatch := Or.inr ⟨rfl, rfl⟩
      deadlineEq := hm_q.deadlineEq
      firstEq := hm_q.firstEq
      timeoutEq := hm_q.timeoutEq
      lastWitness := fun h => by cases h
      gathering := fun h => by cases h }
  have hpw' : qr'.Pairwise (fun a b => a.1 ≠ b.1) :=
    pairwise_append_fresh (pairwise_filter hinv.pairwise k) k { q with abandoned := true }
      (fun v' hm => by rw [List.mem_filter] at hm; simp at hm)
  refine ⟨hidx_vl, q, r', hmem_q, hab, ?_, hcnt', hdm'⟩
  refine
    { wf := hwf'
      pairwise := hpw'
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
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
      refine ⟨{ q with abandoned := true }, List.mem_append_right _ List.mem_cons_self, ?_⟩
      rw [hdm']; exact hab_match
    · rw [List.getElem_set_ne (Ne.symm heq)] at hacti ⊢
      have hi0 : i < r.count.val := by rw [← hcnt']; exact hi
      have hilen0 : i < ss.val.length := by show i < ss.length; have : i < ss'.length := hilen; omega
      obtain ⟨qi, hmemi, hmi⟩ := hact_qr i hi0 hilen0 hacti
      have hkne : keyOf (ss.val[i]'hilen0).key ≠ k := by
        intro hkeq
        exact huniq i idx.val hi0 hidx heq hacti hidx_act (keyOf_inj hmi.keyCanon hm_q.keyCanon hkeq)
      refine ⟨qi, List.mem_append_left _ (List.mem_filter.mpr ⟨hmemi, decide_eq_true hkne⟩), ?_⟩
      rw [hdm']; exact hmi
  · intro k' q' hmem'
    rcases List.mem_append.mp hmem' with hfilt | hnew
    · rw [List.mem_filter] at hfilt
      obtain ⟨hmem_qr, hkne⟩ := hfilt
      simp only [decide_eq_true_eq] at hkne
      obtain ⟨i, hicnt, hilen0, hacti, hmi⟩ := hqr_act k' q' hmem_qr
      have hine : i ≠ idx.val := by
        intro heq; subst heq; exact hkne hmi.keyEq
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i, by rw [hcnt']; exact hicnt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hacti
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']; exact hmi
    · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
      obtain ⟨rfl, rfl⟩ := hnew
      have hilen' : idx.val < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨idx.val, by rw [hcnt']; exact hidx, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_self]; rfl
      · simp only [hss'_val, List.getElem_set_self, hdm']; exact hab_match

end IpLayerReassemble
