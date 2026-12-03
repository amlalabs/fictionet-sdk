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
        inactiveEmpty := fun h => nomatch h
        headBound := fun _ => hswf.headBound hnf
        zeroBound := fun _ => hswf.zeroBound hnf
        tailClean := fun _ => hswf.tailClean hnf
        keyCanon := fun _ => hswf.keyCanon hnf
        totalBound := fun _ => hswf.totalBound hnf }
    · exact ⟨fun h => nomatch h, fun h => absurd ((hm.heldIff idx.val hidx (by omega)).mpr h) hnh⟩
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
      refine ⟨hl, fun _ => ⟨fun _ => ⟨?_, hv⟩, fun h => nomatch h⟩⟩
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
        rw [if_pos hbad]
        rfl
      · intro ss1 ss1' h1 h1'
        obtain ⟨rfl, hv, hl⟩ := hfin_same ss1 ss1' h1 h1'
        refine ⟨hl, fun _ => ⟨fun h => nomatch h, fun _ => ⟨?_, fun _ => hv, fun h => nomatch h⟩⟩⟩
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
          rw [if_neg hbad, if_pos hreach]
          rfl
        · intro ss1 ss1' h1 h1'
          obtain ⟨rfl, hv, hl⟩ := hfin_same ss1 ss1' h1 h1'
          refine ⟨hl, fun _ => ⟨fun h => nomatch h, fun _ => ⟨?_, fun _ => hv, fun h => nomatch h⟩⟩⟩
          have : endPos.val < sl.reach.val := hreach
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
          rw [if_neg hbad, if_neg hreach]
          rfl
        · intro ss1 ss1' h1 h1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hss', Result.ok.injEq] at h1'; subst h1'
          refine ⟨by simp only [Slice.length, hss'v, List.length_set], fun _ =>
            ⟨fun h => nomatch h, fun _ => ⟨⟨fun _ => ⟨hok1, hrle⟩, fun _ => rfl⟩, fun h => nomatch h,
              fun _ => ⟨hss'v, hend_ne⟩⟩⟩⟩

end IpLayerReassemble
