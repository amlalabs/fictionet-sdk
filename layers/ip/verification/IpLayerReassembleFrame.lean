import IpLayerReassembleInv

/-! # Reassembly: frame lemmas

`ReasmMemSkip` of a step that changes one slot and keeps the arena
(`setSlot`), or keeps the slots and changes the arena only where no slot's
page lies and no free page is counted differently (`ofArena`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

/-- One slot `idx` changed to `sl'`, its pages kept, the arena kept. -/
theorem ReasmMemSkip.setSlot {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {P Q : Nat → reasm.Slot → Prop} {skip : Nat}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {ss ss' : Slice reasm.Slot} {bs : Slice U8} (hm : ReasmMemSkip P skip r ss bs)
    (hcount : r'.count = r.count) (hdm : r'.data_max = r.data_max) (hpg : r'.pages = r.pages)
    (hfp : r'.free_pages = r.free_pages) (hhold : r'.holding = r.holding)
    (idx : Nat) (hidx : idx < r.count.val) (sl' : reasm.Slot)
    (hss' : ss'.val = ss.val.set idx sl')
    (hQ : ∀ i (hi : i < r.count.val), i ≠ idx →
      P i (ss.val[i]'(Nat.lt_of_lt_of_le hi hm.countLe)) →
        Q i (ss.val[i]'(Nat.lt_of_lt_of_le hi hm.countLe)))
    (hQidx : Q idx sl')
    (hheld : idx ≠ skip → (sl'.phase = .Held ↔ idx = r.holding.val))
    (hkey : sl'.phase.isActive = true → ∀ j (hj : j < r.count.val), j ≠ idx →
      (ss.val[j]'(Nat.lt_of_lt_of_le hj hm.countLe)).phase.isActive = true →
      (ss.val[j]'(Nat.lt_of_lt_of_le hj hm.countLe)).key ≠ sl'.key)
    (hpages : sl'.pages = (ss.val[idx]'(Nat.lt_of_lt_of_le hidx hm.countLe)).pages) :
    ReasmMemSkip Q skip r' ss' bs := by
  have hlen : ss'.val.length = ss.val.length := by rw [hss', List.length_set]
  have hget : ∀ i (hi : i < ss'.val.length),
      ss'.val[i]'hi = (ss.val.set idx sl')[i]'(by rw [← hss']; exact hi) := by
    intro i hi; simp only [hss']
  have hpo : pagesOf bs.val r.data_max.val sl' =
      pagesOf bs.val r.data_max.val (ss.val[idx]'(Nat.lt_of_lt_of_le hidx hm.countLe)) := by
    unfold pagesOf; rw [hpages]
  refine
    { countLe := by rw [hcount, hlen]; exact hm.countLe
      arenaLe := by rw [hdm, hpg]; exact hm.arenaLe
      slots := fun i hi => ?_
      heldIff := fun i hi hne => ?_
      keysDistinct := fun i j hi hj hne hacti hactj => ?_
      pagesDisjoint := fun i j hi hj hne p hp => ?_
      freeClean := by rw [hdm, hpg]; exact hm.freeClean
      freeCount := by rw [hdm, hpg, hfp]; exact hm.freeCount }
  · rw [hcount] at hi
    rw [hget]
    by_cases h : i = idx
    · subst h; rw [List.getElem_set_self]; exact hQidx
    · rw [List.getElem_set_ne (Ne.symm h)]; exact hQ i hi h (hm.slots i hi)
  · rw [hcount] at hi
    rw [hget, hhold]
    by_cases h : i = idx
    · subst h; rw [List.getElem_set_self]; exact hheld hne
    · rw [List.getElem_set_ne (Ne.symm h)]; exact hm.heldIff i hi hne
  · rw [hcount] at hi hj
    rw [hget] at hacti hactj ⊢
    rw [hget]
    by_cases hi' : i = idx
    · subst hi'
      rw [List.getElem_set_self] at hacti ⊢
      rw [List.getElem_set_ne (Ne.symm (Ne.symm hne))] at hactj ⊢
      exact fun e => hkey hacti j hj (Ne.symm hne) hactj e.symm
    · by_cases hj' : j = idx
      · subst hj'
        rw [List.getElem_set_self] at hactj ⊢
        rw [List.getElem_set_ne (Ne.symm hi')] at hacti ⊢
        exact hkey hactj i hi hi' hacti
      · rw [List.getElem_set_ne (Ne.symm hi')] at hacti ⊢
        rw [List.getElem_set_ne (Ne.symm hj')] at hactj ⊢
        exact hm.keysDistinct i j hi hj hne hacti hactj
  · rw [hcount] at hi hj
    rw [hdm] at hp ⊢
    rw [hget] at hp ⊢
    by_cases hi' : i = idx
    · subst hi'
      rw [List.getElem_set_self, hpo] at hp
      rw [List.getElem_set_ne (Ne.symm (Ne.symm hne))]
      exact hm.pagesDisjoint _ j hidx hj hne p hp
    · rw [List.getElem_set_ne (Ne.symm hi')] at hp
      by_cases hj' : j = idx
      · subst hj'
        rw [List.getElem_set_self, hpo]
        exact hm.pagesDisjoint i _ hi hidx hne p hp
      · rw [List.getElem_set_ne (Ne.symm hj')]
        exact hm.pagesDisjoint i j hi hj hne p hp

/-- The same slots and arena seen through a record with the same fields. -/
theorem ReasmMemSkip.ofFields {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {P : Nat → reasm.Slot → Prop} {skip : Nat}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {ss : Slice reasm.Slot} {bs : Slice U8} (hm : ReasmMemSkip P skip r ss bs)
    (hcount : r'.count = r.count) (hdm : r'.data_max = r.data_max) (hpg : r'.pages = r.pages)
    (hfp : r'.free_pages = r.free_pages) (hhold : r'.holding = r.holding) :
    ReasmMemSkip P skip r' ss bs where
  countLe := by rw [hcount]; exact hm.countLe
  arenaLe := by rw [hdm, hpg]; exact hm.arenaLe
  slots := fun i hi => by rw [hcount] at hi; exact hm.slots i hi
  heldIff := fun i hi hne => by rw [hcount] at hi; rw [hhold]; exact hm.heldIff i hi hne
  keysDistinct := fun i j hi hj => by rw [hcount] at hi hj; exact hm.keysDistinct i j hi hj
  pagesDisjoint := fun i j hi hj => by rw [hcount] at hi hj; rw [hdm]; exact hm.pagesDisjoint i j hi hj
  freeClean := by rw [hdm, hpg]; exact hm.freeClean
  freeCount := by rw [hdm, hpg, hfp]; exact hm.freeCount

/-- `ReasmWf` after a step that changes one slot `idx` to `sl'` (its pages kept) and
keeps the arena and every other field but `earliest`. -/
theorem ReasmWf.setSlot {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (hwf : ReasmWf mem r)
    (hmem : r'.memory = r.memory) (hcount : r'.count = r.count) (hdm : r'.data_max = r.data_max)
    (hpg : r'.pages = r.pages) (hfp : r'.free_pages = r.free_pages)
    (hhold : r'.holding = r.holding) (hasm : r'.assembled = r.assembled)
    (ss ss' : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hss'r : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss')
    (idx : Nat) (hidx : idx < r.count.val) (sl' : reasm.Slot)
    (hss' : ss'.val = ss.val.set idx sl')
    (hwfidx : ∀ bs, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      SlotWf r.data_max.val bs r.pages.val sl')
    (hheld : sl'.phase = .Held ↔ idx = r.holding.val)
    (hkey : sl'.phase.isActive = true → ∀ j (_hj : j < r.count.val) (hjl : j < ss.val.length), j ≠ idx →
      (ss.val[j]'hjl).phase.isActive = true → (ss.val[j]'hjl).key ≠ sl'.key)
    (hpages : ∀ (h : idx < ss.val.length), sl'.pages = (ss.val[idx]'h).pages) :
    ReasmWf mem r' := by
  obtain ⟨ss0, bs, hss0, hbs, hm⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  refine
    { laws := hwf.laws
      dataMaxBound := by rw [hdm]; exact hwf.dataMaxBound
      pagesBound := by rw [hpg]; exact hwf.pagesBound
      holdingBound := by rw [hhold, hcount]; exact hwf.holdingBound
      assembledBound := by rw [hasm, hcount]; exact hwf.assembledBound
      heldAssembled := by rw [hhold, hcount, hasm]; exact hwf.heldAssembled
      memSlices := ⟨ss', bs, hss'r, by rw [hmem]; exact hbs, ?_⟩ }
  have hm' := hm.setSlot (r' := r') hcount hdm hpg hfp hhold idx hidx sl' hss'
    (Q := fun _ sl => SlotWf r'.data_max.val bs r'.pages.val sl)
    (fun i hi _ h => by rw [hdm, hpg]; exact h)
    (by rw [hdm, hpg]; exact hwfidx bs hbs)
    (fun _ => hheld)
    (fun ha j hj hne hact => hkey ha j hj _ hne hact)
    (hpages _)
  show ReasmMemSkip _ r'.count.val r' ss' bs
  rw [hcount]; exact hm'

/-- `ReasmWf` after a step that writes only the assembly area of the arena. -/
theorem ReasmWf.ofArea {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (hwf : ReasmWf mem r)
    (t : Re) (bs bs' : Slice U8)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hbs' : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs')
    (hlen : bs'.val.length = bs.val.length)
    (hfr : ∀ k, 128 + r.data_max.val ≤ k → bs'.val[k]? = bs.val[k]?) :
    ReasmWf mem { r with memory := t } := by
  obtain ⟨ss, bs0, hss, hbs0, hm⟩ := hwf.memSlices
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hpa : ∀ p, PageAgree bs.val bs'.val r.data_max.val p := fun p =>
    pageAgree_of fun k _ => hfr _ (by unfold pageBase; omega)
  have hsa : ∀ (sl : reasm.Slot), SlotWfNT r.data_max.val bs r.pages.val sl →
      SlotAgree bs.val bs'.val r.data_max.val sl := fun sl h =>
    h.slotAgree fun p _ k _ => hfr _ (by unfold pageBase; omega)
  refine
    { laws := hwf.laws
      dataMaxBound := hwf.dataMaxBound
      pagesBound := hwf.pagesBound
      holdingBound := hwf.holdingBound
      assembledBound := hwf.assembledBound
      heldAssembled := hwf.heldAssembled
      memSlices := ⟨ss, bs', hss, hbs', ?_⟩ }
  exact
    { countLe := hm.countLe
      arenaLe := by show arenaNat _ _ ≤ bs'.val.length; rw [hlen]; exact hm.arenaLe
      slots := fun i hi => (hm.slots i hi).of_agree fun p _ k _ => hfr _ (by unfold pageBase; omega)
      heldIff := hm.heldIff
      keysDistinct := hm.keysDistinct
      pagesDisjoint := fun i j hi hj hne p hp => by
        show p ∉ pagesOf bs'.val r.data_max.val _
        change p ∈ pagesOf bs'.val r.data_max.val _ at hp
        rw [(hsa _ (hm.slots i hi).1).pages] at hp
        rw [(hsa _ (hm.slots j hj).1).pages]
        exact hm.pagesDisjoint i j hi hj hne p hp
      freeClean := fun p hp hf j hj => by
        show pgMark bs'.val r.data_max.val p j = 0
        change pgIndex bs'.val r.data_max.val p = 65534 at hf
        rw [(hpa p).mark j hj]; rw [(hpa p).index] at hf
        exact hm.freeClean p hp hf j hj
      freeCount := by
        show r.free_pages.val = freeCount bs'.val r.data_max.val r.pages.val
        rw [hm.freeCount]
        unfold freeCount
        congr 1
        apply List.filter_congr
        intro p _
        rw [(hpa p).index] }

end IpLayerReassemble
