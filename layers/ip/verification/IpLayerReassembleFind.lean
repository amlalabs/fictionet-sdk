import IpLayerReassembleClear

/-! # Reassembly: `page_of`

The page of a slot holding its data page `index`: the list is in the order of
the pages' places, so the walk stops at the first page past `index`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

theorem page_of_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) :
    ∀ (ps : List Nat) (t : Re) (t1 : Sl) (i i1 i2 i3 i4 i5 : Usize) (i6 : U64) (index : Usize)
      (page : U16) (bs : Slice U8),
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs →
      Chain bs.val i1.val page.val ps →
      ps.Pairwise (fun p q => pgIndex bs.val i1.val p < pgIndex bs.val i1.val q) →
      (∀ p ∈ ps, pageBase i1.val p + 4 ≤ bs.length) →
      ∃ v : U16, reasm.Reassembly.page_of_loop mem t t1 i i1 i2 i3 i4 i5 i6 index page = ok v ∧
        v.val = (findPage bs.val i1.val ps index.val).getD 65535 := by
  intro ps
  induction ps with
  | nil =>
    intro t t1 i i1 i2 i3 i4 i5 i6 index page bs _ hc _ _
    have hp : page.val = 65535 := hc
    refine ⟨reasm.NO_PAGE, ?_, by rw [no_page_val]; rfl⟩
    rw [reasm.Reassembly.page_of_loop, ne_no_page]
    simp [hp]
  | cons p ps ih =>
    intro t t1 i i1 i2 i3 i4 i5 i6 index page bs hbs hc hsort hlen
    obtain ⟨hpg, hne, hrest⟩ := hc
    let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
      { memory := t, slots := t1, count := i, data_max := i1, pages := i2, free_pages := i3,
        holding := i4, assembled := i5, earliest := i6 }
    have hcv : (UScalar.cast .Usize page).val = p := by rw [cast_u16_usize, hpg]
    have hpl := hlen p (List.mem_cons_self ..)
    obtain ⟨ix, hix, hixv⟩ := page_index_spec mem r0 (UScalar.cast .Usize page) bs hbs
      (by simp only [r0]; rw [hcv]; exact hpl)
    simp only [r0, hcv] at hixv
    have hcix : (UScalar.cast .Usize ix).val = pgIndex bs.val i1.val p := by
      rw [cast_u16_usize, hixv]
    have hne' : ¬ page.val = 65535 := by rw [hpg]; exact hne
    have hfind_cons : findPage bs.val i1.val (p :: ps) index.val =
        if pgIndex bs.val i1.val p = index.val then some p
        else findPage bs.val i1.val ps index.val := by
      unfold findPage
      by_cases h : pgIndex bs.val i1.val p = index.val
      · simp [h]
      · have hb : (pgIndex bs.val i1.val p == index.val) = false := by simp [h]
        rw [List.find?_cons, hb]
        simp [h]
    by_cases heq : UScalar.cast .Usize ix = index
    · have hv : pgIndex bs.val i1.val p = index.val := by rw [← hcix, heq]
      refine ⟨page, ?_, by rw [hfind_cons]; simp only [hv, ↓reduceIte, Option.getD_some, hpg]⟩
      rw [reasm.Reassembly.page_of_loop, ne_no_page]
      simp only [hne', decide_false, Bool.not_false, ↓reduceIte, lift_cast_u16, bind_ok]
      rw [hix, bind_ok]
      simp only [heq, ↓reduceIte]
    · have hv : pgIndex bs.val i1.val p ≠ index.val := fun e =>
        heq (UScalar.eq_of_val_eq (by rw [hcix, e]))
      by_cases hgt : UScalar.cast .Usize ix > index
      · have hgtv : index.val < pgIndex bs.val i1.val p := by
          have : index.val < (UScalar.cast .Usize ix).val := hgt
          rwa [hcix] at this
        have hnone : findPage bs.val i1.val ps index.val = none := by
          unfold findPage
          rw [List.find?_eq_none]
          intro q hq
          have := (List.pairwise_cons.mp hsort).1 q hq
          simp; omega
        refine ⟨reasm.NO_PAGE, ?_, by rw [hfind_cons]; simp only [hv, ↓reduceIte, hnone, no_page_val, Option.getD_none]⟩
        rw [reasm.Reassembly.page_of_loop, ne_no_page]
        simp only [hne', decide_false, Bool.not_false, ↓reduceIte, lift_cast_u16, bind_ok]
        rw [hix, bind_ok]
        simp only [heq, hgt, ↓reduceIte]
      · obtain ⟨nx, hnx, hnxv⟩ := next_page_spec mem r0 (UScalar.cast .Usize page) bs hbs
          (by simp only [r0]; rw [hcv]; exact hpl)
        simp only [r0, hcv] at hnxv
        obtain ⟨v, hv1, hv1v⟩ := ih t t1 i i1 i2 i3 i4 i5 i6 index nx bs hbs (by rw [hnxv]; exact hrest)
          (List.pairwise_cons.mp hsort).2 (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
        refine ⟨v, ?_, by rw [hfind_cons]; simp only [hv, ↓reduceIte, hv1v]⟩
        rw [reasm.Reassembly.page_of_loop, ne_no_page]
        simp only [hne', decide_false, Bool.not_false, ↓reduceIte, lift_cast_u16, bind_ok]
        rw [hix, bind_ok]
        simp only [heq, hgt, ↓reduceIte]
        rw [hnx, bind_ok]
        exact hv1

end IpLayerReassemble
