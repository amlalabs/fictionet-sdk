import IpLayerReassemblePages
import IpLayerReassembleInv

/-! # Reassembly: freeing a slot's pages

`free` and `hold` walk a slot's list of pages and free each (`free_loop`,
`hold_loop`): each page of the list ends free (`clearPg`), every other octet
is kept, and `free_pages` grows by the length of the list. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

theorem cast_u16_usize (x : U16) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .Usize x (by have := x.hmax; scalar_tac)

theorem lift_cast_u16 (x : U16) :
    lift (UScalar.cast .Usize x) = ok (UScalar.cast .Usize x) := rfl

theorem ne_no_page (x : U16) : (x != reasm.NO_PAGE) = !(decide (x.val = 65535)) := by
  rw [no_page_eq]
  by_cases h : x.val = 65535
  · have : x = 65535#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst this; rfl
  · have : x ≠ 65535#u16 := fun e => h (by rw [e]; rfl)
    simp [h, this]

/-- What freeing the pages `ps` did to the arena `bs`, giving `bs'`. -/
structure Cleared (bs bs' : List U8) (dm : Nat) (ps : List Nat) : Prop where
  len : bs'.length = bs.length
  cleared : ∀ p ∈ ps, pgNext bs' dm p = 65535 ∧ pgIndex bs' dm p = 65534 ∧
    ∀ j < 64, pgMark bs' dm p j = 0
  frame : ∀ k, (∀ p ∈ ps, k < pageBase dm p ∨ pageBase dm p + 580 ≤ k) → bs'[k]? = bs[k]?

theorem free_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (hl : ReasmSliceLaws mem) :
    ∀ (ps : List Nat) (t : Re) (t1 : Sl) (i i1 i2 i3 i4 i5 : Usize) (i6 : U64) (page : U16)
      (bs : Slice U8),
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs →
      Chain bs.val i1.val page.val ps → ps.Nodup → (∀ p ∈ ps, p < i2.val) →
      arenaNat i1.val i2.val ≤ bs.length → i3.val + ps.length ≤ Usize.max →
      ∃ (t' : Re) (bs' : Slice U8) (i3' : Usize),
        reasm.Reassembly.free_loop mem t t1 i i1 i2 i3 i4 i5 i6 page =
          ok (t', t1, i, i1, i2, i3', i4, i5, i6) ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t' = ok bs' ∧
        i3'.val = i3.val + ps.length ∧ Cleared bs.val bs'.val i1.val ps := by
  intro ps
  induction ps with
  | nil =>
    intro t t1 i i1 i2 i3 i4 i5 i6 page bs hbs hc _ _ _ _
    have hp : page.val = 65535 := hc
    refine ⟨t, bs, i3, ?_, hbs, by simp, ⟨rfl, fun p hp => (by cases hp), fun _ _ => rfl⟩⟩
    rw [reasm.Reassembly.free_loop, ne_no_page]
    simp [hp]
  | cons p ps ih =>
    intro t t1 i i1 i2 i3 i4 i5 i6 page bs hbs hc hnd hlt harena hfp
    obtain ⟨hpg, hne, hrest⟩ := hc
    have hplt : p < i2.val := hlt p (List.mem_cons_self ..)
    have hpl : pageBase i1.val p + 580 ≤ bs.length := by
      unfold arenaNat at harena; unfold pageBase
      have : (p + 1) * 580 ≤ i2.val * 580 := Nat.mul_le_mul_right _ hplt
      rw [Nat.add_mul] at this; omega
    let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
      { memory := t, slots := t1, count := i, data_max := i1, pages := i2, free_pages := i3,
        holding := i4, assembled := i5, earliest := i6 }
    have hcv : (UScalar.cast .Usize page).val = p := by rw [cast_u16_usize, hpg]
    obtain ⟨nx, hnx, hnxv⟩ := next_page_spec mem r0 (UScalar.cast .Usize page) bs hbs
      (by simp only [r0]; rw [hcv]; omega)
    obtain ⟨t1', bs1, hclr, hbs1, hbs1v⟩ := clear_page_spec mem hl r0 (UScalar.cast .Usize page) bs hbs
      (by simp only [r0]; rw [hcv]; omega)
    simp only [r0, hcv] at hnxv hbs1v
    have hbs1l : bs1.length = bs.length := by
      simp only [Slice.length]; rw [hbs1v, clearPg_length]
    have hpn : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hagr : ∀ q ∈ ps, PageAgree bs.val bs1.val i1.val q := fun q hq =>
      pageAgree_other (show p ≠ q from fun h => hpn (by rw [h]; exact hq)) (fun k hk => by rw [hbs1v]; exact clearPg_out _ _ _ _ hk)
    have hc1 : Chain bs1.val i1.val nx.val ps := by
      rw [hnxv]; exact chain_of_agree hrest (fun q hq => (hagr q hq).next)
    obtain ⟨i9, hi9, hi9v⟩ := usize_add1_ok i3 (by simp at hfp; omega)
    obtain ⟨t', bs', i3', hloop, hbs', hi3', hcl⟩ :=
      ih t1' t1 i i1 i2 i9 i4 i5 i6 nx bs1 hbs1 hc1 (List.nodup_cons.mp hnd).2
        (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) (by rw [hbs1l]; exact harena)
        (by rw [hi9v]; simp at hfp; omega)
    refine ⟨t', bs', i3', ?_, hbs', by rw [hi3', hi9v]; simp; omega, ?_⟩
    · rw [reasm.Reassembly.free_loop, ne_no_page]
      have hne' : ¬ page.val = 65535 := by rw [hpg]; exact hne
      simp only [hne', decide_false, Bool.not_false, ↓reduceIte, lift_cast_u16, bind_ok]
      rw [hnx, bind_ok, hclr, bind_ok]
      rw [show (r0.free_pages + 1#usize) = ok i9 from hi9, bind_ok]
      exact hloop
    · have hpag : PageAgree bs1.val bs'.val i1.val p :=
        pageAgree_of fun k hk => hcl.frame _ fun q hq =>
          pageBase_apart (show q ≠ p from fun h => hpn (by rw [← h]; exact hq)) k hk
      refine ⟨hcl.len.trans hbs1l, fun q hq => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [hpag.next, hpag.index, hbs1v, clearPg_next _ _ _ (by omega),
            clearPg_index _ _ _ (by omega)]
          exact ⟨rfl, rfl, fun j hj => by rw [hpag.mark j hj, hbs1v, clearPg_mark _ _ _ (by omega) j hj]⟩
        · exact hcl.cleared q hq
      · rw [hcl.frame k (fun q hq => hk q (List.mem_cons_of_mem _ hq)), hbs1v]
        exact clearPg_out _ _ _ _ (hk p (List.mem_cons_self ..))

theorem hold_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (hl : ReasmSliceLaws mem) :
    ∀ (ps : List Nat) (t : Re) (t1 : Sl) (i i1 i2 i3 i4 i5 : Usize) (i6 : U64) (page : U16)
      (bs : Slice U8),
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs →
      Chain bs.val i1.val page.val ps → ps.Nodup → (∀ p ∈ ps, p < i2.val) →
      arenaNat i1.val i2.val ≤ bs.length → i3.val + ps.length ≤ Usize.max →
      ∃ (t' : Re) (bs' : Slice U8) (i3' : Usize),
        reasm.Reassembly.hold_loop mem t t1 i i1 i2 i3 i4 i5 i6 page =
          ok (t', t1, i, i1, i2, i3', i5, i6) ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t' = ok bs' ∧
        i3'.val = i3.val + ps.length ∧ Cleared bs.val bs'.val i1.val ps := by
  intro ps
  induction ps with
  | nil =>
    intro t t1 i i1 i2 i3 i4 i5 i6 page bs hbs hc _ _ _ _
    have hp : page.val = 65535 := hc
    refine ⟨t, bs, i3, ?_, hbs, by simp, ⟨rfl, fun p hp => (by cases hp), fun _ _ => rfl⟩⟩
    rw [reasm.Reassembly.hold_loop, ne_no_page]
    simp [hp]
  | cons p ps ih =>
    intro t t1 i i1 i2 i3 i4 i5 i6 page bs hbs hc hnd hlt harena hfp
    obtain ⟨hpg, hne, hrest⟩ := hc
    have hplt : p < i2.val := hlt p (List.mem_cons_self ..)
    have hpl : pageBase i1.val p + 580 ≤ bs.length := by
      unfold arenaNat at harena; unfold pageBase
      have : (p + 1) * 580 ≤ i2.val * 580 := Nat.mul_le_mul_right _ hplt
      rw [Nat.add_mul] at this; omega
    let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
      { memory := t, slots := t1, count := i, data_max := i1, pages := i2, free_pages := i3,
        holding := i4, assembled := i5, earliest := i6 }
    have hcv : (UScalar.cast .Usize page).val = p := by rw [cast_u16_usize, hpg]
    obtain ⟨nx, hnx, hnxv⟩ := next_page_spec mem r0 (UScalar.cast .Usize page) bs hbs
      (by simp only [r0]; rw [hcv]; omega)
    obtain ⟨t1', bs1, hclr, hbs1, hbs1v⟩ := clear_page_spec mem hl r0 (UScalar.cast .Usize page) bs hbs
      (by simp only [r0]; rw [hcv]; omega)
    simp only [r0, hcv] at hnxv hbs1v
    have hbs1l : bs1.length = bs.length := by
      simp only [Slice.length]; rw [hbs1v, clearPg_length]
    have hpn : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hagr : ∀ q ∈ ps, PageAgree bs.val bs1.val i1.val q := fun q hq =>
      pageAgree_other (show p ≠ q from fun h => hpn (by rw [h]; exact hq)) (fun k hk => by rw [hbs1v]; exact clearPg_out _ _ _ _ hk)
    have hc1 : Chain bs1.val i1.val nx.val ps := by
      rw [hnxv]; exact chain_of_agree hrest (fun q hq => (hagr q hq).next)
    obtain ⟨i9, hi9, hi9v⟩ := usize_add1_ok i3 (by simp at hfp; omega)
    obtain ⟨t', bs', i3', hloop, hbs', hi3', hcl⟩ :=
      ih t1' t1 i i1 i2 i9 i4 i5 i6 nx bs1 hbs1 hc1 (List.nodup_cons.mp hnd).2
        (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) (by rw [hbs1l]; exact harena)
        (by rw [hi9v]; simp at hfp; omega)
    refine ⟨t', bs', i3', ?_, hbs', by rw [hi3', hi9v]; simp; omega, ?_⟩
    · rw [reasm.Reassembly.hold_loop, ne_no_page]
      have hne' : ¬ page.val = 65535 := by rw [hpg]; exact hne
      simp only [hne', decide_false, Bool.not_false, ↓reduceIte, lift_cast_u16, bind_ok]
      rw [hnx, bind_ok, hclr, bind_ok]
      rw [show (r0.free_pages + 1#usize) = ok i9 from hi9, bind_ok]
      exact hloop
    · have hpag : PageAgree bs1.val bs'.val i1.val p :=
        pageAgree_of fun k hk => hcl.frame _ fun q hq =>
          pageBase_apart (show q ≠ p from fun h => hpn (by rw [← h]; exact hq)) k hk
      refine ⟨hcl.len.trans hbs1l, fun q hq => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [hpag.next, hpag.index, hbs1v, clearPg_next _ _ _ (by omega),
            clearPg_index _ _ _ (by omega)]
          exact ⟨rfl, rfl, fun j hj => by rw [hpag.mark j hj, hbs1v, clearPg_mark _ _ _ (by omega) j hj]⟩
        · exact hcl.cleared q hq
      · rw [hcl.frame k (fun q hq => hk q (List.mem_cons_of_mem _ hq)), hbs1v]
        exact clearPg_out _ _ _ _ (hk p (List.mem_cons_self ..))

/-! ### Counting the free pages -/

theorem freeCount_succ (bs : List U8) (dm n : Nat) :
    freeCount bs dm (n + 1) =
      freeCount bs dm n + (if pgIndex bs dm n = 65534 then 1 else 0) := by
  unfold freeCount
  rw [List.range_succ, List.filter_append, List.length_append]
  split <;> simp_all

/-- Freeing the distinct pages `ps`, none free before, adds their number to the free count. -/
theorem freeCount_add {bs bs' : List U8} {dm : Nat} {ps : List Nat} (hnd : ps.Nodup)
    (hwas : ∀ p ∈ ps, pgIndex bs dm p ≠ 65534) (hnow : ∀ p ∈ ps, pgIndex bs' dm p = 65534)
    (hkeep : ∀ p, p ∉ ps → pgIndex bs' dm p = pgIndex bs dm p) :
    ∀ n, freeCount bs' dm n = freeCount bs dm n + ps.countP (fun p => decide (p < n)) := by
  intro n
  induction n with
  | zero => simp [freeCount]
  | succ n ih =>
    rw [freeCount_succ, freeCount_succ, ih]
    have hsplit : ps.countP (fun p => decide (p < n + 1)) =
        ps.countP (fun p => decide (p < n)) + (if n ∈ ps then 1 else 0) := by
      clear ih hwas hnow hkeep
      induction ps with
      | nil => simp
      | cons q qs ihq =>
        have hq := (List.nodup_cons.mp hnd).1
        have ih' := ihq (List.nodup_cons.mp hnd).2
        simp only [List.countP_cons, List.mem_cons] at ih' ⊢
        by_cases hqn : q = n
        · subst hqn
          simp only [true_or, ↓reduceIte, show ¬ (q < q) from lt_irrefl q, decide_false,
            Bool.false_eq_true, Nat.lt_succ_self, decide_true] at ih' ⊢
          rw [ih']; simp [hq]
        · have hnq : ¬ (n = q) := fun h => hqn h.symm
          simp only [hnq, false_or]
          rw [ih']
          by_cases h1 : q < n
          · simp only [h1, show q < n + 1 by omega, decide_true, ↓reduceIte]; omega
          · have h2 : ¬ q < n + 1 := by omega
            simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    rw [hsplit]
    by_cases hn : n ∈ ps
    · simp only [hn, ↓reduceIte, hnow n hn, hwas n hn]; omega
    · simp only [hn, ↓reduceIte, hkeep n hn]; omega

end IpLayerReassemble
