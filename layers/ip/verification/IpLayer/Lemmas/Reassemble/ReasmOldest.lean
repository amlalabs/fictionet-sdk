import IpLayer.Lemmas.Reassemble.AnyMarkedLoop

/-! # `reasm.Reassembly.oldest` (#438)

`oldest` scans the first `count` slots for the gathering or abandoned slot
whose first fragment came earliest: `oldest_loop_spec` and `reasm_oldest_spec`.
It answers `count` when no slot is either. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `oldest` answers over the first `count` slots of `slots`: `count` when
no slot is active, or an active slot whose first fragment came no later than
any other active slot's. -/
def OldestResult (count : Usize) (slots : Slice reasm.Slot) (idx : Usize) : Prop :=
  (idx = count ∧ ∀ j (hj : j < slots.val.length), j < count.val →
      (slots.val[j]'hj).phase.isActive = false) ∨
  (∃ hb : idx.val < slots.val.length, idx.val < count.val ∧
      (slots.val[idx.val]'hb).phase.isActive = true ∧
      ∀ j (hj : j < slots.val.length), j < count.val → (slots.val[j]'hj).phase.isActive = true →
        (slots.val[idx.val]'hb).first.val ≤ (slots.val[j]'hj).first.val)

/-- The scan's state before slot `k`: nothing found yet (`best = count`, no
active slot below `k`), or `best`, an active slot below `k` whose first
fragment came at `earliest`, no later than any active slot's below `k`. -/
def OldestScan (count : Usize) (slots : Slice reasm.Slot) (k best : Usize) (earliest : U64) : Prop :=
  (best = count ∧ ∀ j (hj : j < slots.val.length), j < k.val →
      (slots.val[j]'hj).phase.isActive = false) ∨
  (∃ hb : best.val < slots.val.length, best.val < k.val ∧
      (slots.val[best.val]'hb).phase.isActive = true ∧
      (slots.val[best.val]'hb).first = earliest ∧
      ∀ j (hj : j < slots.val.length), j < k.val → (slots.val[j]'hj).phase.isActive = true →
        earliest.val ≤ (slots.val[j]'hj).first.val)

/-- One round of `oldest_loop`, at slot `k < count` holding `sl`. -/
theorem oldest_loop_step (count : Usize) (slots : Slice reasm.Slot) (best : Usize) (earliest : U64)
    (k k1 : Usize) (sl : reasm.Slot) (hlt : k < count) (hsl : Slice.index_usize slots k = ok sl)
    (hk1 : k + 1#usize = ok k1) :
    reasm.Reassembly.oldest_loop count slots best earliest k =
      if (sl.phase.isActive && (decide (best = count) || decide (sl.first < earliest))) = true
      then reasm.Reassembly.oldest_loop count slots k sl.first k1
      else reasm.Reassembly.oldest_loop count slots best earliest k1 := by
  rw [reasm.Reassembly.oldest_loop]
  simp only [hlt, ↓reduceIte, hsl, bind_ok]
  cases hph : sl.phase <;>
    by_cases hc : (decide (best = count) || decide (sl.first < earliest)) = true <;>
    simp_all [reasm.Phase.isActive]
  all_goals
    by_cases hf : sl.first.val < earliest.val
    · simp only [hf, ↓reduceIte, bind_ok]; rfl
    · simp only [hf, ↓reduceIte, bind_ok]; rfl

theorem oldest_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k best : Usize) (earliest : U64), k.val ≤ count.val → count.val - k.val ≤ n →
      OldestScan count slots k best earliest →
      ∃ idx, reasm.Reassembly.oldest_loop count slots best earliest k = ok idx ∧
        OldestResult count slots idx := by
  intro n
  induction n with
  | zero =>
    intro k best earliest hk_le hk hscan
    have hkeq : k.val = count.val := by omega
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨best, by rw [reasm.Reassembly.oldest_loop]; simp only [hnotlt, ↓reduceIte], ?_⟩
    rcases hscan with ⟨hb, hnone⟩ | ⟨hb, hblt, hact, hfirst, hmin⟩
    · exact Or.inl ⟨hb, fun j hj hjc => hnone j hj (by omega)⟩
    · refine Or.inr ⟨hb, by omega, hact, fun j hj hjc hja => ?_⟩
      rw [hfirst]; exact hmin j hj (by omega) hja
  | succ n ih =>
    intro k best earliest hk_le hk hscan
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by scalar_tac)
      have hcur : slots.val[k.val]'hksl' = sl := hslv.symm
      have hstep := oldest_loop_step count slots best earliest k k1 sl hlt hsl hk1
      by_cases ht : (sl.phase.isActive && (decide (best = count) || decide (sl.first < earliest))) = true
      · have hact : sl.phase.isActive = true := by
          simp only [Bool.and_eq_true] at ht; exact ht.1
        have hnext : OldestScan count slots k1 k sl.first := by
          refine Or.inr ⟨hksl', by omega, by rw [hcur]; exact hact, by rw [hcur], ?_⟩
          intro j hj hjk hja
          by_cases hjeq : j = k.val
          · subst hjeq; rw [hcur]
          · have hjk' : j < k.val := by omega
            rcases hscan with ⟨_, hnone⟩ | ⟨hb, hblt, _, _, hmin⟩
            · rw [hnone j hj hjk'] at hja; cases hja
            · have hlt' : sl.first.val < earliest.val := by
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
                rcases ht.2 with hbc | hf
                · exfalso; rw [hbc] at hblt; omega
                · exact hf
              have := hmin j hj hjk' hja
              omega
        obtain ⟨idx, hrun, hres⟩ := ih k1 k sl.first (by omega) (by omega) hnext
        refine ⟨idx, ?_, hres⟩
        rw [hstep]
        simp only [ht, ↓reduceIte]
        exact hrun
      · have hf : (sl.phase.isActive && (decide (best = count) || decide (sl.first < earliest))) = false := by
          simpa using ht
        have hnext : OldestScan count slots k1 best earliest := by
          rcases hscan with ⟨hbc, hnone⟩ | ⟨hb, hblt, hact, hfirst, hmin⟩
          · refine Or.inl ⟨hbc, fun j hj hjk => ?_⟩
            by_cases hjeq : j = k.val
            · subst hjeq
              rw [hcur]
              simp only [hbc, decide_true, Bool.true_or, Bool.and_true] at hf
              exact hf
            · exact hnone j hj (by omega)
          · refine Or.inr ⟨hb, by omega, hact, hfirst, fun j hj hjk hja => ?_⟩
            by_cases hjeq : j = k.val
            · subst hjeq
              rw [hcur] at hja ⊢
              simp only [hja, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
              have hnl : ¬ sl.first.val < earliest.val := hf.2
              omega
            · exact hmin j hj (by omega) hja
        obtain ⟨idx, hrun, hres⟩ := ih k1 best earliest (by omega) (by omega) hnext
        refine ⟨idx, ?_, hres⟩
        rw [hstep]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact hrun
    · have hkeq : k.val = count.val := by
        have : ¬ k.val < count.val := fun h => hlt (by scalar_tac)
        omega
      exact ih k best earliest hk_le (by omega) hscan

/-- `reasm.Reassembly.oldest`: over the slots `ss` of `r`, its answer is an `OldestResult`. -/
theorem reasm_oldest_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hcnt : r.count.val ≤ ss.length) :
    ∃ idx, reasm.Reassembly.oldest mem r = ok idx ∧ OldestResult r.count ss idx := by
  obtain ⟨idx, hrun, hres⟩ := oldest_loop_spec r.count ss hcnt r.count.val 0#usize r.count
    core.num.U64.MAX (by simp) (by simp) (Or.inl ⟨rfl, fun j _ hj => by simp at hj⟩)
  refine ⟨idx, ?_, hres⟩
  unfold reasm.Reassembly.oldest
  rw [hss, bind_ok]; exact hrun

end IpLayerReassemble
