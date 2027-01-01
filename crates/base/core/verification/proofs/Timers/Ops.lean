module

public import Timers.Heap
import all FictionetCore.Groups.Time_ZERO
import all FictionetCore.Groups.Time_from_micros
import all FictionetCore.Groups.timers_TimerArmError
import all FictionetCore.Groups.timers_TimerArmError_Insts_CoreCmpEq_assert_fields_are_eq
import all FictionetCore.Groups.timers_TimerArmError_Insts_CoreCmpPartialEqTimerArmError_eq
import all FictionetCore.Groups.timers_TimerTable_Insts_CoreDefaultDefault_default
import all FictionetCore.Groups.timers_TimerTable_arm
import all FictionetCore.Groups.timers_TimerTable_cancel
import all FictionetCore.Groups.timers_TimerTable_deadline
import all FictionetCore.Groups.timers_TimerTable_fires_before
import all FictionetCore.Groups.timers_TimerTable_holds
import all FictionetCore.Groups.timers_TimerTable_impl_len
import all FictionetCore.Groups.timers_TimerTable_is_empty
import all FictionetCore.Groups.timers_TimerTable_new
import all FictionetCore.Groups.timers_TimerTable_next_deadline
import all FictionetCore.Groups.timers_TimerTable_pop_due
import all FictionetCore.Groups.timers_TimerTable_remove
import all FictionetCore.Groups.timers_TimerTable_sift_down_loop_body
import all FictionetCore.Groups.timers_TimerTable_sift_up_loop_body
import all FictionetCore.Groups.timers_TimerTable_swap

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open TimersSpec

namespace TimersProofs

open TimersInternal

variable {N C : Usize}

/-! ## One theorem per translated function -/

theorem new_spec (N C : Usize) :
    ∃ s, timers.TimerTable.new N C = ok s ∧ s.len.val = 0 ∧ ∀ r, r < N.val → slotOf s r = N.val := by
  unfold timers.TimerTable.new Time.ZERO Time.from_micros
  rw [bind_ok]
  refine ⟨_, rfl, rfl, fun r hr => ?_⟩
  unfold slotOf
  rw [getD_eq _ r hr]
  simp [Array.repeat]

theorem default_spec (N C : Usize) :
    ∃ s, timers.TimerTable.Insts.CoreDefaultDefault.default N C = ok s ∧ s.len.val = 0 ∧
      ∀ r, r < N.val → slotOf s r = N.val :=
  new_spec N C

theorem len_spec (s : timers.TimerTable N C) : timers.TimerTable.impl.len s = ok s.len := by rfl

theorem is_empty_spec (s : timers.TimerTable N C) :
    timers.TimerTable.is_empty s = ok (decide (s.len.val = 0)) := by
  unfold timers.TimerTable.is_empty
  by_cases h : s.len.val = 0
  · have : s.len = 0#usize := by scalar_tac
    simp [this]
  · have : s.len ≠ 0#usize := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem fires_before_spec (s : timers.TimerTable N C) (a b : Usize) (ha : a.val < N.val)
    (hb : b.val < N.val) :
    timers.TimerTable.fires_before s a b = ok (decide (FiresBefore (deadlineOf s) a.val b.val)) := by
  unfold timers.TimerTable.fires_before
  rw [index_ok s.deadlines a ha (⟨0#u64⟩ : Time), index_ok s.deadlines b hb (⟨0#u64⟩ : Time)]
  simp only [bind_ok]
  unfold FiresBefore deadlineOf
  split
  · rename_i hne
    rw [time_bne] at hne
    simp only [time_lt]
    congr 1
    apply decide_eq_decide.mpr
    omega
  · rename_i heq
    have heq' : (s.deadlines.val.getD a.val (⟨0#u64⟩ : Time)).micros.val =
        (s.deadlines.val.getD b.val (⟨0#u64⟩ : Time)).micros.val := by
      by_contra hc; exact heq ((time_bne _ _).mpr hc)
    congr 1
    apply decide_eq_decide.mpr
    simp only [UScalar.lt_equiv]
    omega

/-- `fires_before_spec` on the rows of two heap slots. -/
theorem fires_before_slots_spec (s : timers.TimerTable N C) (i j : Usize) (hi : rowAt s i.val < N.val)
    (hj : rowAt s j.val < N.val) :
    timers.TimerTable.fires_before s (s.heap.val.getD i.val 0#usize)
        (s.heap.val.getD j.val 0#usize) = ok (decide (FiresBefore (deadlineOf s) (rowAt s i.val) (rowAt s j.val))) :=
  fires_before_spec s _ _ hi hj

theorem holds_spec (s : timers.TimerTable N C) (row : Usize) :
    timers.TimerTable.holds s row = ok (decide (row.val < N.val ∧ slotOf s row.val < s.len.val)) := by
  unfold timers.TimerTable.holds
  by_cases h : row.val < N.val
  · have h' : row < N := by scalar_tac
    simp only [h', ↓reduceIte, index_ok s.slot_of row h 0#usize, bind_ok]
    unfold slotOf
    simp [h, UScalar.lt_equiv]
  · have h' : ¬ row < N := by scalar_tac
    simp [h', h]

theorem swap_spec (s : timers.TimerTable N C) (hp : Indexed N.val s.len.val (rowAt s) (slotOf s)) (i j : Usize)
    (hi : i.val < s.len.val) (hj : j.val < s.len.val) :
    ∃ s', timers.TimerTable.swap s i j = ok s' ∧ rowAt s' = swapSlots (rowAt s) i.val j.val ∧
      slotOf s' = (fun x => if x = rowAt s i.val then j.val else if x = rowAt s j.val then i.val else slotOf s x) ∧
      s'.deadlines = s.deadlines ∧ s'.len = s.len := by
  have hiN : i.val < N.val := Nat.lt_of_lt_of_le hi hp.1
  have hjN : j.val < N.val := Nat.lt_of_lt_of_le hj hp.1
  have haN := (hp.2.1 i.val hi).1
  have hbN := (hp.2.1 j.val hj).1
  unfold timers.TimerTable.swap
  rw [index_ok s.heap i hiN 0#usize, index_ok s.heap j hjN 0#usize]
  simp only [bind_ok]
  rw [update_ok _ i _ hiN, bind_ok, update_ok _ j _ hjN, bind_ok,
    update_ok _ _ _ (show (s.heap.val.getD j.val 0#usize).val < N.val from hbN), bind_ok,
    update_ok _ _ _ (show (s.heap.val.getD i.val 0#usize).val < N.val from haN), bind_ok]
  refine ⟨_, rfl, ?_, ?_, rfl, rfl⟩
  · funext k
    unfold rowAt swapSlots
    rw [usize_val_set _ _ _ hjN, usize_val_set _ _ _ hiN]
    split_ifs <;> first | rfl | rw [show i.val = j.val by omega]
  · funext x
    unfold slotOf rowAt
    rw [usize_val_set _ _ _ haN, usize_val_set _ _ _ hbN]

/-- The loop of `sift_up`: the row in slot `c` moves up to where it fires
after the row above it. -/
theorem sift_up_loop_spec :
    ∀ (k : Nat) (s : timers.TimerTable N C) (c : Usize), c.val = k →
      Indexed N.val s.len.val (rowAt s) (slotOf s) → HeapUp (deadlineOf s) (rowAt s) s.len.val c.val →
      c.val < s.len.val →
      ∃ s', timers.TimerTable.sift_up_loop s c = ok s' ∧ HeapInv s' ∧
        s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
        ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s c hck hp hu hc
    have hcN : c.val < N.val := Nat.lt_of_lt_of_le hc hp.1
    unfold timers.TimerTable.sift_up_loop
    rw [loop]
    by_cases h0 : c.val = 0
    · have hng : ¬ c > 0#usize := by scalar_tac
      simp only [timers.TimerTable.sift_up_loop.body, hng, ↓reduceIte, bind_ok]
      exact ⟨s, rfl, ⟨hp, heapUp_done hu (.inl h0)⟩, rfl, rfl, fun _ => Iff.rfl⟩
    · have hgt : c > 0#usize := by scalar_tac
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := 1#usize) (by scalar_tac))
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec i (y := 2#usize) (by simp))
      have hqup : q.val = parent c.val := by
        rw [hqv, hiv.1, one_val, two_val]; rfl
      have hqc : q.val < c.val := hqup ▸ parent_lt (Nat.pos_of_ne_zero h0)
      have hqN : q.val < N.val := by omega
      have hrc := (hp.2.1 c.val hc).1
      have hrq := (hp.2.1 q.val (by omega)).1
      have hfb := fires_before_slots_spec s c
        q hrc hrq
      by_cases hf : FiresBefore (deadlineOf s) (rowAt s c.val) (rowAt s q.val)
      · obtain ⟨s1, hs1, hh1, hp1, hd1, hl1⟩ := swap_spec s hp c q hc (by omega)
        have hbody : timers.TimerTable.sift_up_loop.body s c = ok (.cont (s1, q)) := by
          simp only [timers.TimerTable.sift_up_loop.body, hgt, ↓reduceIte, hi, hq, bind_ok,
            index_ok s.heap c hcN 0#usize, index_ok s.heap q hqN 0#usize, hfb, hs1]
          simp [hf]
        simp only [hbody, bind_ok]
        have hD : deadlineOf s1 = deadlineOf s := by unfold deadlineOf; rw [hd1]
        have hpos1 : Indexed N.val s1.len.val (rowAt s1) (slotOf s1) := by
          rw [hh1, hp1, hl1]; exact indexed_swap hp hc (by omega)
        have hu1 : HeapUp (deadlineOf s1) (rowAt s1) s1.len.val q.val := by
          rw [hh1, hD, hl1, hqup]
          exact heapUp_step hu (Nat.pos_of_ne_zero h0) (hqup ▸ hf)
        obtain ⟨s', hs', hg', hd', hl', hpres⟩ :=
          ih q.val (by omega) s1 q rfl hpos1 hu1 (by rw [hl1]; omega)
        unfold timers.TimerTable.sift_up_loop at hs'
        refine ⟨s', hs', hg', hd'.trans hd1, hl'.trans hl1, fun x => ?_⟩
        rw [← hl1, hpres x, hl1, hp1]
        exact holds_swap hp hc (by omega) x
      · have hbody : timers.TimerTable.sift_up_loop.body s c = ok (.done s) := by
          simp only [timers.TimerTable.sift_up_loop.body, hgt, ↓reduceIte, hi, hq, bind_ok,
            index_ok s.heap c hcN 0#usize, index_ok s.heap q hqN 0#usize, hfb]
          simp [hf]
        simp only [hbody, bind_ok]
        exact ⟨s, rfl, ⟨hp, heapUp_done hu (.inr (hqup ▸ hf))⟩, rfl, rfl, fun _ => Iff.rfl⟩

theorem sift_up_spec (s : timers.TimerTable N C) (c : Usize) (hp : Indexed N.val s.len.val (rowAt s) (slotOf s))
    (hu : HeapUp (deadlineOf s) (rowAt s) s.len.val c.val) (hc : c.val < s.len.val) :
    ∃ s', timers.TimerTable.sift_up s c = ok s' ∧ HeapInv s' ∧
      s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
      ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) :=
  sift_up_loop_spec c.val s c rfl hp hu hc

/-- The loop of `sift_down`: the row in slot `c` moves down, trading places
with the child that fires first, while that child fires before it. -/
theorem sift_down_loop_spec :
    ∀ (k : Nat) (s : timers.TimerTable N C) (c : Usize), s.len.val - c.val = k →
      Indexed N.val s.len.val (rowAt s) (slotOf s) → HeapDown (deadlineOf s) (rowAt s) s.len.val c.val →
      ∃ s' : timers.TimerTable N C,
        timers.TimerTable.sift_down_loop s c = ok (s'.heap, s'.slot_of, s'.deadlines, s'.len) ∧
        HeapInv s' ∧ s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
        ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s c hck hp hd
    unfold timers.TimerTable.sift_down_loop
    rw [loop]
    obtain ⟨half, hhalf, hhv⟩ := ok_of_spec (Usize.div_spec s.len (y := 2#usize) (by simp))
    rw [two_val] at hhv
    by_cases hlt : c.val < s.len.val / 2
    · have hlt' : c < half := by scalar_tac
      have hcl : c.val < s.len.val := by omega
      have hnN := hp.1
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := c) (by scalar_tac))
      rw [two_val] at hi1v
      obtain ⟨left, hleft, hlv⟩ :=
        ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hlv
      obtain ⟨right, hright, hrv⟩ :=
        ok_of_spec (Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hrv
      have hln : left.val < s.len.val := by omega
      have hcN : c.val < N.val := by omega
      have hlN : left.val < N.val := by omega
      -- the child that fires first
      obtain ⟨ch, hch, hchv, hch0, hchn, hmin⟩ : ∃ ch : Usize,
          (if right < s.len then do
              let i2 ← Array.index_usize s.heap right
              let i3 ← Array.index_usize s.heap left
              let b ← timers.TimerTable.fires_before s i2 i3
              if b then ok right else ok left
            else ok left) = ok ch ∧ parent ch.val = c.val ∧ 0 < ch.val ∧ ch.val < s.len.val ∧
          ∀ x, 0 < x → x < s.len.val → parent x = c.val → ¬ FiresBefore (deadlineOf s) (rowAt s x) (rowAt s ch.val) := by
        by_cases hr : right.val < s.len.val
        · have hr' : right < s.len := by scalar_tac
          have hrN : right.val < N.val := by omega
          have hfb := fires_before_slots_spec s right
            left (hp.2.1 right.val hr).1 (hp.2.1 left.val hln).1
          by_cases hf : FiresBefore (deadlineOf s) (rowAt s right.val) (rowAt s left.val)
          · refine ⟨right, ?_, by unfold parent; omega, by omega, hr, fun x hx0 hxn hxu => ?_⟩
            · simp only [hr', ↓reduceIte, index_ok s.heap right hrN 0#usize,
                index_ok s.heap left hlN 0#usize, bind_ok, hfb]
              simp [hf]
            · unfold parent at hxu
              rcases (show x = left.val ∨ x = right.val by omega) with h | h
              · rw [h]; exact firesBefore_asymm hf
              · rw [h]; exact firesBefore_irrefl _ _
          · refine ⟨left, ?_, by unfold parent; omega, by omega, hln, fun x hx0 hxn hxu => ?_⟩
            · simp only [hr', ↓reduceIte, index_ok s.heap right hrN 0#usize,
                index_ok s.heap left hlN 0#usize, bind_ok, hfb]
              simp [hf]
            · unfold parent at hxu
              rcases (show x = left.val ∨ x = right.val by omega) with h | h
              · rw [h]; exact firesBefore_irrefl _ _
              · rw [h]; exact hf
        · have hr' : ¬ right < s.len := by scalar_tac
          refine ⟨left, by simp [hr'], by unfold parent; omega, by omega, hln, fun x hx0 hxn hxu => ?_⟩
          unfold parent at hxu
          rcases (show x = left.val by omega) with h
          rw [h]; exact firesBefore_irrefl _ _
      have hchN : ch.val < N.val := by omega
      have hfb := fires_before_slots_spec s ch
        c (hp.2.1 ch.val hchn).1 (hp.2.1 c.val hcl).1
      have hk' : s.len.val - ch.val < k := by
        have := parent_lt hch0; rw [← hck]; omega
      by_cases hf : FiresBefore (deadlineOf s) (rowAt s ch.val) (rowAt s c.val)
      · obtain ⟨s1, hs1, hh1, hp1, hd1, hl1⟩ := swap_spec s hp ch c hchn (by omega)
        have hbody : timers.TimerTable.sift_down_loop.body s c = ok (.cont (s1, ch)) := by
          simp only [timers.TimerTable.sift_down_loop.body, hhalf, bind_ok, hlt', ↓reduceIte,
            hi1, hleft, hright, hch, index_ok s.heap ch hchN 0#usize,
            index_ok s.heap c hcN 0#usize, hfb, hs1]
          simp [hf]
        simp only [hbody, bind_ok]
        have hD : deadlineOf s1 = deadlineOf s := by unfold deadlineOf; rw [hd1]
        have hpos1 : Indexed N.val s1.len.val (rowAt s1) (slotOf s1) := by
          rw [hh1, hp1, hl1]; exact indexed_swap hp hchn (by omega)
        have hd1' : HeapDown (deadlineOf s1) (rowAt s1) s1.len.val ch.val := by
          rw [hh1, hD, hl1]
          exact heapDown_step hd hch0 hchn hchv hmin hf
        obtain ⟨s', hs', hg', hd', hl', hpres⟩ :=
          ih (s1.len.val - ch.val) (by rw [hl1]; exact hk') s1 ch rfl hpos1 hd1'
        unfold timers.TimerTable.sift_down_loop at hs'
        refine ⟨s', hs', hg', hd'.trans hd1, hl'.trans hl1, fun x => ?_⟩
        rw [← hl1, hpres x, hl1, hp1]
        exact holds_swap hp hchn (by omega) x
      · have hbody : timers.TimerTable.sift_down_loop.body s c =
            ok (.done (s.heap, s.slot_of, s.deadlines, s.len)) := by
          simp only [timers.TimerTable.sift_down_loop.body, hhalf, bind_ok, hlt', ↓reduceIte,
            hi1, hleft, hright, hch, index_ok s.heap ch hchN 0#usize,
            index_ok s.heap c hcN 0#usize, hfb]
          simp [hf]
        simp only [hbody, bind_ok]
        exact ⟨s, rfl, ⟨hp, heapDown_done hd hmin hf⟩, rfl, rfl, fun _ => Iff.rfl⟩
    · have hng : ¬ c < half := by scalar_tac
      have hbody : timers.TimerTable.sift_down_loop.body s c =
          ok (.done (s.heap, s.slot_of, s.deadlines, s.len)) := by
        simp only [timers.TimerTable.sift_down_loop.body, hhalf, bind_ok, hng, ↓reduceIte]
      simp only [hbody, bind_ok]
      exact ⟨s, rfl, ⟨hp, heapDown_leaf hd (by omega)⟩, rfl, rfl, fun _ => Iff.rfl⟩

theorem sift_down_spec (s : timers.TimerTable N C) (c : Usize)
    (hp : Indexed N.val s.len.val (rowAt s) (slotOf s)) (hd : HeapDown (deadlineOf s) (rowAt s) s.len.val c.val) :
    ∃ s', timers.TimerTable.sift_down s c = ok s' ∧ HeapInv s' ∧
      s'.deadlines = s.deadlines ∧ s'.len = s.len ∧
      ∀ x, (slotOf s' x < s.len.val ↔ slotOf s x < s.len.val) := by
  obtain ⟨s', hs', hg, hd', hl, hpres⟩ := sift_down_loop_spec _ s c rfl hp hd
  exact ⟨s', by simp [timers.TimerTable.sift_down, hs'], hg, hd', hl, hpres⟩

private theorem usize_lt (a b : Usize) : a < b ↔ a.val < b.val := by simp

theorem remove_spec (s : timers.TimerTable N C) (hg : HeapInv s) (a : Usize) (ha : a.val < s.len.val) :
    ∃ s', timers.TimerTable.remove s a = ok s' ∧ HeapInv s' ∧ s'.deadlines = s.deadlines ∧
      s'.len.val + 1 = s.len.val ∧
      ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ rowAt s a.val) := by
  obtain ⟨hp, hh⟩ := hg
  have hnN := hp.1
  have haN : a.val < N.val := Nat.lt_of_lt_of_le ha hnN
  have hrN : (s.heap.val.getD a.val 0#usize).val < N.val := (hp.2.1 a.val ha).1
  obtain ⟨l, hl, hlv, _⟩ := ok_of_spec (Usize.sub_spec (x := s.len) (y := 1#usize) (by scalar_tac))
  rw [one_val] at hlv
  have hlN : l.val < N.val := by omega
  have hln : l.val + 1 = s.len.val := by omega
  unfold timers.TimerTable.remove
  rw [index_ok s.heap a haN 0#usize]
  simp only [bind_ok, hl]
  by_cases hal : a.val = l.val
  · have heq : a = l := by scalar_tac
    subst heq
    simp only [↓reduceIte, update_ok s.slot_of _ N hrN, bind_ok]
    obtain ⟨hp', hh'⟩ := heap_of_remove_last hp hh (a := a.val) hln
    obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N C,
        ⟨s.heap, s.slot_of.set (s.heap.val.getD a.val 0#usize) N, s.deadlines, a⟩ = s1 :=
      ⟨_, rfl⟩
    rw [hs1]
    have hP : slotOf s1 = update (slotOf s) (rowAt s a.val) N.val := by
      rw [← hs1]; funext x; unfold slotOf rowAt update; rw [usize_val_set _ _ _ hrN]
    have hH : rowAt s1 = rowAt s := by rw [← hs1]; rfl
    have hD : deadlineOf s1 = deadlineOf s := by rw [← hs1]; rfl
    have hl1 : s1.len = a := by rw [← hs1]
    refine ⟨s1, rfl, ⟨?_, ?_⟩, by rw [← hs1], by rw [hl1]; exact hln, fun x hx => ?_⟩
    · rw [hP, hH, hl1]; exact hp'
    · rw [hD, hH, hl1]; exact hh'
    · rw [hP, hl1]
      unfold update
      by_cases hxa : x = rowAt s a.val
      · simp only [hxa, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false]; omega
      · simp only [hxa, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        constructor
        · intro h1; omega
        · intro h1
          have hrow := indexed_row hp hx h1
          have : slotOf s x ≠ a.val := fun e => hxa (by rw [← hrow, e])
          omega
  · have hne : a ≠ l := fun e => hal (by rw [e])
    have halt : a.val < l.val := by omega
    have hmN : (s.heap.val.getD l.val 0#usize).val < N.val := (hp.2.1 l.val (by omega)).1
    have hfb := fires_before_spec s (s.heap.val.getD l.val 0#usize)
      (s.heap.val.getD a.val 0#usize) hmN hrN
    simp only [hne, ↓reduceIte, index_ok s.heap l hlN 0#usize, bind_ok, hfb,
      update_ok s.slot_of _ N hrN, index_mut_ok s.heap a haN 0#usize,
      index_mut_ok (s.slot_of.set (s.heap.val.getD a.val 0#usize) N) _ hmN 0#usize,
      uncurry_apply_pair]
    obtain ⟨hp1, hup1, hdown1⟩ := heapUp_or_heapDown_of_remove hp hh halt hln
    -- the state after the last slot's row takes slot `a`
    obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N C,
        ⟨s.heap.set a (s.heap.val.getD l.val 0#usize),
          (s.slot_of.set (s.heap.val.getD a.val 0#usize) N).set (s.heap.val.getD l.val 0#usize) a,
          s.deadlines, l⟩ = s1 := ⟨_, rfl⟩
    rw [hs1]
    have hH : rowAt s1 = update (rowAt s) a.val (rowAt s l.val) := by
      rw [← hs1]; funext x; unfold rowAt update; rw [usize_val_set _ _ _ haN]
    have hP : slotOf s1 = update (update (slotOf s) (rowAt s a.val) N.val) (rowAt s l.val) a.val := by
      rw [← hs1]; funext x; unfold slotOf rowAt update; rw [usize_val_set _ _ _ hmN, usize_val_set _ _ _ hrN]
    have hD : deadlineOf s1 = deadlineOf s := by rw [← hs1]; rfl
    have hdl1 : s1.deadlines = s.deadlines := by rw [← hs1]
    have hl1 : s1.len = l := by rw [← hs1]
    have hpres : ∀ x, x < N.val →
        (update (update (slotOf s) (rowAt s a.val) N.val) (rowAt s l.val) a.val x < l.val ↔
          slotOf s x < s.len.val ∧ x ≠ rowAt s a.val) := by
      intro x hx
      have hla : rowAt s l.val ≠ rowAt s a.val := fun e => by
        have := indexed_inj hp (by omega) ha e; omega
      unfold update
      by_cases h1 : x = rowAt s l.val
      · subst h1
        simp only [↓reduceIte, ne_eq, hla, not_false_eq_true, and_true, halt, true_iff]
        rw [(hp.2.1 l.val (by omega)).2]; omega
      · by_cases h2 : x = rowAt s a.val
        · simp only [h2, Ne.symm hla, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false]; omega
        · simp only [h1, h2, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
          constructor
          · intro h3; omega
          · intro h3
            have hrow := indexed_row hp hx h3
            have : slotOf s x ≠ l.val := fun e => h1 (by rw [← hrow, e])
            omega
    by_cases hf : FiresBefore (deadlineOf s) (rowAt s l.val) (rowAt s a.val)
    · have hfd : decide (FiresBefore (deadlineOf s) (s.heap.val.getD l.val 0#usize).val
          (s.heap.val.getD a.val 0#usize).val) = true := decide_eq_true hf
      rw [hfd]; simp only [↓reduceIte]
      obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_up_spec s1 a
        (by rw [hH, hP, hl1]; exact hp1) (by rw [hH, hD, hl1]; exact hup1 hf) (by rw [hl1]; exact halt)
      refine ⟨s', hs', hg', hd'.trans hdl1, by rw [hl', hl1]; exact hln, fun x hx => ?_⟩
      rw [hl', hpr x, hP, hl1]; exact hpres x hx
    · have hfd : decide (FiresBefore (deadlineOf s) (s.heap.val.getD l.val 0#usize).val
          (s.heap.val.getD a.val 0#usize).val) = false := decide_eq_false hf
      rw [hfd]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_down_spec s1 a
        (by rw [hH, hP, hl1]; exact hp1) (by rw [hH, hD, hl1]; exact hdown1 hf)
      refine ⟨s', hs', hg', hd'.trans hdl1, by rw [hl', hl1]; exact hln, fun x hx => ?_⟩
      rw [hl', hpr x, hP, hl1]; exact hpres x hx

theorem arm_spec (s : timers.TimerTable N C) (hg : HeapInv s) (row : Usize) (d : Time) :
    if row.val < N.val then
      if slotOf s row.val < s.len.val ∨ s.len.val < C.val then
       ∃ s', timers.TimerTable.arm s row d = ok (.Ok (), s') ∧ HeapInv s' ∧
        deadlineOf s' = update (deadlineOf s) row.val d.micros.val ∧
        s'.len.val = (if slotOf s row.val < s.len.val then s.len.val else s.len.val + 1) ∧
        ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∨ x = row.val)
      else timers.TimerTable.arm s row d = ok (.Err (.Full row), s)
    else timers.TimerTable.arm s row d = ok (.Err (.OutOfRange row), s) := by
  obtain ⟨hp, hh⟩ := hg
  unfold timers.TimerTable.arm
  by_cases hr : row.val < N.val
  · have hge : ¬ row ≥ N := by scalar_tac
    simp only [hr, ↓reduceIte, hge, index_ok s.slot_of row hr 0#usize, bind_ok]
    by_cases hin : slotOf s row.val < s.len.val
    · simp only [hin, true_or, ↓reduceIte]
      have hlt : s.slot_of.val.getD row.val 0#usize < s.len := (usize_lt _ _).mpr hin
      have hrow : rowAt s (slotOf s row.val) = row.val := indexed_row hp hr hin
      simp only [hlt, ↓reduceIte, index_ok s.deadlines row hr (⟨0#u64⟩ : Time),
        index_mut_ok s.deadlines row hr (⟨0#u64⟩ : Time), bind_ok, uncurry_apply_pair]
      obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N C,
          ⟨s.heap, s.slot_of, s.deadlines.set row d, s.len⟩ = s1 := ⟨_, rfl⟩
      rw [hs1]
      have hD : deadlineOf s1 = update (deadlineOf s) row.val d.micros.val := by
        rw [← hs1]; funext x; unfold deadlineOf update; rw [time_val_set _ _ _ hr]
      have hH : rowAt s1 = rowAt s := by rw [← hs1]; rfl
      have hP : slotOf s1 = slotOf s := by rw [← hs1]; rfl
      have hl1 : s1.len = s.len := by rw [← hs1]
      have hp1 : Indexed N.val s1.len.val (rowAt s1) (slotOf s1) := by rw [hH, hP, hl1]; exact hp
      have hpres : ∀ x, x < N.val → (slotOf s x < s.len.val ↔ slotOf s x < s.len.val ∨ x = row.val) := by
        intro x _
        constructor
        · exact .inl
        · rintro (h | h)
          · exact h
          · rw [h]; exact hin
      by_cases hv : d.micros.val < deadlineOf s row.val
      · have hdl : d.micros < (s.deadlines.val.getD row.val (⟨0#u64⟩ : Time)).micros := (time_lt _ _).mpr hv
        simp only [hdl, ↓reduceIte]
        have hu := heapUp_of_earlier hp hh (a := slotOf s row.val) hin (v := d.micros.val)
          (by rw [hrow]; exact hv)
        rw [hrow] at hu
        obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_up_spec s1
          (s.slot_of.val.getD row.val 0#usize) hp1 (by rw [hD, hH, hl1]; exact hu)
          (by rw [hl1]; exact hin)
        refine ⟨s', by rw [hs', bind_ok], hg', ?_, ?_, fun x hx => ?_⟩
        · rw [← hD]; unfold deadlineOf; rw [hd']
        · rw [hl', hl1]
        · rw [hl', hpr x, hP, hl1]; exact hpres x hx
      · have hdl : ¬ d.micros < (s.deadlines.val.getD row.val (⟨0#u64⟩ : Time)).micros := fun h =>
          hv ((time_lt _ _).mp h)
        simp only [hdl, ↓reduceIte]
        have hdn := heapDown_of_later hp hh (a := slotOf s row.val) hin (v := d.micros.val)
          (by rw [hrow]; omega)
        rw [hrow] at hdn
        obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_down_spec s1
          (s.slot_of.val.getD row.val 0#usize) hp1 (by rw [hD, hH, hl1]; exact hdn)
        refine ⟨s', by rw [hs', bind_ok], hg', ?_, ?_, fun x hx => ?_⟩
        · rw [← hD]; unfold deadlineOf; rw [hd']
        · rw [hl', hl1]
        · rw [hl', hpr x, hP, hl1]; exact hpres x hx
    · have hlt : ¬ s.slot_of.val.getD row.val 0#usize < s.len := fun h => hin ((usize_lt _ _).mp h)
      simp only [hin, false_or]
      by_cases hcap : s.len.val < C.val
      · have hcap' : ¬ s.len ≥ C := by scalar_tac
        simp only [hcap, ↓reduceIte]
        have hnN : s.len.val < N.val := indexed_len_lt hp hr hin
        obtain ⟨n1, hn1, hn1v⟩ :=
          ok_of_spec (Usize.add_spec (x := s.len) (y := 1#usize) (by scalar_tac))
        rw [one_val] at hn1v
        simp only [hlt, hcap', ↓reduceIte, update_ok s.heap s.len row hnN,
          update_ok s.slot_of row s.len hr, update_ok s.deadlines row d hr, bind_ok, hn1]
        obtain ⟨hp1, hu1⟩ := heapUp_of_append hp hh hr hin (v := d.micros.val)
        obtain ⟨s1, hs1⟩ : ∃ s1 : timers.TimerTable N C,
            ⟨s.heap.set s.len row, s.slot_of.set row s.len, s.deadlines.set row d, n1⟩ = s1 :=
          ⟨_, rfl⟩
        rw [hs1]
        have hH : rowAt s1 = update (rowAt s) s.len.val row.val := by
          rw [← hs1]; funext x; unfold rowAt update; rw [usize_val_set _ _ _ hnN]
        have hP : slotOf s1 = update (slotOf s) row.val s.len.val := by
          rw [← hs1]; funext x; unfold slotOf update; rw [usize_val_set _ _ _ hr]
        have hD : deadlineOf s1 = update (deadlineOf s) row.val d.micros.val := by
          rw [← hs1]; funext x; unfold deadlineOf update; rw [time_val_set _ _ _ hr]
        have hl1 : s1.len.val = s.len.val + 1 := by rw [← hs1]; exact hn1v
        obtain ⟨s', hs', hg', hd', hl', hpr⟩ := sift_up_spec s1 s.len
          (by rw [hH, hP, hl1]; exact hp1) (by rw [hH, hD, hl1]; exact hu1) (by rw [hl1]; omega)
        refine ⟨s', by rw [hs', bind_ok], hg', ?_, ?_, fun x hx => ?_⟩
        · rw [← hD]; unfold deadlineOf; rw [hd']
        · rw [hl', hl1]
        · rw [hl', hpr x, hP, hl1]
          unfold update
          by_cases hxr : x = row.val
          · simp [hxr]
          · simp only [hxr, ↓reduceIte, or_false]
            constructor
            · intro h1
              rcases hp.2.2 x hx with h2 | h2
              · exact h2.1
              · omega
            · intro h1; omega
      · have hcap' : s.len ≥ C := by scalar_tac
        simp only [hcap, hlt, hcap', ↓reduceIte]
  · have hge : row ≥ N := by scalar_tac
    simp [hr, hge]
theorem cancel_spec (s : timers.TimerTable N C) (hg : HeapInv s) (row : Usize) :
    ∃ s', timers.TimerTable.cancel s row = ok s' ∧ HeapInv s' ∧ s'.deadlines = s.deadlines ∧
      s'.len.val = (if row.val < N.val ∧ slotOf s row.val < s.len.val then s.len.val - 1 else s.len.val) ∧
      ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ row.val) := by
  unfold timers.TimerTable.cancel
  rw [holds_spec, bind_ok]
  by_cases hc : row.val < N.val ∧ slotOf s row.val < s.len.val
  · simp only [hc, and_self, decide_true, ↓reduceIte, index_ok s.slot_of row hc.1 0#usize, bind_ok]
    obtain ⟨s', hs', hg', hd', hl', hpr⟩ := remove_spec s hg _ hc.2
    refine ⟨s', hs', hg', hd', by omega, fun x hx => ?_⟩
    rw [hpr x hx]
    have : rowAt s (slotOf s row.val) = row.val := indexed_row hg.1 hc.1 hc.2
    unfold slotOf at this
    rw [this]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s, rfl, hg, rfl, rfl, fun x hx => ?_⟩
    constructor
    · intro h
      refine ⟨h, fun e => hc ⟨e ▸ hx, e ▸ h⟩⟩
    · exact fun h => h.1

theorem pop_due_spec (s : timers.TimerTable N C) (hg : HeapInv s) (now : Time) :
    (s.len.val = 0 → timers.TimerTable.pop_due s now = ok (none, s)) ∧
    (0 < s.len.val → now.micros.val < deadlineOf s (rowAt s 0) → timers.TimerTable.pop_due s now = ok (none, s)) ∧
    (0 < s.len.val → deadlineOf s (rowAt s 0) ≤ now.micros.val →
      ∃ (s' : timers.TimerTable N C) (r : Usize) (t : Time), timers.TimerTable.pop_due s now = ok (some (r, t), s') ∧
        r.val = rowAt s 0 ∧ t.micros.val = deadlineOf s (rowAt s 0) ∧ HeapInv s' ∧ s'.deadlines = s.deadlines ∧
        s'.len.val + 1 = s.len.val ∧
        ∀ x, x < N.val → (slotOf s' x < s'.len.val ↔ slotOf s x < s.len.val ∧ x ≠ rowAt s 0)) := by
  have h0N : ∀ (_ : 0 < s.len.val), (0#usize).val < N.val := fun h => by
    rw [zero_val]; exact Nat.lt_of_lt_of_le h hg.1.1
  refine ⟨fun h => ?_, fun h hlt => ?_, fun h hle => ?_⟩
  · have : s.len = 0#usize := by scalar_tac
    simp [timers.TimerTable.pop_due, this]
  · have hne : s.len ≠ 0#usize := fun e => by rw [e] at h; exact absurd h (by decide)
    have hrN : (s.heap.val.getD (0#usize).val 0#usize).val < N.val := (hg.1.2.1 0 h).1
    have hgt : (s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val (⟨0#u64⟩ : Time)).micros > now.micros := (time_lt _ _).mpr hlt
    simp only [timers.TimerTable.pop_due, hne, ↓reduceIte, index_ok s.heap _ (h0N h) 0#usize,
      bind_ok, index_ok s.deadlines _ hrN (⟨0#u64⟩ : Time), hgt]
  · have hne : s.len ≠ 0#usize := fun e => by rw [e] at h; exact absurd h (by decide)
    have hle0 : (s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val
        (⟨0#u64⟩ : Time)).micros.val ≤ now.micros.val := hle
    have hrN : (s.heap.val.getD (0#usize).val 0#usize).val < N.val := (hg.1.2.1 0 h).1
    have hgt : ¬ (s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val
        (⟨0#u64⟩ : Time)).micros > now.micros := fun e => absurd ((time_lt _ _).mp e) (by omega)
    obtain ⟨s', hs', hg', hd', hl', hpr⟩ := remove_spec s hg 0#usize h
    refine ⟨s', s.heap.val.getD (0#usize).val 0#usize,
      s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val (⟨0#u64⟩ : Time), ?_, rfl, rfl, hg', hd', hl', hpr⟩
    simp only [timers.TimerTable.pop_due, hne, ↓reduceIte, index_ok s.heap _ (h0N h) 0#usize,
      bind_ok, index_ok s.deadlines _ hrN (⟨0#u64⟩ : Time), hgt, hs']

theorem next_deadline_spec (s : timers.TimerTable N C) (hg : HeapInv s) :
    ∃ r, timers.TimerTable.next_deadline s = ok r ∧
      r.map (fun t : Time => t.micros.val) = if s.len.val = 0 then none else some (deadlineOf s (rowAt s 0)) := by
  by_cases h : s.len.val = 0
  · have : s.len = 0#usize := by scalar_tac
    exact ⟨none, by simp [timers.TimerTable.next_deadline, this], by simp [h]⟩
  · have hne : s.len ≠ 0#usize := fun e => h (by rw [e]; rfl)
    have h0 : (0#usize).val < N.val := by rw [zero_val]; have := hg.1.1; omega
    have hrN : (s.heap.val.getD (0#usize).val 0#usize).val < N.val :=
      (hg.1.2.1 0 (Nat.pos_of_ne_zero h)).1
    refine ⟨some (s.deadlines.val.getD (s.heap.val.getD (0#usize).val 0#usize).val (⟨0#u64⟩ : Time)), by simp only [timers.TimerTable.next_deadline, hne, ↓reduceIte,
      index_ok s.heap _ h0 0#usize, bind_ok, index_ok s.deadlines _ hrN (⟨0#u64⟩ : Time)], ?_⟩
    simp only [Option.map_some, h, ↓reduceIte]; rfl

theorem deadline_spec (s : timers.TimerTable N C) (row : Usize) :
    ∃ r, timers.TimerTable.deadline s row = ok r ∧
      r.map (fun t : Time => t.micros.val) =
        if row.val < N.val ∧ slotOf s row.val < s.len.val then some (deadlineOf s row.val) else none := by
  unfold timers.TimerTable.deadline
  rw [holds_spec, bind_ok]
  by_cases hc : row.val < N.val ∧ slotOf s row.val < s.len.val
  · refine ⟨some (s.deadlines.val.getD row.val (⟨0#u64⟩ : Time)), by simp only [hc, and_self, decide_true, ↓reduceIte,
      index_ok s.deadlines row hc.1 (⟨0#u64⟩ : Time), bind_ok], ?_⟩
    simp only [Option.map_some, hc, and_self, ↓reduceIte]; rfl
  · exact ⟨none, by simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte], by simp [hc]⟩

theorem arm_error_clone_spec (e : timers.TimerArmError) :
    timers.TimerArmError.Insts.CoreCloneClone.clone e = ok e := by rfl

theorem arm_error_eq_spec (a b : timers.TimerArmError) :
    ∃ r, timers.TimerArmError.Insts.CoreCmpPartialEqTimerArmError.eq a b = ok r ∧ (r = true ↔ a = b) := by
  unfold timers.TimerArmError.Insts.CoreCmpPartialEqTimerArmError.eq
  cases a <;> cases b <;>
    simp [timers.TimerArmError.read_discriminant, lift, core.cmp.impls.PartialEqUsize.eq]

theorem arm_error_assert_fields_are_eq_spec (e : timers.TimerArmError) :
    timers.TimerArmError.Insts.CoreCmpEq.assert_fields_are_eq e = ok () := by rfl


end TimersProofs
