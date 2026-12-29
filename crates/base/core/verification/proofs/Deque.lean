module

public import FictionetCore
public import Table
public import Queue
import all FictionetCore.Groups.deque_Deque_new_closure
import all FictionetCore.Groups.deque_Deque_clear
import all FictionetCore.Groups.deque_Deque_get
import all FictionetCore.Groups.deque_Deque_impl_len
import all FictionetCore.Groups.deque_Deque_new
import all FictionetCore.Groups.deque_Deque_pop_front
import all FictionetCore.Groups.deque_Deque_push_back
import all FictionetCore.Groups.deque_Deque_push_front
import all FictionetCore.Groups.deque_Deque_slot
import FictionetCore.Groups.deque_Deque_new_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeOption_call_once

@[expose] public section

/-! # The fixed double-ended queue

Theorems about the Aeneas translation of `crates/base/core/src/deque.rs`, one
per translated function, for every input. A deque `d` holds the list `xs`
when `Holds d xs`: its count is `xs.length`, at most `N`, its head is a slot
when there are slots, and item `k` of `xs` sits in slot `pos N d.head k`
(core's `QueueProofs.pos`: counting on from the head, wrapping once). Slots
outside the held window are never read, so nothing is said about them. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open QueueProofs (pos)

namespace DequeProofs

variable {T : Type} {N : Usize}

def Holds (d : deque.Deque T N) (xs : List T) : Prop :=
  d.len.val = xs.length ∧ xs.length ≤ N.val ∧ (0 < N.val → d.head.val < N.val) ∧
    ∀ k (hk : k < xs.length), d.slots.val[pos N.val d.head.val k]? = some (some xs[k])

theorem slots_length (d : deque.Deque T N) : d.slots.val.length = N.val := d.slots.property

theorem pos_lt {n h k : Nat} (hh : h < n) (hk : k < n) : pos n h k < n := by
  unfold pos; split <;> omega

theorem new_spec (T : Type) (N : Usize) :
    ∃ d, deque.Deque.new T N = ok d ∧ Holds d [] := by
  unfold deque.Deque.new
  have hs := core.array.from_fn.spec N
    (deque.Deque.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N) ()
    (fun _ _ => True) (fun _ (o : Option T) => o = none) trivial
    (fun i g _ _ => by
      simp [deque.Deque.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
  obtain ⟨a, ha, _⟩ := ok_of_spec hs
  exact ⟨{ slots := a, head := 0#usize, len := 0#usize }, by simp [ha],
    rfl, by simp, fun h => by simpa using h, fun k hk => by simp at hk⟩

theorem len_spec (d : deque.Deque T N) (xs : List T) (h : Holds d xs) :
    ∃ n, deque.Deque.impl.len d = ok n ∧ n.val = xs.length := ⟨d.len, rfl, h.1⟩

theorem slot_spec (d : deque.Deque T N) (k : Usize) (hh : d.head.val < N.val)
    (_hk : k.val < N.val) : ∃ s, deque.Deque.slot d k = ok s ∧ s.val = pos N.val d.head.val k.val := by
  unfold deque.Deque.slot
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := d.head) (by omega))
  simp only [hroom, bind_ok]
  by_cases hr : k < room
  · have hrv : k.val < room.val := (UScalar.lt_equiv _ _).mp hr
    obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := d.head) (y := k) (by scalar_tac))
    refine ⟨s, by simp [hr, hs], ?_⟩
    rw [hsv]; unfold pos; split <;> omega
  · have hrv : ¬ k.val < room.val := fun h' => hr ((UScalar.lt_equiv _ _).mpr h')
    obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := k) (y := room) (by omega))
    refine ⟨s, by simp [hr, hs], ?_⟩
    rw [hsv.1]; unfold pos; split <;> omega

theorem update_set (a : Array (Option T) N) (i : Usize) (x : Option T) (hi : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.update, List.getElem?_eq_getElem hl]
  rfl

theorem set_update (a : Array (Option T) N) (i : Usize) (v x : Option T) (hi : i.val < N.val) :
    Array.update (a.set i v) i x = ok (a.set i x) := by
  rw [update_set _ _ _ hi]
  congr 1
  simp only [Array.eq_iff, Array.set_val_eq, List.set_set]

theorem index_set (a : Array (Option T) N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

/-- `push_back` puts the item after the back item, or, on a full deque,
hands it back and leaves the deque as it was. -/
theorem push_back_spec (d : deque.Deque T N) (xs : List T) (h : Holds d xs) (item : T) :
    ∃ r d', deque.Deque.push_back d item = ok (r, d') ∧
      ((xs.length < N.val ∧ r = .Ok () ∧ Holds d' (xs ++ [item])) ∨
       (N.val ≤ xs.length ∧ r = .Err item ∧ d' = d)) := by
  obtain ⟨hl, hle, hhead, hslots⟩ := h
  unfold deque.Deque.push_back
  by_cases hfull : N.val ≤ xs.length
  · have hge : d.len ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [hge, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨hfull, rfl, rfl⟩⟩
  · have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hng : ¬ d.len ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hhg : ¬ d.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    obtain ⟨slot, hslot, hslotv⟩ := slot_spec d d.len hh (by omega)
    have hlt : slot.val < N.val := by rw [hslotv]; exact pos_lt hh (by omega)
    have hlt' : slot < N := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := d.len) (y := 1#usize) (by scalar_tac))
    simp only [hng, hhg, ↓reduceIte, hslot, bind_ok, massert, hlt']
    simp only [Array.index_mut_usize, index_set _ _ hlt, bind_tc_ok, bind_ok]
    refine ⟨.Ok (), { d with slots := d.slots.set slot (some item), len := i },
      by simp [set_update _ _ _ _ hlt, hi], Or.inl ⟨by omega, rfl, ?_⟩⟩
    refine ⟨by simp [hiv, hl], by simp; omega, fun _ => hh, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    simp only [Array.set_val_eq]
    by_cases hkl : k = xs.length
    · subst hkl
      have e : pos N.val d.head.val xs.length = slot.val := by rw [hslotv, hl]
      rw [e, List.getElem?_set_self (by rw [slots_length]; exact hlt)]
      simp
    · have hk' : k < xs.length := by omega
      have hne : slot.val ≠ pos N.val d.head.val k := by
        rw [hslotv, hl]; unfold pos; split <;> split <;> omega
      rw [List.getElem?_set_ne hne, hslots k hk', List.getElem_append_left hk']

/-- `push_front` puts the item before the front item, or, on a full deque,
hands it back and leaves the deque as it was. -/
theorem push_front_spec (d : deque.Deque T N) (xs : List T) (h : Holds d xs) (item : T) :
    ∃ r d', deque.Deque.push_front d item = ok (r, d') ∧
      ((xs.length < N.val ∧ r = .Ok () ∧ Holds d' (item :: xs)) ∨
       (N.val ≤ xs.length ∧ r = .Err item ∧ d' = d)) := by
  obtain ⟨hl, hle, hhead, hslots⟩ := h
  unfold deque.Deque.push_front
  by_cases hfull : N.val ≤ xs.length
  · have hge : d.len ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [hge, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨hfull, rfl, rfl⟩⟩
  · have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hng : ¬ d.len ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hhg : ¬ d.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    -- The slot before the head, wrapping at the start.
    have hat : ∃ s : Usize, (if d.head = 0#usize then N - 1#usize else d.head - 1#usize) = ok s ∧
        s.val < N.val ∧ pos N.val s.val 0 = s.val ∧
        ∀ k, k < N.val - 1 → pos N.val s.val (k + 1) = pos N.val d.head.val k := by
      by_cases hz : d.head = 0#usize
      · have hz' : d.head.val = 0 := by rw [hz]; rfl
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := 1#usize) (by scalar_tac))
        have hsv' : s.val = N.val - 1 := by rw [hsv.1]; rfl
        refine ⟨s, by simp [hz, hs], by omega, by unfold pos; split <;> omega, fun k hk => ?_⟩
        rw [hz', hsv']; unfold pos; split <;> split <;> omega
      · have hz' : d.head.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
        obtain ⟨s, hs, hsv⟩ :=
          ok_of_spec (Usize.sub_spec (x := d.head) (y := 1#usize) (by scalar_tac))
        have hsv' : s.val = d.head.val - 1 := by rw [hsv.1]; rfl
        refine ⟨s, by simp [hz, hs], by omega, by unfold pos; split <;> omega, fun k hk => ?_⟩
        rw [hsv']; unfold pos; split <;> split <;> omega
    obtain ⟨s, hat, hsN, hs0, hsnext⟩ := hat
    have hlt' : s < N := (UScalar.lt_equiv _ _).mpr hsN
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := d.len) (y := 1#usize) (by scalar_tac))
    simp only [hng, hhg, ↓reduceIte, hat, bind_ok, massert, hlt']
    simp only [Array.index_mut_usize, index_set _ _ hsN, bind_tc_ok, bind_ok]
    refine ⟨.Ok (), { slots := d.slots.set s (some item), head := s, len := i },
      by simp [set_update _ _ _ _ hsN, hi], Or.inl ⟨by omega, rfl, ?_⟩⟩
    refine ⟨by simp [hiv, hl], by simp; omega, fun _ => hsN, fun k hk => ?_⟩
    simp only [Array.set_val_eq]
    cases k with
    | zero =>
      rw [hs0, List.getElem?_set_self (by rw [slots_length]; exact hsN)]
      simp
    | succ k =>
      simp only [List.length_cons] at hk
      have hk' : k < xs.length := by omega
      rw [hsnext k (by omega)]
      have hne : s.val ≠ pos N.val d.head.val k := by
        rw [← hsnext k (by omega)]; unfold pos; split <;> omega
      rw [List.getElem?_set_ne hne, hslots k hk']
      simp

/-- `get k` is item `k` of the held list, when there is one. -/
theorem get_spec (d : deque.Deque T N) (xs : List T) (h : Holds d xs) (k : Usize) :
    deque.Deque.get d k = ok xs[k.val]? := by
  obtain ⟨hl, hle, hhead, hslots⟩ := h
  unfold deque.Deque.get
  by_cases hk : k ≥ d.len
  · have hkv : xs.length ≤ k.val := by have := (UScalar.le_equiv _ _).mp hk; omega
    simp [hk, List.getElem?_eq_none hkv]
  · have hkv : k.val < xs.length := by
      have : ¬ d.len.val ≤ k.val := fun h' => hk ((UScalar.le_equiv _ _).mpr h'); omega
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hhg : ¬ d.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    obtain ⟨slot, hslot, hslotv⟩ := slot_spec d k hh (by omega)
    have hlt : slot.val < d.slots.val.length := by
      rw [slots_length, hslotv]; exact pos_lt hh (by omega)
    have hval : d.slots.val[slot.val] = some xs[k.val] := by
      have := hslots k.val hkv
      rw [← hslotv, List.getElem?_eq_getElem hlt] at this
      simpa using this
    have hidx : Array.index_usize d.slots slot = ok (some xs[k.val]) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlt, hval]
    simp [hk, hhg, hslot, hidx, List.getElem?_eq_getElem hkv]

/-- `pop_front` takes out the front item, or nothing from an empty deque. -/
theorem pop_front_spec (d : deque.Deque T N) (xs : List T) (h : Holds d xs) :
    ∃ d', deque.Deque.pop_front d = ok (xs.head?, d') ∧ Holds d' xs.tail := by
  unfold deque.Deque.pop_front
  cases xs with
  | nil =>
    have hl := h.1
    have hz : d.len = 0#usize := by scalar_tac
    simp only [hz, ↓reduceIte]
    exact ⟨d, rfl, h⟩
  | cons x rest =>
    obtain ⟨hl, hle, hhead, hslots⟩ := h
    simp only [List.length_cons] at hl hle
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hnz : ¬ d.len = 0#usize := by
      intro hz
      have : d.len.val = 0 := by rw [hz]; rfl
      omega
    have hng : ¬ d.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hhl : d.head.val < d.slots.val.length := by rw [slots_length]; exact hh
    have hidx : Array.index_usize d.slots d.head = ok d.slots.val[d.head.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hhl]
    have hfirst : d.slots.val[d.head.val] = some x := by
      have := hslots 0 (by simp)
      have hp0 : pos N.val d.head.val 0 = d.head.val := by unfold pos; split <;> omega
      rw [hp0, List.getElem?_eq_getElem hhl] at this
      simpa using this
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := d.head) (y := 1#usize) (by scalar_tac))
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.sub_spec (x := d.len) (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    rw [h1v] at hiv
    have hev' : e.val = d.len.val - 1 := by rw [hev.1, h1v]
    have hnew : ∃ h1 : Usize, (if i ≥ N then ok 0#usize else ok i) = ok h1 ∧
        h1.val = pos N.val d.head.val 1 := by
      by_cases hw : i ≥ N
      · have hwv : N.val ≤ i.val := (UScalar.le_equiv _ _).mp hw
        refine ⟨0#usize, by simp [hw], ?_⟩
        have h0 : (0#usize).val = 0 := rfl
        rw [h0]; unfold pos; split <;> omega
      · have hwv : ¬ N.val ≤ i.val := fun h' => hw ((UScalar.le_equiv _ _).mpr h')
        refine ⟨i, by simp [hw], ?_⟩
        unfold pos; split <;> omega
    obtain ⟨h1, hh1, hh1v⟩ := hnew
    simp only [hnz, hng, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
      core.option.Option.take, hfirst, hi, hh1, he, List.head?_cons, List.tail_cons]
    refine ⟨_, rfl, by show e.val = rest.length; omega, by show rest.length ≤ N.val; omega,
      fun _ => ?_, fun k hk => ?_⟩
    · rw [hh1v]; unfold pos; split <;> omega
    · simp only [Array.set_val_eq]
      have hk' : k + 1 < (x :: rest).length := by simp; omega
      have hp : pos N.val h1.val k = pos N.val d.head.val (k + 1) := by
        rw [hh1v]; unfold pos; split <;> split <;> split <;> omega
      have hne : d.head.val ≠ pos N.val d.head.val (k + 1) := by
        unfold pos; split <;> omega
      rw [hp, List.getElem?_set_ne hne, hslots (k + 1) hk']
      simp

theorem clear_spec (d : deque.Deque T N) :
    ∃ d', deque.Deque.clear d = ok d' ∧ Holds d' [] :=
  ⟨_, rfl, rfl, by simp, fun hN => by simpa using hN, fun k hk => by simp at hk⟩

/-- A deque holds one list. -/
theorem holds_unique (d : deque.Deque T N) (xs ys : List T) (hx : Holds d xs) (hy : Holds d ys) :
    xs = ys := by
  have hl : xs.length = ys.length := by rw [← hx.1, ← hy.1]
  apply List.ext_getElem hl
  intro k h1 h2
  have := (hx.2.2.2 k h1).symm.trans (hy.2.2.2 k h2)
  simpa using this

end DequeProofs
