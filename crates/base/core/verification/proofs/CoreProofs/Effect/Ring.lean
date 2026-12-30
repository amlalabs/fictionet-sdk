module

public import FictionetCore
public import Queue
public import StorageLaws
import Table
import OctetsProofs
import all FictionetCore.Groups.queue_Ring
import all FictionetCore.Groups.queue_Ring_at
import all FictionetCore.Groups.queue_Ring_capacity
import all FictionetCore.Groups.queue_Ring_impl_len
import all FictionetCore.Groups.queue_Ring_new_loop_body
import all FictionetCore.Groups.queue_Ring_pop
import all FictionetCore.Groups.queue_Ring_push

@[expose] public section

/-! # The queue over slots a program brings

`queue.Ring` of `crates/base/core/src/queue.rs`, for every lawful memory of its
slots. `Holds r N q xs`: `q` has `N` slots, read through `r`, and holds the
list `xs`, oldest first. Item `k` sits in slot `QueueProofs.pos N q.head k`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open QueueProofs (pos)
open Machines.Storage (SliceLawful)

namespace RingProofs

variable {T S : Type} {r : core.convert.AsRef S (Slice (Option T))}
  {m : core.convert.AsMut S (Slice (Option T))}

/-- The ring `q` has `N` slots and holds `xs`, oldest first. -/
def Holds (r : core.convert.AsRef S (Slice (Option T))) (N : Nat) (q : queue.Ring T S)
    (xs : List T) : Prop :=
  ∃ rows : Slice (Option T), r.as_ref q.slots = ok rows ∧ rows.val.length = N ∧
    q.len.val = xs.length ∧ xs.length ≤ N ∧ (0 < N → q.head.val < N) ∧
    ∀ k (hk : k < xs.length), rows.val[pos N q.head.val k]? = some (some xs[k])

theorem Holds.length_le {N : Nat} {q : queue.Ring T S} {xs : List T} (h : Holds r N q xs) :
    xs.length ≤ N := by
  obtain ⟨_, _, _, _, fits, _⟩ := h
  exact fits

theorem len_spec {N : Nat} {q : queue.Ring T S} {xs : List T} (h : Holds r N q xs) :
    ∃ n, queue.Ring.impl.len r m q = ok n ∧ n.val = xs.length := by
  obtain ⟨_, _, _, count, _⟩ := h
  exact ⟨q.len, rfl, count⟩

private theorem new_loop_length (n : Nat) : ∀ (rows : Slice (Option T)) (i : Usize),
    rows.val.length - i.val = n →
      ∃ out, queue.Ring.new_loop rows i = ok out ∧ out.val.length = rows.val.length := by
  induction n with
  | zero =>
    intro rows i left
    refine ⟨rows, ?_, rfl⟩
    unfold queue.Ring.new_loop
    rw [loop]
    simp [queue.Ring.new_loop.body, show ¬ i < Slice.len rows by scalar_tac]
  | succ n ih =>
    intro rows i left
    have inside : i.val < rows.val.length := by omega
    obtain ⟨j, add, next⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨out, run, same⟩ := ih (rows.set i none) j (by simp; scalar_tac)
    refine ⟨out, ?_, by simpa using same⟩
    have step : queue.Ring.new_loop.body rows i = ok (.cont (rows.set i none, j)) := by
      simp [queue.Ring.new_loop.body, show i < Slice.len rows by scalar_tac, Slice.index_mut_usize,
        Slice.index_usize, List.getElem?_eq_getElem inside, core.option.Option.take, add]
    unfold queue.Ring.new_loop at run ⊢
    rw [loop]
    simpa only [step, bind_ok] using run

/-- `new` gives an empty ring on every slot of the memory. -/
theorem new_spec (law : SliceLawful r m) {slots : S} {rows : Slice (Option T)}
    (view : r.as_ref slots = ok rows) :
    ∃ q, queue.Ring.new r m slots = ok q ∧ Holds r rows.val.length q [] := by
  obtain ⟨s, back, read, write, kept⟩ := law slots
  obtain rfl : s = rows := by simpa [read] using view
  obtain ⟨out, run, same⟩ := new_loop_length _ s 0#usize rfl
  refine ⟨{ slots := back out, head := 0#usize, len := 0#usize, marker := () }, ?_,
    out, kept out (by simpa [Slice.length] using same), same, rfl, by simp, fun h => by simpa using h,
    fun k hk => absurd hk (by simp)⟩
  unfold queue.Ring.new
  simp only [write, bind_ok, uncurry_apply_pair, run]

/-- The slot `index` places after the oldest. -/
private theorem at_spec {N : Nat} {q : queue.Ring T S} {rows : Slice (Option T)}
    (view : r.as_ref q.slots = ok rows) (size : rows.val.length = N) (head : q.head.val < N)
    (index : Usize) :
    ∃ slot, queue.Ring.at r m q index = ok slot ∧ slot.val = pos N q.head.val index.val := by
  unfold queue.Ring.at queue.Ring.capacity
  let room := core.num.Usize.saturating_sub rows.len q.head
  have left : room.val = rows.len.val - q.head.val :=
    OctetsProofs.usize_saturating_sub_val _ _
  simp only [view, bind_ok, lift]
  by_cases before : index < room
  · obtain ⟨slot, add, value⟩ := ok_of_spec
      (Usize.add_spec (x := q.head) (y := index) (by scalar_tac))
    exact ⟨slot, (ite_eq_left before).trans add, by unfold pos; split <;> scalar_tac⟩
  · obtain ⟨slot, sub, value⟩ := ok_of_spec
      (Usize.sub_spec (x := index) (y := room) (by scalar_tac))
    exact ⟨slot, (ite_eq_right before).trans sub, by unfold pos; split <;> scalar_tac⟩

/-- `push` puts the item after the newest, or, on a full ring, hands it back
and leaves the ring as it was. -/
theorem push_spec (law : SliceLawful r m) {N : Nat} {q : queue.Ring T S} {xs : List T}
    (h : Holds r N q xs) (item : T) :
    ∃ a q', queue.Ring.push r m q item = ok (a, q') ∧
      ((xs.length < N ∧ a = .Ok () ∧ Holds r N q' (xs ++ [item])) ∨
       (N ≤ xs.length ∧ a = .Err item ∧ q' = q)) := by
  obtain ⟨rows, view, size, count, fits, head, items⟩ := h
  obtain ⟨s, back, read, write, kept⟩ := law q.slots
  obtain rfl : s = rows := by simpa [read] using view
  have capacity : queue.Ring.capacity r m q = ok (Slice.len s) := by
    simp [queue.Ring.capacity, view]
  unfold queue.Ring.push
  by_cases full : N ≤ xs.length
  · exact ⟨.Err item, q, by simp [capacity, show s.val.length ≤ q.len.val by omega],
      .inr ⟨full, rfl, rfl⟩⟩
  · obtain ⟨slot, found, place⟩ := at_spec (m := m) view size (head (by omega)) q.len
    have inside : slot.val < s.val.length := by rw [place]; unfold pos; split <;> omega
    obtain ⟨next, add, counted⟩ := ok_of_spec
      (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    refine ⟨.Ok (), { q with slots := back (s.set slot (some item)), len := next }, ?_,
      .inl ⟨by omega, rfl, s.set slot (some item), kept _ (by simp [Slice.length]), by simpa using size,
        by simp; scalar_tac, by simp; omega, head, fun k hk => ?_⟩⟩
    · simp [capacity, show ¬ s.val.length ≤ q.len.val by omega, found, write,
        show ¬ s.val.length ≤ slot.val by omega, Slice.index_mut_usize, Slice.index_usize,
        Slice.update, List.getElem?_eq_getElem inside, add]
      rfl
    · simp only [List.length_append, List.length_singleton] at hk
      rw [Slice.set_val_eq]
      by_cases newest : k = xs.length
      · subst newest
        rw [count] at place
        simp [← place, List.getElem?_set_self inside]
      · have other : slot.val ≠ pos N q.head.val k := by
          rw [place]; unfold pos; split <;> split <;> omega
        rw [List.getElem?_set_ne other, items k (by omega), List.getElem_append_left]

/-- `pop` leaves an empty ring as it was. -/
theorem pop_nil {N : Nat} {q : queue.Ring T S} (h : Holds r N q []) :
    queue.Ring.pop r m q = ok (none, q) := by
  have empty : q.len = 0#usize := by
    obtain ⟨_, _, _, count, _⟩ := h
    scalar_tac
  simp [queue.Ring.pop, empty]

/-- `pop` takes out the oldest item, or nothing from an empty ring. -/
theorem pop_spec (law : SliceLawful r m) {N : Nat} {q : queue.Ring T S} {xs : List T}
    (h : Holds r N q xs) :
    ∃ q', queue.Ring.pop r m q = ok (xs.head?, q') ∧ Holds r N q' xs.tail := by
  cases xs with
  | nil => exact ⟨q, pop_nil h, h⟩
  | cons x rest =>
    obtain ⟨rows, view, size, count, fits, head, items⟩ := h
    obtain ⟨s, back, read, write, kept⟩ := law q.slots
    obtain rfl : s = rows := by simpa [read] using view
    simp only [List.length_cons] at count fits
    have start := head (by omega)
    have inside : q.head.val < s.val.length := by omega
    have first : s.val[q.head.val]? = some (some x) := by
      have := items 0 (by simp)
      rwa [show pos N q.head.val 0 = q.head.val by unfold pos; split <;> omega] at this
    obtain ⟨on, add, after⟩ := ok_of_spec
      (Usize.add_spec (x := q.head) (y := 1#usize) (by scalar_tac))
    obtain ⟨less, sub, left⟩ := ok_of_spec
      (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    obtain ⟨front, wrap, moved⟩ : ∃ front : Usize,
        (if on.val < s.val.length then ok on else ok 0#usize) = ok front ∧
          front.val = pos N q.head.val 1 := by
      by_cases more : on.val < s.val.length
      · exact ⟨on, by simp [more], by unfold pos; split <;> scalar_tac⟩
      · exact ⟨0#usize, by simp [more], by unfold pos; split <;> scalar_tac⟩
    refine ⟨{ q with slots := back (s.set q.head none), head := front, len := less }, ?_,
      s.set q.head none, kept _ (by simp [Slice.length]), by simpa using size, by simp; scalar_tac,
      by simp; omega, fun _ => by rw [moved]; unfold pos; split <;> omega, fun k hk => ?_⟩
    · unfold queue.Ring.pop
      simp [show ¬ q.len = 0#usize by scalar_tac, write,
        show ¬ s.val.length ≤ q.head.val by omega, Slice.index_mut_usize, Slice.index_usize, first,
        core.option.Option.take, add, sub, wrap]
    · simp only [List.tail_cons] at hk ⊢
      have along : pos N front.val k = pos N q.head.val (k + 1) := by
        rw [moved]; unfold pos; split <;> split <;> split <;> omega
      have other : q.head.val ≠ pos N q.head.val (k + 1) := by unfold pos; split <;> omega
      rw [Slice.set_val_eq, along, List.getElem?_set_ne other, items (k + 1) (by simpa using hk)]
      simp

end RingProofs
