import FictionetEngineSsh.Groups.ring_Ring_clear_loop
import FictionetEngineSsh.Groups.ring_Ring_new
import FictionetEngineSsh.Groups.ring_Ring_push
import FictionetEngineSsh.Groups.ring_Ring_pop
import FictionetEngineSsh.Groups.ring_Ring_front
import ReceiveBufferProofs.Core
import ReceiveBufferFacts

/-! # The server's transport and output rings, oldest item first -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferFacts (pos HeadOk pos_lt pos_inj pos_pos)
open TableProofs (ok_of_spec)
open ReceiveBufferProofs (bind_ok_inv)

namespace SshEngine

variable {T : Type} {q q' : ring.Ring T} {xs : List T} {n : Nat}

structure Holds (q : ring.Ring T) (n : Nat) (xs : List T) : Prop where
  size : q.slots.val.length = n
  count : q.len.val = xs.length
  fits : xs.length ≤ n
  head : HeadOk n q.head.val
  item : ∀ i (hi : i < xs.length),
    q.slots.val[pos n q.head.val i]? = some (some xs[i])

namespace Holds

private theorem slots_loop (count : Usize) (v v' : alloc.vec.Vec (Option T)) (made : Usize)
    (empty : v.val = List.replicate made.val none) (le : made.val ≤ count.val)
    (run : ring.slots_loop count v made = ok v') : v'.val = List.replicate count.val none := by
  rw [ring.slots_loop] at run
  split at run
  next h =>
    have lt := (UScalar.lt_equiv _ _).mp h
    obtain ⟨w, hw, eq⟩ := ok_of_spec (alloc.vec.Vec.push_spec v none (by simp [empty]; scalar_tac))
    obtain ⟨i, hi, step⟩ := ok_of_spec (Usize.add_spec (x := made) (y := 1#usize) (by scalar_tac))
    rw [hw, bind_ok, hi, bind_ok] at run
    exact slots_loop count w v' i (by simp [eq, empty, step, List.replicate_succ']) (by scalar_tac) run
  next h =>
    have ge := mt (UScalar.lt_equiv _ _).mpr h
    cases Result.ok.injEq.mp run
    rw [empty, show made.val = count.val by omega]
termination_by count.val - made.val
decreasing_by scalar_tac

theorem slots {count : Usize} {v : alloc.vec.Vec (Option T)} (run : ring.slots T count = ok v) :
    v.val = List.replicate count.val none := by
  unfold ring.slots at run
  exact slots_loop count _ _ _ (by simp [alloc.vec.Vec.with_capacity]) (by simp) run

theorem new (count : Usize) (run : ring.Ring.new T count = ok q) : Holds q count.val [] := by
  rw [ring.Ring.new] at run
  obtain ⟨v, made, done⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp done
  exact { size := by simp [slots made], count := rfl, fits := Nat.zero_le _, head := Or.inr rfl,
          item := fun i hi => by cases hi }

private theorem next_slot (capacity head len : Usize)
    (hh : HeadOk capacity.val head.val) (hl : len.val < capacity.val) :
    ∃ i, (do
      let room ← capacity - head
      if len < room then head + len else len - room) = ok i ∧
        i.val = pos capacity.val head.val len.val := by
  unfold HeadOk at hh
  obtain ⟨room, hr, hrv⟩ := ok_of_spec (Usize.sub_spec (x := capacity) (y := head) (by omega))
  rw [hr, bind_ok]
  by_cases h : len < room
  · have lt := (UScalar.lt_equiv _ _).mp h
    obtain ⟨i, hi, hv⟩ := ok_of_spec (Usize.add_spec (x := head) (y := len) (by scalar_tac))
    exact ⟨i, by rw [ite_eq_left h, hi], by rw [pos, ite_eq_left (by omega), hv]⟩
  · have ge := mt (UScalar.lt_equiv _ _).mpr h
    obtain ⟨i, hi, hv⟩ := ok_of_spec (Usize.sub_spec (x := len) (y := room) (by omega))
    exact ⟨i, by rw [ite_eq_right h, hi], by rw [pos, ite_eq_right (by omega), hv.1, hrv.1]⟩

theorem push {t : T} {accepted : Bool} (h : Holds q n xs)
    (run : ring.Ring.push q t = ok (accepted, q')) :
    if accepted then Holds q' n (xs ++ [t])
    else xs.length = n ∧ q' = q := by
  have cap : q.slots.len.val = n := h.size
  have count := h.count
  have bound := h.fits
  rw [ring.Ring.push] at run
  split at run
  next full =>
    have hf := (UScalar.le_equiv _ _).mp full
    cases Result.ok.injEq.mp run
    exact ⟨by omega, rfl⟩
  next room =>
    have gap := mt (UScalar.le_equiv _ _).mpr room
    obtain ⟨i, found, place⟩ := next_slot q.slots.len q.head q.len
      (by rw [cap]; exact h.head) (by omega)
    rw [cap, count] at place
    have inside : i.val < q.slots.val.length := by rw [place, h.size]; exact pos_lt (by omega)
    obtain ⟨pair, read, spec⟩ := ok_of_spec
      (alloc.vec.Vec.index_mut_usize_spec q.slots i inside)
    obtain ⟨val, back⟩ := pair
    have set : back = q.slots.set i := spec.2
    obtain ⟨next, add, value⟩ := ok_of_spec
      (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    rw [← Aeneas.Std.bind_assoc, found, bind_ok, alloc.vec.Vec.index_mut_slice_index, read,
      bind_ok, add] at run
    simp only [bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    subst back
    refine { size := by simpa using h.size, count := by simp [value, count],
                          fits := by simp; omega, head := h.head, item := ?_ }
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    simp only [alloc.vec.Vec.set_val_eq]
    by_cases last : k = xs.length
    · subst k
      simp [← place, List.getElem?_set_self inside]
    have ne : i.val ≠ pos n q.head.val k := by
      rw [place]
      exact fun eq => last (pos_inj (by omega) (by omega) eq.symm)
    rw [List.getElem?_set_ne ne, h.item k (by omega), List.getElem_append_left]

theorem front_of_pop {x : T} (run : ring.Ring.pop q = ok (some x, q')) :
    ring.Ring.front q = ok (some x) := by
  rw [ring.Ring.pop] at run
  split at run
  · simp at run
  rename_i filled
  dsimp only at run
  split at run
  · simp at run
  rename_i inside
  have inside : q.head.val < q.slots.val.length := by scalar_tac
  obtain ⟨⟨val, back⟩, read, spec⟩ := ok_of_spec
    (alloc.vec.Vec.index_mut_usize_spec q.slots q.head inside)
  rw [alloc.vec.Vec.index_mut_slice_index, read, bind_ok] at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, done⟩ := bind_ok_inv run
  have oldest : q.slots.val[q.head.val] = some x := spec.1.symm.trans (Prod.mk.inj (Result.ok.injEq.mp done)).1
  simp [ring.Ring.front, filled, core.slice.Slice.get, core.slice.index.Usize.get,
    alloc.vec.Vec.deref, List.getElem?_eq_getElem inside, oldest]

theorem pop_nil (h : Holds q n []) : ring.Ring.pop q = ok (none, q) := by
  rw [ring.Ring.pop, ite_eq_left (UScalar.eq_of_val_eq h.count)]

theorem pop_cons {x : T} {out : Option T} (h : Holds q n (x :: xs))
    (run : ring.Ring.pop q = ok (out, q')) : out = some x ∧ Holds q' n xs := by
  have cap : q.slots.len.val = n := h.size
  have count := h.count
  have bound := h.fits
  simp only [List.length_cons] at count bound
  have hh := h.head
  have head : q.head.val < n := by unfold HeadOk at hh; omega
  have inside : q.head.val < q.slots.val.length := by rw [h.size]; exact head
  have start : pos n q.head.val 0 = q.head.val := by simp [pos, head]
  have first := h.item 0 (by simp)
  rw [start, List.getElem?_eq_getElem inside] at first
  obtain ⟨pair, read, spec⟩ := ok_of_spec
    (alloc.vec.Vec.index_mut_usize_spec q.slots q.head inside)
  obtain ⟨val, back⟩ := pair
  have set : back = q.slots.set q.head := spec.2
  have oldest : val = some x := spec.1.trans (Option.some.inj first)
  subst val back
  obtain ⟨succ, add, after⟩ := ok_of_spec
    (Usize.add_spec (x := q.head) (y := 1#usize) (by scalar_tac))
  obtain ⟨less, sub, left⟩ := ok_of_spec
    (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  let next := if succ >= q.slots.len then 0#usize else succ
  have moved : next.val = pos n q.head.val 1 := by
    unfold next pos
    split <;> split <;> scalar_tac
  rw [ring.Ring.pop, ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac),
    alloc.vec.Vec.index_mut_slice_index, read, bind_ok] at run
  have result : out = some x ∧
      q' = { q with slots := q.slots.set q.head none, head := next, len := less } := by
    unfold next
    split <;> rename_i wrap <;>
      simp only [core.option.Option.take, add, sub, bind_ok, wrap, ↓reduceIte] at run <;>
      exact Prod.mk.inj (Result.ok.injEq.mp run).symm
  rw [result.2]
  refine ⟨result.1, { size := by simpa using h.size, count := by scalar_tac,
                       fits := by omega, head := ?_, item := ?_ }⟩
  · exact moved.symm ▸ ReceiveBufferFacts.headOk_pos hh (by omega : 1 ≤ n)
  intro i hi
  have shift : pos n next.val i = pos n q.head.val (i + 1) := by
    rw [moved, pos_pos hh (by omega) (by omega), ite_eq_left (by omega), Nat.add_comm]
  have other : q.head.val ≠ pos n q.head.val (i + 1) := by
    intro eq
    have := pos_inj (by omega : 0 < n) (by omega : i + 1 < n) (start.trans eq)
    omega
  simp only [shift, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other]
  exact h.item (i + 1) (by simp [hi])

private theorem cleared {v : alloc.vec.Vec (Option T)} {i : Usize}
    (h : Holds q n xs) (run : ring.Ring.clear_loop q = ok (v, i)) :
    v.val.length = n ∧ i.val = 0 := by
  induction xs generalizing q with
  | nil =>
    have empty : q.len = 0#usize := UScalar.eq_of_val_eq h.count
    rw [ring.Ring.clear_loop, ite_eq_right (by scalar_tac)] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    exact ⟨h.size, h.count⟩
  | cons x rest ih =>
    have pos := h.count
    rw [ring.Ring.clear_loop, ite_eq_left (by scalar_tac)] at run
    obtain ⟨⟨_, q1⟩, hp, tail⟩ := bind_ok_inv run
    exact ih (h.pop_cons hp).2 tail

theorem clear (h : Holds q n xs) (run : ring.Ring.clear q = ok q') : Holds q' n [] := by
  rw [ring.Ring.clear] at run
  obtain ⟨⟨slots, len⟩, loop, done⟩ := bind_ok_inv run
  have size := h.cleared loop
  cases Result.ok.injEq.mp done
  exact { size := size.1, count := size.2, fits := Nat.zero_le _, head := Or.inr rfl,
          item := fun i hi => by cases hi }

end Holds
end SshEngine
