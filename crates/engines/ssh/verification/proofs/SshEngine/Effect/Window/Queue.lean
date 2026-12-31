import FictionetEngineSsh.Groups.ring_Ring_front_mut
import SshEngine.Effect.Window.Table

/-! # What a queue holds, and how a call may change it -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferFacts (pos HeadOk pos_inj pos_lt)

set_option autoImplicit false

namespace SshEngine.Window

variable {T U : Type} {q q' r : ring.Ring T} {xs : List T} {n : Nat} {f : T → Option U}

/-- The items of a queue, oldest first. -/
def items (q : ring.Ring T) : List T :=
  (List.range q.len.val).filterMap fun i => q.slots.val[pos q.slots.val.length q.head.val i]?.join

/-- The queue's memory holds its items. -/
def Kept (q : ring.Ring T) : Prop := Holds q q.slots.val.length (items q)

theorem kept (h : Holds q n xs) : Kept q ∧ items q = xs := by
  have same : items q = xs := by
    rw [items, h.count, h.size]
    rw [List.filterMap_congr (g := (xs[·]?)) fun i less => ?_]
    · clear h
      induction xs <;>
        simp_all [List.range_succ_eq_map, List.filterMap_map]
    · have := List.mem_range.mp less
      simp [h.item i this]
  exact ⟨by rw [Kept, same, h.size]; exact h, same⟩

namespace Queue

private theorem pos_zero {head : Nat} (inside : head < n) : pos n head 0 = head := by simp [pos, inside]

theorem new (count : Usize) (run : ring.Ring.new T count = ok q) : Kept q ∧ items q = [] :=
  kept (Holds.new count run)

/-- A full queue refuses the item. -/
theorem push_or {t : T} {taken : Bool} (h : Kept q) (run : ring.Ring.push q t = ok (taken, q')) :
    Kept q' ∧ (items q' = items q ++ [t] ∨ items q' = items q) := by
  have := Holds.push h run
  cases taken with
  | true => exact (kept this).imp_right .inl
  | false => simp [this.2, h]

theorem push {t : T} {taken : Bool} (h : Kept q) (run : ring.Ring.push q t = ok (taken, q')) :
    Kept q' ∧ (items q').Sublist (items q ++ [t]) :=
  (push_or h run).imp_right (by rintro (same | same) <;> simp [same])

theorem pop {t : Option T} (h : Kept q) (run : ring.Ring.pop q = ok (t, q')) :
    Kept q' ∧ items q = t.toList ++ items q' ∧ (t = none → items q = []) := by
  cases eq : items q with
  | nil =>
    rw [Kept, eq] at h
    cases Result.ok.injEq.mp (h.pop_nil.symm.trans run)
    simpa [eq] using (kept h).1
  | cons x rest =>
    rw [Kept, eq] at h
    obtain ⟨rfl, rest⟩ := h.pop_cons run
    simp [kept rest]

theorem front_mut {t : Option T} {back : Option T → ring.Ring T} (h : Kept q)
    (run : ring.Ring.front_mut q = ok (t, back)) :
    t = (items q).head? ∧ ∀ x, Kept (back x) ∧
      items (back x) = (t.map x.getD).toList ++ (items q).tail := by
  rw [ring.Ring.front_mut] at run
  cases eq : items q with
  | nil =>
    rw [Kept, eq] at h
    rw [ite_eq_left (UScalar.eq_of_val_eq h.count)] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    exact ⟨rfl, fun _ => by simpa using kept h⟩
  | cons y rest =>
    rw [Kept, eq] at h
    have count := h.count
    have first := h.item 0 (by simp)
    have head := h.head
    rw [ite_eq_right (by scalar_tac)] at run
    simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, alloc.vec.Vec.deref_mut,
      lift, bind_ok, Aeneas.Std.uncurry] at run
    have inside : q.head.val < q.slots.val.length := by simp at count; have := h.fits; grind [HeadOk]
    rw [pos_zero inside, Table.vec] at first
    simp only [Slice.getElem?_Usize_eq, first, List.getElem_cons_zero] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    refine ⟨rfl, fun x => ?_⟩
    suffices after : Holds _ q.slots.val.length (x.getD y :: rest) by simpa using kept after
    refine { count := by simpa using count, fits := h.fits, head, size := ?_, item := fun i less => ?_ }
    · cases x <;> simp [Table.vec, Slice.set_opt]
    have place : ((q.slots.slice.set_opt q.head (some (some (x.getD y)))).val)[
        pos q.slots.val.length q.head.val i]? = some (some (x.getD y :: rest)[i]) := by
      simp only [Slice.set_opt, Table.set_opt, Option.map_some, Option.getD_some, ← Table.vec]
      cases i with
      | zero => simp [pos_zero inside, inside]
      | succ i =>
        have other : q.head.val ≠ pos q.slots.val.length q.head.val (i + 1) := fun same =>
          absurd (pos_inj (by omega) (by have := h.fits; simp at this less; omega)
            ((pos_zero inside).trans same)) (by omega)
        simpa [List.getElem?_set_ne other] using h.item (i + 1) less
    cases x <;> exact place

theorem clear (h : Kept q) (run : ring.Ring.clear q = ok q') : Kept q' ∧ items q' = [] :=
  kept (Holds.clear h run)

end Queue

/-- The queue gained no item that `f` counts, beyond those that make `new`. -/
def Gains (f : T → Option U) (new : List U) (q q' : ring.Ring T) : Prop :=
  Kept q → Kept q' ∧ ((items q').filterMap f).Sublist ((items q).filterMap f ++ new)

/-- The queue gained no item that `f` counts. -/
abbrev Same (f : T → Option U) (q q' : ring.Ring T) : Prop := Gains f [] q q'

variable {new : List U}

@[grind .] theorem Same.refl : Same f q q := fun h => ⟨h, by simp⟩

@[grind →] theorem Gains.trans (one : Gains f new q q') (two : Same f q' r) : Gains f new q r := fun h => by
  have one := one h
  have two := two one.1
  exact ⟨two.1, (by simpa using two.2 : List.Sublist _ _).trans one.2⟩

theorem Same.gains (h : Same f q r) : Gains f new q r := fun held =>
  ⟨(h held).1, (h held).2.trans (by simp)⟩

theorem gains {t : T} {taken : Bool} (run : ring.Ring.push q t = ok (taken, q')) :
    Gains f (f t).toList q q' := fun h => by
  have := Queue.push h run
  refine ⟨this.1, (this.2.filterMap f).trans ?_⟩
  cases eq : f t <;> simp [eq]

/-! For a chain of changes, the last one first. -/

theorem Gains.add {t : T} {x : U} {taken : Bool} (before : Same f q q')
    (run : ring.Ring.push q' t = ok (taken, r)) (counts : f t = some x) : Gains f [x] q r := fun h => by
  have one := before h
  have two := gains (f := f) run one.1
  exact ⟨two.1, two.2.trans (by simpa [counts] using one.2)⟩

theorem Gains.push {t : T} {taken : Bool} (before : Gains f new q q')
    (run : ring.Ring.push q' t = ok (taken, r)) (quiet : f t = none) : Gains f new q r :=
  before.trans (by simpa [quiet] using gains (f := f) run)

theorem Gains.pop {t : Option T} (before : Gains f new q q') (run : ring.Ring.pop q' = ok (t, r)) :
    Gains f new q r :=
  before.trans fun h => by
    have := Queue.pop h run
    exact ⟨this.1, by simp [this.2.1]⟩

theorem Gains.clear (before : Gains f new q q') (run : ring.Ring.clear q' = ok r) :
    Gains f new q r :=
  before.trans fun h => by
    have := Queue.clear h run
    exact ⟨this.1, by simp [this.2]⟩

end SshEngine.Window
