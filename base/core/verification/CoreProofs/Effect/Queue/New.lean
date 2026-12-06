module

public import FictionetCore.Groups.queue_Queue
public import Library
public import Queue

@[expose] public section

/-! # `Queue::new`, the one place proofs read it

`Queue::new` makes a queue whose slots are all empty, with head and count
`0` (`Fresh`); such a queue holds the empty list (`fresh_holds`). The
closure that fills the slots answers `none` (`new_call_mut_eq`).

`new_effect` states the call. It is the only proof that unfolds
`queue.Queue.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Queue

/-- The closure `Queue::new` fills the slots with: every slot empty. -/
theorem new_call_mut_eq {T : Type} {N : Usize} (c : queue.Queue.new.closure T N) (i : Usize) :
    queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut c i =
      ok (none, c) := rfl

theorem new_closure_inst (T : Type) (N : Usize) :
    (queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N).call_mut =
      queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut := rfl

/-- A new queue: every slot empty, head and count `0`. -/
structure Fresh {T : Type} {N : Usize} (q : queue.Queue T N) : Prop where
  slots : q.slots.val = List.replicate N.val none
  head : q.head = 0#usize
  len : q.len = 0#usize

theorem new_effect (T : Type) (N : Usize) (q : queue.Queue T N) :
    queue.Queue.new T N = ok q ↔ Fresh q := by
  have hs := core.array.from_fn.spec N
    (queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N) ()
    (fun _ _ => True) (fun _ (o : Option T) => o = none) trivial
    (fun i g _ _ => by
      simp [queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
  obtain ⟨a, ha, empty⟩ := Library.ok_of_spec hs
  have hval : a.val = List.replicate N.val none := by
    apply List.ext_getElem
    · rw [a.property, List.length_replicate]
    · intro i h1 h2
      rw [empty i h1, List.getElem_replicate]
  unfold queue.Queue.new
  rw [ha, bind_ok]
  constructor
  · intro h
    rw [ok.injEq] at h
    subst h
    exact ⟨hval, rfl, rfl⟩
  · intro h
    obtain ⟨slots, head, len⟩ := q
    have hs : slots = a := by
      rw [Array.eq_iff]
      exact h.slots.trans hval.symm
    have hh : head = 0#usize := h.head
    have hl : len = 0#usize := h.len
    subst hs hh hl
    rfl

/-- A new queue holds the empty list. -/
theorem fresh_holds {T : Type} {N : Usize} (q : queue.Queue T N) (h : Fresh q) :
    QueueProofs.Holds q [] := by
  obtain ⟨q', hq', held⟩ := QueueProofs.new_spec T N
  have fresh := (new_effect T N q').mp hq'
  have same : q = q' := by
    obtain ⟨s1, h1, l1⟩ := q
    obtain ⟨s2, h2, l2⟩ := q'
    have e1 : s1 = s2 := by
      rw [Array.eq_iff]
      exact h.slots.trans fresh.slots.symm
    have e2 : h1 = h2 := by rw [show h1 = 0#usize from h.head, show h2 = 0#usize from fresh.head]
    have e3 : l1 = l2 := by rw [show l1 = 0#usize from h.len, show l2 = 0#usize from fresh.len]
    subst e1 e2 e3
    rfl
  rw [same]
  exact held

end CoreEffect.Queue
