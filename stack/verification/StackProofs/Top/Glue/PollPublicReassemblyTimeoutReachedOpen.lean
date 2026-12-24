import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedSlots
import CoreProofs.Lemmas.Loop.Admissible

/-! # The slot a new key opens

A key with no slot opens one with the timeout the call is given, when one is free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What `open` writes when it finds a free slot. -/
structure OpenedSlot (slots : StackSlots) (i : Usize) (key : reasm.Key) (now ms : U64)
    (slot : reasm.Slot) : Prop where
  read : slots.val[i.val]? = some slot
  phase : slot.phase = .Gathering
  key : slot.key = key
  first : slot.first = now
  timeout : slot.timeout_ms = ms
  deadline : slot.deadline.val = min (now.val + ms.val) U64.max

/-- A free slot found is one of the table's. -/
theorem reassembly_first_free_lt {r : StackReasm R MB} {i : Usize}
    (ran : reasm.Reassembly.first_free (ipMem R MB) r = ok i) (found : i ≠ r.count) :
    i.val < r.count.val := by
  unfold reasm.Reassembly.first_free at ran
  obtain ⟨borrowed, _, ran⟩ := Library.bind_ok_inv ran
  have loop : ∀ (i res : Usize), reasm.Reassembly.first_free_loop r.count borrowed i = ok res →
      res = r.count ∨ res.val < r.count.val := by
    apply reasm.Reassembly.first_free_loop.fixpoint_induct r.count borrowed
      (motive := fun f => ∀ i res, f i = ok res → res = r.count ∨ res.val < r.count.val)
    · exact Loop.answers_admissible1 _
    · intro f ih i res run
      dsimp only at run
      split at run
      · rename_i inside
        iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases Library.ok_inj run; exact .inr inside
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ run
      · cases Library.ok_inj run; exact .inl rfl
  exact (loop _ _ ran).resolve_left found

theorem reassembly_open_slots {r after : StackReasm R MB} {key : reasm.Key} {now ms : U64} {i : Usize}
    (ran : reasm.Reassembly.open (ipMem R MB) r key now ms = ok (i, after)) :
    after.count = r.count ∧ ((i = r.count ∧ after = r) ∨
      ∃ slot, i.val < r.count.val ∧ OpenedSlot after.slots i key now ms slot ∧ ∃ old, r.slots.val[i.val]? = some old ∧
        after.slots.val = r.slots.val.set i.val slot) := by
  unfold reasm.Reassembly.open at ran
  simp only [lift, Std.bind_ok] at ran
  split at ran
  · cases Library.ok_inj ran; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨free, first, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases Library.ok_inj ran; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i some_
      have inside := reassembly_first_free_lt first some_
      obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨old, _⟩, index, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨read, written⟩ := slot_written taken index
      have deadline : (core.num.U64.saturating_add now ms).val = min (now.val + ms.val) U64.max := by
        rw [Library.u64_saturating_add_val, Nat.min_comm]
      split at ran <;>
      · cases Library.ok_inj ran
        exact ⟨rfl, .inr ⟨_, inside, ⟨(congrArg (·[i.val]?) (written _)).trans
          (List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1), rfl, rfl, rfl, rfl, deadline⟩,
          old, read, written _⟩⟩

/-- A key with no slot: the slot it gets is opened now, with the timeout this call is given. -/
theorem slot_for_new_key {r after : StackReasm R MB} {key : reasm.Key} {now ms : U64} {i : Usize}
    (miss : reasm.Reassembly.find (ipMem R MB) r key = ok r.count)
    (ran : v4.slot_for (ipMem R MB) r key now ms = ok (i, after)) (got : i ≠ after.count) :
    ∃ slot, OpenedSlot after.slots i key now ms slot := by
  unfold v4.slot_for at ran
  rw [miss, Std.bind_ok, ite_eq_right (show ¬ r.count < r.count from Nat.lt_irrefl _)] at ran
  obtain ⟨_, ⟨none_, rfl⟩ | ⟨slot, _, opened, _⟩⟩ := reassembly_open_slots ran
  · exact absurd none_ got
  · exact ⟨slot, opened⟩

/-- Under setting 0 a slot has ended at its own first clock. -/
theorem zero_timeout_expired {r : StackReasm R MB} {i : Usize} {key : reasm.Key} {now later : U64}
    {slot : reasm.Slot} {b : Bool} (opened : OpenedSlot r.slots i key now 0#u64 slot)
    (after : now.val ≤ later.val)
    (ran : reasm.Reassembly.expired (ipMem R MB) r i later = ok b) : b = true :=
  (reassembly_expired_iff opened.read ran).mpr
    ⟨.inl opened.phase, opened.first ▸ after, by rw [opened.first, opened.timeout]; simpa using after⟩

end StackGlue.Poll
