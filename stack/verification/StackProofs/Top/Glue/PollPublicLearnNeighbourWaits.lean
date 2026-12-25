import FictionetStack.Groups.Stack_lower_wake
import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import LinkLayer.Top.Learn

/-! # What the public neighbour call leaves as it was -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerTop LinkLearn

set_option autoImplicit false

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

variable {R MB : Usize}

private theorem stack_learned {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize}
    (called : LinkCalled 4#usize False before.link) (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after = { before with
        link := after.link, ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } ∧
      Learned before.link before.last_now address mac after.link := by
  obtain ⟨_, _, returned, learned⟩ := called.learned before.last_now address mac
  obtain ⟨_, link, ip, taught, told, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  obtain rfl := Library.ok_inj ((IpEffect.ip_unblocked_effect (StackEffect.stackMem R MB) before.ip).symm.trans told)
  cases Library.ok_inj (returned.symm.trans taught)
  exact ⟨rfl, learned⟩

/-- What the call leaves: everything but the ARP table, its used count and its hint, and IP's deferral, which is
cleared (IP may send again, and the transports are told so). Link's own deadlines do not move: the lower wake is
that of the stack before with IP's deferral cleared. A lookup of another address goes on as it was, unless
its request is not written yet (`LinkLearn.Unasked`) and no place is free (`LinkLearn.Free`). -/
theorem stack_learn_neighbour4_waits {before after : Stack R MB} {address : U32}
    {mac : Std.Array U8 6#usize} (called : LinkCalled 4#usize False before.link)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after = { before with
        link := { before.link with
          neighbours := after.link.neighbours
          neighbours_used := after.link.neighbours_used
          neighbour_hint := after.link.neighbour_hint }
        ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } ∧
      Stack.lower_wake after = Stack.lower_wake
        { before with ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } ∧
      ∀ i row, i < 8 → before.link.neighbours.val[i]? = some row → Waiting row →
        row.address ≠ address →
        (Unasked row before.last_now → ∃ m ∈ rows before.link, Free m before.last_now) →
        after.link.neighbours.val[i]? = some row := by
  obtain ⟨same, learned⟩ := stack_learned called ran
  refine ⟨by rw [← learned.rest]; exact same, by rw [same, learned.rest]; rfl, ?_⟩
  intro i row low read waiting other keeps
  have table := learned.table
  change (rows after.link)[i]? = some row
  generalize rows after.link = found at table
  have elsewhere : ∀ {j : Nat} {old new : Neighbour}, (rows before.link)[j]? = some old →
      old ≠ row → ((rows before.link).set j new)[i]? = some row := by
    intro j old new at_ why
    rw [List.getElem?_set_ne]
    · exact read
    · rintro rfl
      cases at_.symm.trans read
      exact why rfl
  cases table with
  | group | locked | full => exact read
  | merged _ at_ named | renewed _ at_ named | recovered _ at_ named =>
    exact elsewhere at_ fun same => other (same ▸ named)
  | added _ _ at_ first =>
    refine elsewhere at_ fun same => ?_
    rw [same] at first
    have notFree : ¬ Free row before.last_now := by
      rintro (⟨kept, _⟩ | ⟨_, _, kept | kept⟩) <;> simp [Waiting, kept] at waiting
    obtain ⟨noneFree, waits | ⟨free | ⟨live, _⟩, _⟩⟩ := first.resolve_left notFree
    · obtain ⟨m, held, free⟩ := keeps waits
      exact noneFree m held free
    · exact notFree free
    · simp [Waiting, live.1] at waiting

#print axioms stack_learn_neighbour4_waits

end StackGlue.Poll
