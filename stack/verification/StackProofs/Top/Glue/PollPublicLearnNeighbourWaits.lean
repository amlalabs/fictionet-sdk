import FictionetStack.Groups.Stack_lower_wake
import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import LinkLayer.Top.Learn
import LinkLayer.Top.LearnedWaiting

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
        link := after.link, link_due := after.link_due, ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } ∧
      Learned before.link before.last_now address mac after.link := by
  obtain ⟨_, _, returned, learned⟩ := called.learned before.last_now address mac
  obtain ⟨_, link, ip, taught, told, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  obtain rfl := Library.ok_inj ((IpEffect.ip_unblocked_effect (StackEffect.stackMem R MB) before.ip).symm.trans told)
  cases Library.ok_inj (returned.symm.trans taught)
  exact ⟨rfl, learned⟩

/-- What the call leaves: everything but the ARP table, its used count, its hint and its next work, the stack's time for
Link, and IP's deferral, which is cleared (IP may send again, and the transports are told so). Link's ARP work is due no later than before. A
lookup of another address goes on as it was, unless its request is not written yet (`LinkLearn.Unasked`) and no
place is free (`LinkLearn.Free`); its place may forget a failure of `address`, and no other. -/
theorem stack_learn_neighbour4_waits {before after : Stack R MB} {address : U32}
    {mac : Std.Array U8 6#usize} (called : LinkCalled 4#usize False before.link)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after = { before with
        link := { before.link with
          neighbours := after.link.neighbours
          neighbours_used := after.link.neighbours_used
          neighbour_hint := after.link.neighbour_hint
          arp_due := after.link.arp_due }
        link_due := after.link_due
        ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } ∧
      after.link.arp_due.val ≤ before.link.arp_due.val ∧
      ∀ i row, i < 8 → before.link.neighbours.val[i]? = some row → Waiting row →
        row.address ≠ address →
        (Unasked row before.last_now → ∃ m ∈ rows before.link, Free m before.last_now) →
        ∃ failed, after.link.neighbours.val[i]? = some { row with failed } ∧
          (failed = row.failed ∨ row.failed.address = address) := by
  obtain ⟨same, learned⟩ := stack_learned called ran
  exact ⟨by rw [← learned.rest]; exact same, learned.sooner, fun _ _ _ read waiting other keeps => learned.waiting read waiting other keeps⟩

#print axioms stack_learn_neighbour4_waits

end StackGlue.Poll
