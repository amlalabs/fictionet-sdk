import StackProofs.Acceptance.OnMemory
import FictionetStackCounted.tx_Stack_owes_inside
import IpWork.SendCalls
import StackProofs.Effect.Stack.DrainNotice

/-! # Work of finding an owed message that stays inside -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip.Counted StackDifftest

set_option autoImplicit false

namespace fictionet_stack.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} (self : stackOn! lm im)

/-- Whether one owed message stays inside: a look at its destination and at the host's tables of addresses and routes. -/
noncomputable def tx.owedInsideBound (host : StackHost im) : Nat :=
  300 + icmp.Icmp.begun.cost + icmp.Icmp.bytes_at.cost + tx.ip_packet_destination.cost + Ip.loopback.cost +
    routes.is_unicast4.cost + routes.is_unicast6.cost + 4 * host.v4_len.val + 3 * host.routes4_len.val +
    4 * host.v6_len.val + 3 * host.routes6_len.val

theorem tx.Stack.owed_inside.work (i : Usize) :
    Bounded (tx.Stack.owed_inside lm.mem im.mem self i) (tx.owedInsideBound self.ip.host) := by
  unfold tx.Stack.owed_inside tx.Stack.turns_back tx.Stack.turns_back_at Stack.is_ip_medium tx.owedInsideBound
  bound_done_split

theorem tx.Stack.first_owed_inside_loop_rounds_le (i : Usize) :
    Bounded (tx.Stack.first_owed_inside_loop lm.mem im.mem self i)
      ((self.ip.host.icmp.len.val - i.val) * (1 + tx.owedInsideBound self.ip.host)) := by
  generalize hk : self.ip.host.icmp.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [tx.Stack.first_owed_inside_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i self.ip.host.icmp.len (by scalar_tac)
      have IH := ih _ (by scalar_tac) nxt rfl
      have look := tx.Stack.owed_inside.work self i
      clear ih
      rw [Counted.mul_step (1 + tx.owedInsideBound self.ip.host) hnxtv (by scalar_tac)]
      bound_done_split
    · bound_done

/-- One look at each owed message at most. -/
theorem tx.Stack.first_owed_inside_work :
    Bounded (tx.Stack.first_owed_inside lm.mem im.mem self)
        (1 + self.ip.host.icmp.len.val * (1 + tx.owedInsideBound self.ip.host)) := by
  have loop := tx.Stack.first_owed_inside_loop_rounds_le self 0#usize
  rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at loop
  unfold tx.Stack.first_owed_inside
  exact Bounded.bind_tick loop

theorem tx.Stack.owes_inside.work :
    Bounded (tx.Stack.owes_inside lm.mem im.mem self) (2 + self.ip.host.icmp.len.val * (1 + tx.owedInsideBound self.ip.host)) := by
  have first := tx.Stack.first_owed_inside_work self
  unfold tx.Stack.owes_inside
  bound_done

end fictionet_stack.Counted
