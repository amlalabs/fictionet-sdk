import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.tx_Stack_inside_due
import StackProofs.Lemmas.StackMemory

/-! # Nothing to settle

IP owes the host nothing, and no reassembly is over. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackEffect.Tx

variable {lm : _root_.Link.Calls.LinkMemory}

theorem inside_due_idle {im : IpMemory} {s : stackOn! lm im} (none_ : s.ip.host.icmp.len = 0#usize)
    (later : s.last_now < s.ip.reasm.earliest) : tx.Stack.inside_due lm.mem im.mem s = ok false := by
  unfold tx.Stack.inside_due fictionet_layer_ip.reasm.Reassembly.wake
  simpa [none_] using later

/-- No time of a poll reaches the time that means never. -/
theorem instant_lt_never {now never : U64} (now_ : now.val ≤ U64.max / 1000) (is : never = core.num.U64.MAX) :
    now < never := by
  subst is
  show now.val < core.num.U64.MAX.val
  have most : core.num.U64.MAX.val = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
  rw [most, U64.max_eq] at *
  omega

#print axioms inside_due_idle
#print axioms instant_lt_never

end StackEffect.Tx
