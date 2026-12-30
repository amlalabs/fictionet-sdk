import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.tx_Stack_inside_due
import StackProofs.Effect.Time.MaxInstantMs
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
theorem instant_lt_never {now never : U64} (now_ : now ≤ facade.MAX_INSTANT_MS) (is : never = core.num.U64.MAX) :
    now < never := by
  subst is
  exact lt_of_le_of_lt now_ (by rw [StackTime.max_instant_ms_eq]; decide)

#print axioms inside_due_idle
#print axioms instant_lt_never

end StackEffect.Tx
