import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressPull

/-! # The copy of IP's addresses does not read the receive limit -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect fictionet_layer_link

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem copied_unlimited {before after : Stack R MB} (run : Stack.copied before = ok after) :
    Stack.copied (unlimitedStack before) = ok (unlimitedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  have same : Stack.copied (unlimitedStack before) = (Stack.copied before >>= fun s => ok (unlimitedStack s)) := by
    unfold Stack.copied
    simp only [Std.bind_assoc, bind_tc_eq]
    refine LinkMarkFree.bind_congr' fun _ => LinkMarkFree.bind_congr' fun ⟨v4, v6⟩ => ?_
    iterate 4 refine LinkMarkFree.bind_congr' fun _ => ?_
    simp only [Std.bind_ok]
  refine ⟨by rw [same, run]; exact Std.bind_ok _ _, ?_⟩
  rw [(copied_preserves_layers run).1]

#print axioms copied_unlimited

end StackGlue.Poll
