import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The copy of IP's addresses does not read the receive limit -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect fictionet_layer_link

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

theorem copied_unlimited {before after : stackOn! lm R MB} (run : Stack.copied lm.mem before = ok after) :
    Stack.copied lm.mem (unlimitedStack before) = ok (unlimitedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  have same : Stack.copied lm.mem (unlimitedStack before) = (Stack.copied lm.mem before >>= fun s => ok (unlimitedStack s)) := by
    unfold Stack.copied
    simp only [Std.bind_assoc, bind_tc_eq]
    refine LinkMarkFree.bind_congr' fun _ => LinkMarkFree.bind_congr' fun ⟨v4, v6⟩ => ?_
    iterate 4 refine LinkMarkFree.bind_congr' fun _ => ?_
    simp only [Std.bind_ok]
  refine ⟨by rw [same, run]; exact Std.bind_ok _ _, ?_⟩
  rw [(copied_preserves_layers run).1]

end StackGlue.Poll
