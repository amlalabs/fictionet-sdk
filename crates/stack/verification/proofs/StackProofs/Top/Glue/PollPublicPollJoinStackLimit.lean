import Library
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The copy of IP's addresses does not read the receive limit -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect fictionet_layer_link

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem copied_unlimited {before after : stackOn! lm im} (run : Stack.copied lm.mem im.mem before = ok after) :
    Stack.copied lm.mem im.mem (unlimitedStack before) = ok (unlimitedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  have same : Stack.copied lm.mem im.mem (unlimitedStack before) = (Stack.copied lm.mem im.mem before >>= fun s => ok (unlimitedStack s)) := by
    unfold Stack.copied
    simp only [Std.bind_assoc, bind_tc_eq]
    refine Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun ⟨v4, v6⟩ _ => ?_
    iterate 3 refine Library.bind_congr_of_ok fun _ _ => ?_
    simp only [Std.bind_ok, LinkLayerTop.ipv6_disabled_any_limit]
  refine ⟨by rw [same, run]; exact Std.bind_ok _ _, ?_⟩
  rw [(copied_preserves_layers run).1]

end StackGlue.Poll
