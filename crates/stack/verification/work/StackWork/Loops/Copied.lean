import StackProofs.Acceptance.OnMemory
import StackWork.Loops.AddressWork
import FictionetStackCounted.Stack_first_addresses
import LinkLayer.Inv.State.Memory
import FictionetStackCounted.next_config_gen
import FictionetStackCounted.Stack_copied

/-! # Work of refreshing the stack's copied address view -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

theorem Stack.first_addresses_work {im : IpMemory} (self : stackOn! lm im) :
    Bounded (Stack.first_addresses lm.mem im.mem self) 3 := by
  unfold Stack.first_addresses
  bound_done

theorem aux_gen_bit_work : Bounded AUX_GEN_BIT 1 := by
  unfold AUX_GEN_BIT
  bound_done

theorem next_config_gen_work (count : U64) : Bounded (next_config_gen count) 2 := by
  unfold next_config_gen
  have aux := aux_gen_bit_work
  bound_done

theorem Stack.copied_work {im : IpMemory} (self : stackOn! lm im) :
    Bounded (Stack.copied lm.mem im.mem self) 23 := by
  unfold Stack.copied
  have first := Stack.first_addresses_work (lm := lm) (im := im)
  have all := Stack.all_addresses_work (lm := lm) (im := im)
  have count := next_config_gen_work
  have disabled (link : lm.State) : Bounded (fictionet_layer_link.Counted.Link.ipv6_disabled lm.mem link) 1 := by
    unfold fictionet_layer_link.Counted.Link.ipv6_disabled
    bound_done
  bound_done_split

end fictionet_stack.Counted
