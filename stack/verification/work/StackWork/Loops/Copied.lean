import StackWork.Loops.AddressWork
import FictionetStackCounted.Stack_first_addresses
import LinkLayer.Inv.State.Memory
import FictionetStackCounted.rotl64

/-! # Work of refreshing the stack's copied address view -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem Stack.first_addresses_work {RA MB : Usize} (self : Stack RA MB) :
    Bounded (Stack.first_addresses self) 1 := by
  unfold Stack.first_addresses
  bound_done

theorem rotl64_work (value : U64) (bits : U32) : Bounded (rotl64 value bits) 1 := by
  unfold rotl64
  bound_done

theorem aux_gen_bit_work : Bounded AUX_GEN_BIT 1 := by
  unfold AUX_GEN_BIT
  bound_done

theorem config_gen_hash_work (v4 : U32) (v6 : U128) (s4 s6 : Usize) :
    Bounded (config_gen_hash v4 v6 s4 s6) 5 := by
  unfold config_gen_hash
  have rotate := rotl64_work
  have aux := aux_gen_bit_work
  bound_done

theorem Stack.copied_work {RA MB : Usize} (self : Stack RA MB) :
    Bounded (Stack.copied self) 40 := by
  unfold Stack.copied
  have first := Stack.first_addresses_work (RA := RA) (MB := MB)
  have all := Stack.all_addresses_work (R := RA) (MB := MB)
  have rotate := rotl64_work
  have hash := config_gen_hash_work
  have addrHash := addresses_hash_work
  have aux := aux_gen_bit_work
  have disabled (link : ArrayLink) : Bounded (fictionet_layer_link.Counted.Link.ipv6_disabled Mem link) 1 := by
    unfold fictionet_layer_link.Counted.Link.ipv6_disabled
    bound_done
  bound_done_split

end fictionet_stack.Counted
