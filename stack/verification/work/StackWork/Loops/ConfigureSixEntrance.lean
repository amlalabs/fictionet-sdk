import StackWork.Loops.ConfigureSix
import LinkWork.Loops.RouterQuery
import FictionetStackCounted.Stack_first_addresses

/-! # Work composition of IPv6 configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem (RA MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 RA MB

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

theorem Stack.configure6_work {RA MB : Usize} (self : Stack RA MB) (R V : Nat)
    (routerCost : Bounded (fictionet_layer_link.Counted.nd.Nd.default_router Mem self.link.nd) R)
    (revalidateCost : ∀ host : AddressHost RA MB, Bounded
      (fictionet_layer_ip.Counted.Host.revalidate_owed6 (ipMem RA MB) host self.last_now) V) :
    Bounded (Stack.configure6 self) (40 + self.addrs6_len.val * 15 + R + V) := by
  unfold Stack.configure6
  have loop := Stack.configure6_loop_configured_work self.addrs6 self.addrs6_len self.link
    { self.ip.host with v6_len := 0#usize } 0#usize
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

theorem Stack.configure6_configured_router_work {RA MB : Usize} (self : Stack RA MB) (V : Nat)
    (revalidateCost : ∀ host : AddressHost RA MB, Bounded
      (fictionet_layer_ip.Counted.Host.revalidate_owed6 (ipMem RA MB) host self.last_now) V) :
    Bounded (Stack.configure6 self) (40 + self.addrs6_len.val * 15 + 38 + V) :=
  Stack.configure6_work self 38 V
    (fictionet_layer_link.Counted.nd.Nd.default_router_configured_work self.link.nd)
    revalidateCost

end fictionet_stack.Counted
