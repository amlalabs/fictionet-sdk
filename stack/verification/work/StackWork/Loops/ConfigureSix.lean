import FictionetStackCounted.Stack_configure6_loop
import StackWork.Loops.AddressWork
import IpWork.BuildAddrs
import LinkWork.ReportQuery

/-! # Composition of the address configuration traversal

The address-report query supplies its own work bound. The traversal adds
one round and at most one address insertion per element. -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev linkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

theorem Stack.configure6_loop_work {R MB : Usize}
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize)
    (limit : Usize) (link : LinkLayerState.ArrayLink) (host : AddressHost R MB)
    (at_ : Usize) (reportWork : Nat)
    (reportCost : ∀ address, Bounded
      (fictionet_layer_link.Counted.discovery.Link.report linkMem link address) reportWork) :
    Bounded (Stack.configure6_loop addrs limit link host at_)
      ((limit.val - at_.val) * (5 + reportWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure6_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ host, Bounded (Stack.configure6_loop addrs limit link host nxt)
          ((limit.val - nxt.val) * (5 + reportWork)) :=
        fun host => ih _ (by scalar_tac) host nxt rfl
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have addCost (h : AddressHost R MB) (cidr : fictionet_layer_ip.Cidr6) :=
        fictionet_layer_ip.Counted.Host.add6.work
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          h cidr
      bound_done_split
    · bound_done

theorem Stack.configure6_loop_configured_work {R MB : Usize}
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize)
    (limit : Usize) (link : LinkLayerState.ArrayLink) (host : AddressHost R MB)
    (at_ : Usize) :
    Bounded (Stack.configure6_loop addrs limit link host at_)
      ((limit.val - at_.val) * 15) :=
  Stack.configure6_loop_work addrs limit link host at_ 10
    (fun address => fictionet_layer_link.Counted.address_report_work link address)

end fictionet_stack.Counted
