import StackProofs.Top.Glue.PollConfigureLinkCalls
import StackProofs.Effect.AddressCount
import LinkLayer.Lemmas.Nd.Core.WithDest

/-! # The IPv6 address rows a `Stack.configure` keeps

An address held before and asked for again keeps its whole row: its state,
its test and its deadline. The addresses left out go. A new row comes after
the kept ones. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- `contains_addr6` reads exactly the asked addresses. -/
theorem contains_addr6_asked {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {address : U128} {found : Bool}
    (run : contains_addr6 addrs6 len6 address = ok found) :
    found = true ↔ address ∈ asked6 addrs6 len6 := by
  sorry

/-- A withdrawal removes the rows of that address and keeps the others. -/
theorem request_withdraw_heldOwn {link next : StackDriven.LinkState} {now : U64} {address : U128}
    (small : link.nd.own_len.val ≤ 4) (distinct : ((heldOwn link).map nd.Own.address).Nodup)
    (call : discovery.Link.request linkMem link now (.Withdraw address) = ok next) :
    heldOwn next = (heldOwn link).filter (fun own => own.address != address) ∧
      next.nd.own_len.val ≤ 4 := by
  sorry

/-- Installing an address not held keeps every row held, in place. -/
theorem request_install_missing_heldOwn {link next : StackDriven.LinkState} {now : U64} {address : U128}
    (small : link.nd.own_len.val ≤ 4)
    (missing : nd.Nd.own_place linkMem link.nd address = ok link.nd.own_len)
    (call : discovery.Link.request linkMem link now (.Install address false none none) = ok next) :
    heldOwn link <+: heldOwn next ∧ next.nd.own_len.val ≤ 4 := by
  sorry

/-- What `configure_loop2` leaves and withdraws. -/
theorem ConfigureWithdrawals.heldOwn_eq {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 : Usize}
    {link out : StackDriven.LinkState} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link 0#usize gone out)
    (small : link.nd.own_len.val ≤ 4) (distinct : ((heldOwn link).map nd.Own.address).Nodup) :
    heldOwn out = (heldOwn link).filter (fun own => decide (own.address ∈ asked6 addrs6 len6)) ∧
      gone = ((heldOwn link).filter (fun own => decide (own.address ∉ asked6 addrs6 len6))).map nd.Own.address ∧
      out.nd.own_len.val ≤ 4 := by
  sorry

/-- What `configure_loop3` keeps and installs. -/
theorem ConfigureInstalls.heldOwn_prefix {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 : Usize}
    {link out : StackDriven.LinkState} {added : List U128}
    (calls : ConfigureInstalls addrs6 now len6 link 0#usize added out)
    (small : link.nd.own_len.val ≤ 4) :
    heldOwn link <+: heldOwn out ∧
      ∀ address ∈ added, address ∈ asked6 addrs6 len6 ∧ address ∉ (heldOwn link).map nd.Own.address := by
  sorry

variable {R MB : Usize} {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
  {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
  {stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out} {gone added : List U128}

/-- The rows of the returned Link, read from the rows before the call. -/
theorem NativeStackConfigureStages.LinkCalls.returned_rows (calls : stages.LinkCalls gone added)
    (small : before.link.nd.own_len.val ≤ 4) (distinct : ((heldOwn before.link).map nd.Own.address).Nodup) :
    (heldOwn before.link).filter (fun own => decide (own.address ∈ asked6 v6 stages.len6)) <+: heldOwn out.link ∧
      gone = ((heldOwn before.link).filter (fun own => decide (own.address ∉ asked6 v6 stages.len6))).map
        nd.Own.address ∧
      ∀ address ∈ added, address ∈ asked6 v6 stages.len6 ∧
        address ∉ (heldOwn before.link).map nd.Own.address := by
  sorry

end StackGlue.Poll
