import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import StackProofs.Top.Glue.PollNativeIpAdmissionRoute4

/-! # From the router the IPv4 table gives to the first hop by the ordered table

An event names the router its table gives for the destination as the only default router. The rules
of the ordered table give the same first hop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- Each of these messages is an IPv4 datagram, and goes to a first hop of its own path at `now`. -/
def RoutedOwe4 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (paths : HostPaths)
    (now : Nat) (owe : List StackBoundary.Frame) : Prop :=
  ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧
    OrderedFirstHopWithStatic cfg r4 r6 paths now (Whole.key4 f.bytes) f.nextHop

theorem RoutedOwe4.nil {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths : HostPaths} {now : Nat} : RoutedOwe4 cfg r4 r6 paths now [] := fun _ no => nomatch no

/-- The IPv4 routes are those of a native table, and no router is known to have failed. -/
def WorkingRoutes4 (st : IpEvolvedState) : Prop :=
  st.q.paths.failed = [] ∧ ∃ (table : Slice routes.Route4) (len : Usize), table.val.take len.val = st.routes4

/-- The router the table gives is the one of the first of the longest rows that match. -/
theorem selectRoute4_ordered (table : Slice routes.Route4) (len : Usize) (dst : U32) (now : U64) :
    OrderedRoute4Match (table.val.take len.val) dst.bv now.val
      (selectRoute4 (table.val.take len.val) dst now) := by
  obtain ⟨selected, ran, ordered⟩ := lookup4_ordered_spec table len dst now
  rw [lookup4_eq_selectRoute4] at ran
  rw [Result.ok_injective ran]
  exact ordered

/-- While no router is known to have failed, none is one to replace. -/
theorem not_replaceable {cfg : HostConfig} {paths : HostPaths} {ipv6 : Bool} {gateway : List UInt8}
    (sound : paths.failed = []) : ¬ Replaceable cfg paths ipv6 gateway := by
  rintro ⟨-, failed, -⟩
  rw [sound] at failed
  cases failed

/-- With the router its table gives as the only default router, a host has the first hops the
ordered table gives, while no router is known to have failed. -/
theorem orderedFirstHop_of_router4 {cfg : HostConfig} {router : Option U32} {address : TakenAddress}
    {paths : HostPaths} {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat} {k : PathKey}
    {hop : List UInt8} (four : k.ipv6 = false) (sound : paths.failed = [])
    (chosen : OrderedRoute4Match r4 (addr4 k.destination) now router)
    (first : FirstHop (hostConfigTaking (hostConfigWithStatic cfg router none) address) paths k hop) :
    OrderedFirstHopWithStatic (hostConfigTaking cfg address) r4 r6 paths now k hop := by
  obtain ⟨ipv6, source, destination, tos⟩ := k
  cases four
  cases first with
  | onLink here => exact .onLink here
  | cached e remote found _ legal => exact .cached e remote found (not_replaceable sound) legal
  | byDefault _ remote noEntry listed _ legal =>
    have empty : ∀ e, paths.route ⟨false, source, destination, tos⟩ = some e →
        Replaceable (hostConfigTaking cfg address) paths false e.gateway :=
      fun e found => (not_replaceable sound (noEntry e found)).elim
    cases router with
    | none => exact .byDefault _ remote empty chosen listed (not_replaceable sound) legal
    | some gw =>
      have same : hop = natBytes 4 gw.val := List.mem_singleton.mp listed
      subst same
      exact .static4 gw rfl remote empty chosen legal

#print axioms selectRoute4_ordered
#print axioms orderedFirstHop_of_router4

end StackGlue.Poll
