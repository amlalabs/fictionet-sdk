import IpLayer.Top.Given.Split
import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollPublicContextKept

/-! # The IPv4 addresses the interface answers from are ones a host may hold

`AddressesHeld`: the IPv4 addresses the context answers from are those the interface was given, and each
is one a host may hold (`NotForHosts4` says which are not: a prefix over 32 bits, and so on). It holds of a new interface
and every public call keeps it: `set_ip_addrs` takes no list that IP refuses, and `set_routes` makes the
addressing again from the addresses given before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

structure AddressesHeld (cx : iface.context.Context) : Prop where
  asGiven : requested4 cx.addressing = IpGiven.fours cx.given_addrs.list
  valid : ∀ c ∈ requested4 cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 cx.addressing) c

private theorem AddressesHeld.of_same {cx next : iface.context.Context} (held : AddressesHeld cx)
    (addressing : next.addressing = cx.addressing) (given : next.given_addrs = cx.given_addrs) : AddressesHeld next :=
  ⟨by rw [addressing, given]; exact held.asGiven, by rw [addressing]; exact held.valid⟩

/-- What `split` makes of the addresses given. -/
private theorem split_fours {a : given.GivenAddrs} {v4 n4 v6 n6} {routing : given.Routing}
    (split : given.GivenAddrs.split a = ok (v4, n4, v6, n6)) :
    requested4 { v4, n4, v6, n6, routing } = IpGiven.fours a.list := by
  obtain ⟨_, _, _, _, ran, four, -⟩ := IpGiven.given_addrs_split_spec a
  cases Library.ok_inj (ran.symm.trans split)
  exact four

theorem AddressesHeld.start {p : PublicProfile} {state : p.State} (start : PublicNetStart p state) :
    AddressesHeld state.ifaceState.cx := by
  have made := StackEffect.iface_new_addresses start.ifaceNew
  have same : state.ifaceState.cx = start.fresh.cx := by rw [start.iface]
  have none : requested4 state.ifaceState.cx.addressing = [] := by
    rw [same, made.1]; simp [requested4, iface.Addressing.NONE]
  refine ⟨?_, by rw [none]; intro _ h; cases h⟩
  rw [none, same, made.2.1]
  simp [given.GivenAddrs.list, given.GivenAddrs.NONE, IpGiven.fours]

theorem AddressesHeld.step {p : PublicProfile} {before after : p.State} (held : AddressesHeld before.ifaceState.cx)
    (call : PublicCall p before after) : AddressesHeld after.ifaceState.cx := by
  have kept := call.context_kept
  cases call with
  | setIpAddrs cidrs answer next ran =>
    rcases set_ip_addrs_made ran with ⟨-, -, same⟩ | ⟨addrs, _, _, _, _, routing, mid, -, split, -, -, configured, same⟩
    · exact same ▸ held
    obtain ⟨_, installed, context⟩ := StackEffect.iface_configure_context configured
    change AddressesHeld next.cx
    cases answer with
    | false => rw [same]; exact (show mid.cx = _ from context) ▸ held
    | true =>
      have addressing : mid.cx.addressing = _ := congrArg (·.addressing) (show mid.cx = _ from context)
      rw [same]
      refine ⟨?_, ?_⟩
      · change requested4 mid.cx.addressing = _
        rw [addressing]; exact split_fours split
      · change ∀ c ∈ requested4 mid.cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 mid.cx.addressing) c
        rw [addressing]; exact native_configure_held4 installed
  | setRoutes routes answer next ran =>
    change AddressesHeld next.cx
    rcases StackEffect.iface_set_routes_context ran with same | ⟨_, _, _, _, _, routing, split, same⟩
    · exact same ▸ held
    · have four := (split_fours (routing := routing) split).trans held.asGiven.symm
      rw [same]
      exact ⟨four.trans held.asGiven, by rw [four]; exact held.valid⟩
  | connect | drawPort =>
    exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)
  | _ => exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)

#print axioms AddressesHeld.start
#print axioms AddressesHeld.step

end StackGlue.Poll
