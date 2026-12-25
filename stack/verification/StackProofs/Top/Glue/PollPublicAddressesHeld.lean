import IpLayer.Top.Given.Split
import IpLayer.Top.HostAddresses
import StackProofs.Effect.AddressCount
import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollPublicContextKept

/-! # The addresses the interface answers from are ones a host may hold

`AddressesHeld`: the addresses the context answers from are those the interface was given, and each is one a
host may hold (`NotForHosts4` and `NotForHosts6` say which are not: a prefix over 32 bits, the unspecified
address, a group, and so on). It holds of a new interface and every public call keeps it: `set_ip_addrs` takes no
list that IP refuses, and `set_routes` makes the addressing again from the addresses given before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

/-- `Stack.configure` accepts no IPv6 address a host may not hold. -/
theorem native_configure_held6 {R MB : Usize} {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    ∀ c ∈ addrs6.val.take n6.val, ¬ IpLayerTop.NotForHosts6 c := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  have size : addrs6.val.length = 8 := addrs6.property
  have count := StackEffect.address_count_val stages.length6
  have front : addrs6.val.take stages.len6.val = addrs6.val.take n6.val := by
    by_cases less : n6.val ≤ 8
    · rw [count, Nat.min_eq_left less]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have slice : stages.valid6.val = addrs6.val.take stages.len6.val := by
    obtain ⟨sl, run, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := stages.len6 } (Array.to_slice addrs6)
        (by simp [Array.to_slice, Slice.length]; omega))
    have same : sl = stages.valid6 := Library.ok_inj (run.symm.trans stages.prefix6)
    rw [← same]
    simpa [List.slice, Array.val_to_slice] using value
  obtain ⟨answer, validRun, refused⟩ :=
    IpLayerTop.addrs_valid_answers (StackEffect.Tx.ipMem R MB) stages.valid4 stages.valid6
  obtain rfl := Library.ok_inj (validRun.symm.trans stages.valid)
  intro c mem no
  rw [← front, ← slice] at mem
  exact Bool.noConfusion (refused.mpr (.inr ⟨c, mem, no⟩))

structure AddressesHeld (cx : iface.context.Context) : Prop where
  asGiven : requested4 cx.addressing = IpGiven.fours cx.given_addrs.list
  valid : ∀ c ∈ requested4 cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 cx.addressing) c
  asGiven6 : requested6 cx.addressing = IpGiven.sixes cx.given_addrs.list
  valid6 : ∀ c ∈ requested6 cx.addressing, ¬ IpLayerTop.NotForHosts6 c

private theorem AddressesHeld.of_same {cx next : iface.context.Context} (held : AddressesHeld cx)
    (addressing : next.addressing = cx.addressing) (given : next.given_addrs = cx.given_addrs) : AddressesHeld next :=
  ⟨by rw [addressing, given]; exact held.asGiven, by rw [addressing]; exact held.valid,
    by rw [addressing, given]; exact held.asGiven6, by rw [addressing]; exact held.valid6⟩

/-- What `split` makes of the addresses given. -/
private theorem split_lists {a : given.GivenAddrs} {v4 n4 v6 n6} {routing : given.Routing}
    (split : given.GivenAddrs.split a = ok (v4, n4, v6, n6)) :
    requested4 { v4, n4, v6, n6, routing } = IpGiven.fours a.list ∧
      requested6 { v4, n4, v6, n6, routing } = IpGiven.sixes a.list := by
  obtain ⟨_, _, _, _, ran, four, -, -, six, -⟩ := IpGiven.given_addrs_split_spec a
  cases Library.ok_inj (ran.symm.trans split)
  exact ⟨four, six⟩

theorem AddressesHeld.start {p : PublicProfile} {state : p.State} (start : PublicNetStart p state) :
    AddressesHeld state.ifaceState.cx := by
  have made := StackEffect.iface_new_addresses start.ifaceNew
  have same : state.ifaceState.cx = start.fresh.cx := by rw [start.iface]
  have none4 : requested4 state.ifaceState.cx.addressing = [] := by
    rw [same, made.1]; simp [requested4, iface.Addressing.NONE]
  have none6 : requested6 state.ifaceState.cx.addressing = [] := by
    rw [same, made.1]; simp [requested6, iface.Addressing.NONE]
  refine ⟨?_, by rw [none4]; exact nofun, ?_, by rw [none6]; exact nofun⟩
  · rw [none4, same, made.2.1]; simp [given.GivenAddrs.list, given.GivenAddrs.NONE, IpGiven.fours]
  · rw [none6, same, made.2.1]; simp [given.GivenAddrs.list, given.GivenAddrs.NONE, IpGiven.sixes]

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
      refine ⟨?_, ?_, ?_, ?_⟩
      · change requested4 mid.cx.addressing = _
        rw [addressing]; exact (split_lists split).1
      · change ∀ c ∈ requested4 mid.cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 mid.cx.addressing) c
        rw [addressing]; exact native_configure_held4 installed
      · change requested6 mid.cx.addressing = _
        rw [addressing]; exact (split_lists split).2
      · change ∀ c ∈ requested6 mid.cx.addressing, ¬ IpLayerTop.NotForHosts6 c
        rw [addressing]; exact native_configure_held6 installed
  | setRoutes routes answer next ran =>
    change AddressesHeld next.cx
    rcases StackEffect.iface_set_routes_context ran with same | ⟨_, _, _, _, _, routing, split, same⟩
    · exact same ▸ held
    · obtain ⟨four, six⟩ := split_lists (routing := routing) split
      rw [same]
      exact ⟨four, by rw [four.trans held.asGiven.symm]; exact held.valid,
        six, by rw [six.trans held.asGiven6.symm]; exact held.valid6⟩
  | connect | drawPort =>
    exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)
  | _ => exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)

#print axioms AddressesHeld.start
#print axioms AddressesHeld.step

end StackGlue.Poll
