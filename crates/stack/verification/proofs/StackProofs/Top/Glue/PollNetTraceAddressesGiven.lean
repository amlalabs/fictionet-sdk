import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceSettingCalls
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollPublicSettingsStamped
import StackProofs.Top.Glue.PollReachedTables

/-! # Taking a list of addresses moves a reached state to a reached state, before the sockets hear of it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Taking the list is a step `AddressesGiven` names. A refused list leaves the interface as it was and shows
nothing, and one whose addressing the interface holds changes the kept list alone. Any other list is the `configure` of the
addressing made from it, accepted or refused, with the list kept beside the stack when accepted. -/
theorem PublicReached.addresses_given {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (answer, next)) :
    ∃ after seen, AddressesGiven before.ifaceState cidrs answer next model after seen ∧
      PublicStepValid p before (· = []) (AddressSteps before.ifaceState cidrs answer next) model after seen ∧
      PublicReached p (before.withIface next) after := by
  have held := reached.lower.held.set_ip_addrs reached.lower.tablesReady ran
  rcases set_ip_addrs_made ran with
    ⟨refused, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, fits, routed, taken, rfl⟩
  · exact ⟨model, [], .inl ⟨refused, rfl, rfl, rfl⟩, .nothing rfl (.inl ⟨refused, rfl⟩), reached⟩
  rcases taken with ⟨holds, rfl, rfl⟩ | ⟨other, configured⟩
  · refine ⟨model, [], .inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inl ⟨holds, rfl, rfl, rfl⟩⟩,
      .nothing rfl (.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inl ⟨holds, rfl⟩⟩),
      reached.sameStack rfl rfl rfl ?_⟩
    rw [← reached.lower.held.addressing_of_clear holds.1]
    exact held
  · have run := native_interface_configure_of_run configured
    obtain ⟨link, ip, calls, adds, there⟩ := reached.configured run
      (after := if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid)
      (by cases answer <;> rfl) (by cases answer <;> rfl) (by cases answer <;> rfl) (by
        cases answer with
        | false => exact held
        | true =>
          have shown : mid.cx.addressing = ⟨v4, n4, v6, n6, routing⟩ := congrArg (·.cx.addressing) run.returned
          change AppliedHeld _ ⟨v4, n4, v6, n6, routing⟩
          rw [← shown]
          exact held)
    obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
    have follows := model.configured_follows (if answer then { v4, n4, v6, n6, routing } else model.applied)
      (if answer then linkCallClock before.ifaceState.stack else model.linkTarget) link ip (owed := ⟨mid.stack.ip⟩)
    exact ⟨_, _, .inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed,
        .inr ⟨other, link, ip, by cases answer <;> exact adds, by cases answer <;> rfl, rfl⟩⟩, {
        follows, frames, device := by rw [device]
        ipSteps := ⟨[⟨⟨.own, [_]⟩, model, model⟩],
          .inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inr ⟨other, by cases answer <;> rfl⟩⟩,
          .own follows (.settings adds.settingAt rfl) calls rfl (.same rfl) rfl List.prefix_rfl
              (configurationSeen_reads link ip).2.2.1
            (.more rfl adds.silent)⟩
        bypass := fun _ here => by simp [configurationSeen] at here
        read := fun _ here => by rw [read] at here; cases here
        overLimit := fun _ here => by rw [over] at here; cases here }, there⟩

/-- The interface that took or refused a list is at a public state, before the sockets hear of it. -/
theorem PublicReached.given {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (answer, next)) :
    ∃ mid, PublicReached p (before.withIface next) mid :=
  let ⟨mid, _, _, _, there⟩ := reached.addresses_given ran
  ⟨mid, there⟩

theorem AddressesGiven.follows {p : PublicProfile} {before next : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} {m mid : PublicModel p} {taking : List (PublicObservation p)}
    (gave : AddressesGiven before cidrs answer next m mid taking) : m.Follows taking mid := by
  rcases gave with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl, rfl⟩ | ⟨_, link, ip, _, rfl, rfl⟩⟩
  · exact .refl _
  · exact .refl _
  · exact m.configured_follows _ _ link ip

/-- What it logs is on the clock of the stack. -/
theorem AddressesGiven.stamped {p : PublicProfile} {before : p.State} {next : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} {m mid : PublicModel p} {taking : List (PublicObservation p)}
    (gave : AddressesGiven before.ifaceState cidrs answer next m mid taking) (reached : PublicReached p before m)
    (there : PublicReached p (before.withIface next) mid) :
    Machines.Calls.Stamped m.linkRules m.linkLog before.ifaceState.stack.last_now mid.linkLog ∧
      PublicIpAt m before.ifaceState.stack.last_now mid.ipLog := by
  have follows := gave.follows
  rcases gave with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl, _⟩ | ⟨_, link, ip, adds, _, rfl⟩⟩
  · exact ⟨.refl _ _, .refl _ _⟩
  · exact ⟨.refl _ _, .refl _ _⟩
  · obtain ⟨linkRead, ipRead, _⟩ := configurationSeen_reads (p := p) link ip
    exact reached.lower.settings_stamped there.lower follows.base (linkRead ▸ follows.linkLog) (ipRead ▸ follows.ipLog)
      adds.settingAt adds.requestsPutOff adds.ipTime

#print axioms PublicReached.addresses_given
#print axioms PublicReached.given
#print axioms AddressesGiven.stamped

end StackGlue.Poll
