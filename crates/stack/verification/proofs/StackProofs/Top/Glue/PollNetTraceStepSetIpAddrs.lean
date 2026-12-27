import StackProofs.Top.Glue.PollReachedTables
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceSocketsTold

/-! The public `setIpAddrs` call moves a reached state to a reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Taking the list is a step `AddressesGiven` names. A refused list leaves the interface as it was and shows
nothing, and one whose addressing the interface holds changes the kept list alone. Any other list is the `configure` of the
addressing made from it, accepted or refused, with the list kept beside the stack when accepted. -/
private theorem addresses_given {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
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
          .own follows (.settings adds.settingAt rfl) calls rfl rfl rfl List.prefix_rfl (configurationSeen_reads link ip).2.2.1⟩
        bypass := fun _ here => by simp [configurationSeen] at here
        read := fun _ here => by rw [read] at here; cases here
        overLimit := fun _ here => by rw [over] at here; cases here }, there⟩

/-- `setIpAddrs` made the step `SettingOf` names: the interface took the list, and then the sockets heard of it unless it
was refused. -/
theorem PublicCall.setIpAddrs_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface} {told : p.Sockets}
    (ran : iface.InterfaceOf.set_ip_addrs p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)) :
    (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next told ran : PublicCall p before
      ((before.withIface next).withSockets told)).StepsSaw model := by
  obtain ⟨gives, tells⟩ := StackEffect.set_ip_addrs_ran ran
  obtain ⟨mid, given, named, valid, there⟩ := addresses_given reached gives
  rcases tells with ⟨refused, rfl⟩ | ⟨accepted, syncs⟩
  · exact .setting valid there ⟨mid, given, [], named, .inl ⟨refused, rfl, rfl⟩, (List.append_nil _).symm⟩
  · obtain ⟨_, _, heard, quiet, last⟩ := there.sockets_told syncs
    exact .setting (valid.then_quiet quiet) last ⟨mid, given, _, named, .inr ⟨accepted, heard⟩, rfl⟩

#print axioms PublicCall.setIpAddrs_steps

end StackGlue.Poll
