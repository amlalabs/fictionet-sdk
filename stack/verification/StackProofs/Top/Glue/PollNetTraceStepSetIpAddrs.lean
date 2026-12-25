import StackProofs.Top.Glue.PollReachedTables
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollNetTraceSaw

/-! The public `setIpAddrs` call moves a reached state to a reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setIpAddrs` made the step `SettingOf` names. A refused list leaves the interface as it was and shows
nothing, and one whose addressing the interface holds changes the kept list alone. Any other list is the `configure` of the addressing made from it, accepted or refused, with the list
kept beside the stack when accepted. -/
theorem PublicCall.setIpAddrs_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface}
      (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
    (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next ran : PublicCall p before
    (before.withIface next)).StepsSaw model := by
  have held := reached.lower.held.set_ip_addrs reached.lower.tablesReady ran
  rcases set_ip_addrs_made ran with
    ⟨refused, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, fits, routed, taken, rfl⟩
  · exact .setting (.quiet _ rfl (.inl ⟨refused, rfl⟩)) reached (Or.inl ⟨refused, rfl, rfl, rfl⟩)
  rcases taken with ⟨holds, rfl, rfl⟩ | ⟨other, configured⟩
  · refine .setting (.quiet _ rfl (.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inl ⟨holds, rfl⟩⟩))
      (reached.sameStack rfl rfl rfl ?_)
      (.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inl ⟨holds, rfl, rfl, rfl⟩⟩)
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
    refine .setting {
        follows, frames, device := by rw [device]; rfl
        ipSteps := ⟨[⟨⟨.own, [_]⟩, model, model⟩],
          .inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inr ⟨other, by cases answer <;> rfl⟩⟩,
          .own follows calls rfl rfl rfl List.prefix_rfl⟩
        bypass := fun _ here => by simp [configurationSeen] at here
        read := fun _ here => by rw [read] at here; cases here
        overLimit := fun _ here => by rw [over] at here; cases here } there
      (Or.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed,
        .inr ⟨other, link, ip, by cases answer <;> exact adds, by cases answer <;> rfl, rfl⟩⟩)

#print axioms PublicCall.setIpAddrs_steps

end StackGlue.Poll
