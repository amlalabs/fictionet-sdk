import LinkLayer.Top.TestsRest
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import LinkLayer.Effect.ReceiveLimit.EgressPull

/-! # After a pull of a poll no address waits to be reported

The pull phase takes Link's notices to IP until there is none, at the clock of the stack. Then no test of an address is
over at that clock and no report that one is assigned waits for IP (`PublicReached.pull_phase_rests`), and the calls to
send that a poll makes after it keep that (`link_rests_sends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop LinkEffect
open LinkReceiveLimit (unboundedReceive unboundedReceive_pull)

set_option autoImplicit false

namespace StackGlue.Poll

/-- No test of an address is over at the clock of the stack, and no report that one is assigned waits for IP. -/
abbrev LinkRests {R MB : Usize} (s : iface.InterfaceOf R MB) : Prop := TestsRest s.stack.last_now False s.stack.link

theorem link_rests_sends {owed : Prop} : LinkSends fun now link => TestsRest now owed link :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advanced, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- A pull of Link, from a state a program reaches. -/
private theorem PublicReached.link_pull_rests (reached : PublicReached p state m) {answer} {link : ArrayLink}
    (run : linkTakes.pull state.ifaceState.stack.link state.ifaceState.stack.last_now = ok (answer, link)) :
    TestsRest state.ifaceState.stack.last_now True link := by
  obtain ⟨clock, ⟨behind, early⟩, held⟩ := reached.link_log_held
  have ready := reached.lower.called.ready.1
  have half := stack_time_half reached.lower.maxTime
  replace run := (unboundedReceive_pull run).1
  suffices rests : TestsRest state.ifaceState.stack.last_now True (unboundedReceive link) from rests.unread
  have untested (none_ : ∀ i < state.ifaceState.stack.link.nd.own_len.val, ∀ own,
      state.ifaceState.stack.link.nd.own.val[i]? = some own → own.state = .Assigned) :=
    (TestsRest.of_untested (a := unboundedReceive state.ifaceState.stack.link) ready.unread none_).pull run
  cases medium : m.base.medium <;> simp only [medium, configuredLinkLogRelForMedium] at held
  case Ip =>
    obtain ⟨⟨_, body⟩, -⟩ := held
    exact untested fun i inside own read => (body.inv.own_assigned i inside own read).assigned
  case Ethernet =>
    split at held <;> obtain ⟨⟨_, body⟩, -⟩ := held
    · exact .of_pull (a := unboundedReceive state.ifaceState.stack.link) ready.unread body.inv behind (by omega) run
    · have none_ : state.ifaceState.stack.link.nd.own_len = 0#usize := body.inv.nd_empty.own_len_zero
      exact untested fun i inside => absurd inside (by simp [none_])

/-- **The pull phase of a poll** leaves no report that an address is assigned waiting for IP. -/
theorem PublicReached.pull_phase_rests (reached : PublicReached p state m) {quiet : Bool} {next : p.Iface}
    {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set)) :
    LinkRests next := by
  obtain ⟨_, _, maintained⟩ := pull_phase_maintained run
  obtain ⟨_, _, _, pulled, link, -, clock⟩ := maintenance_now_pulls maintained
  unfold LinkRests
  rw [link, clock]
  rcases pull_drains pulled with ⟨_, drained⟩ | ⟨rfl, empty, early⟩
  · obtain ⟨clock, _, drained⟩ := drain_link_up_drains drained
    rw [clock]
    have rests {l i u r} {now : U64}
        (run : StackEffect.DrainRun (R := p.R) (MB := p.MB) (socketUpper p.tcp p.udp) now l i u r)
        (first : ∀ {answer link}, linkTakes.pull l now = ok (answer, link) → TestsRest now True link) :
        TestsRest now False r.1 := by
      induction run with
      | stop pull => exact (first pull).emptied (pulled_empty pull)
      | taken pull _ _ ih | up pull _ _ _ _ _ ih => exact ih fun again => (first pull).pull again
    exact rests drained reached.link_pull_rests
  · have due := reached.lower.ready.linkDue
    have quiet : Quiet state.ifaceState.stack.link state.ifaceState.stack.last_now := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨empty, by scalar_tac⟩, by scalar_tac⟩
    exact (reached.link_pull_rests (pull_quiet Mem quiet)).emptied empty

end StackGlue.Poll
