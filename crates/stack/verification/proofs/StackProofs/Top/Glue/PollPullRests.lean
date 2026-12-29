import LinkLayer.Top.PlacesKept
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import LinkLayer.Effect.ReceiveLimit.EgressPull

/-! # After a pull of a poll no address waits to be reported

The pull phase takes Link's notices to IP until there is none, at the clock of the stack. Then no test of an address is
over at that clock, nor any wait of Link's for a neighbor, and Link has no notice for IP
(`PublicReached.pull_phase_places`). The calls to send that a poll makes after it keep what that says of the addresses
(`link_rests_sends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerState LinkLayerTop LinkEffect
open LinkReceiveLimit (unboundedReceive unboundedReceive_pull)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- No test of an address is over at the clock of the stack, and no report that one is assigned waits for IP. -/
abbrev LinkRests {im : IpMemory} (s : ifaceOn! lm im) : Prop := TestsRest s.stack.last_now False s.stack.link

/-- No wait of Link's for a neighbor or an address is over at the clock of the stack, and Link has no notice left for IP. -/
abbrev LinkPulled {im : IpMemory} (s : ifaceOn! lm im) : Prop :=
  PlacesRest s.stack.last_now s.stack.link ∧ s.stack.link.owed_up_len = 0#usize

theorem link_rests_sends {owed : Prop} : LinkSends fun now (link : lm.State) => TestsRest now owed link :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advanced, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- A pull of Link, from a state a program reaches. -/
private theorem PublicReached.link_pull_rests (reached : PublicReached p state m) {answer} {link : p.link.State}
    (run : p.link.takes.pull state.ifaceState.stack.link state.ifaceState.stack.last_now = ok (answer, link)) :
    PlacesRest state.ifaceState.stack.last_now link := by
  obtain ⟨clock, ⟨behind, early⟩, held⟩ := reached.link_log_held
  have ready := reached.lower.called.ready.1
  have half := stack_time_half reached.lower.maxTime
  replace run := (unboundedReceive_pull run).1
  suffices rests : PlacesRest state.ifaceState.stack.last_now (unboundedReceive link) from rests.any_limit (limit := link.receive_limit)
  have untested (none_ : ∀ i < state.ifaceState.stack.link.nd.own_len.val, ∀ own,
      state.ifaceState.stack.link.nd.own.val[i]? = some own → own.state = .Assigned)
      (empty : ∀ row ∈ state.ifaceState.stack.link.nd.cache.val, row.address = 0#u128) :=
    ((PlacesKept.refl (.of_empty (a := unboundedReceive state.ifaceState.stack.link)
      (.of_untested ready.unread none_) empty)).pull run).toPlacesRest
  cases medium : m.base.medium <;> simp only [medium, configuredLinkLogRelForMedium] at held
  case Ip =>
    obtain ⟨⟨_, body⟩, -⟩ := held
    exact untested (fun i inside own read => (body.inv.own_assigned i inside own read).assigned) body.inv.cache_empty
  case Ethernet =>
    split at held <;> obtain ⟨⟨_, body⟩, -⟩ := held
    · exact .of_pull (a := unboundedReceive state.ifaceState.stack.link) ready.unread body.inv behind (by omega) run
    · have none_ : state.ifaceState.stack.link.nd.own_len = 0#usize := body.inv.nd_empty.own_len_zero
      exact untested (fun i inside => absurd inside (by simp [none_])) body.inv.nd_empty.cache_empty

/-- **After the pull phase of a poll** Link is as `LinkPulled` says. -/
theorem PublicReached.pull_phase_places (reached : PublicReached p state m) {quiet : Bool} {next : p.Iface}
    {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set)) :
    LinkPulled next := by
  obtain ⟨_, _, maintained⟩ := pull_phase_maintained run
  obtain ⟨_, _, _, pulled, link, -, clock⟩ := maintenance_now_pulls maintained
  unfold LinkPulled
  rw [link, clock]
  rcases pull_drains pulled with ⟨_, drained⟩ | ⟨rfl, empty, early⟩
  · obtain ⟨clock, _, drained⟩ := drain_link_up_drains drained
    rw [clock]
    have rests {l i u r} {now : U64}
        (run : StackEffect.DrainRun (lm := p.link) (im := p.ip) (socketUpper p.tcp p.udp) now l i u r)
        (first : ∀ {answer link}, p.link.takes.pull l now = ok (answer, link) → PlacesRest now link) :
        PlacesRest now r.1 ∧ r.1.owed_up_len = 0#usize := by
      induction run with
      | stop pull => exact ⟨first pull, pulled_empty pull⟩
      | taken pull _ _ ih | up pull _ _ _ _ _ ih => exact ih fun again => ((PlacesKept.refl (first pull)).pull again).toPlacesRest
    exact rests drained reached.link_pull_rests
  · have due := reached.lower.ready.linkDue
    have quiet : Quiet state.ifaceState.stack.link state.ifaceState.stack.last_now := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨empty, by scalar_tac⟩, by scalar_tac⟩
    exact ⟨reached.link_pull_rests (pull_quiet p.link.mem quiet), empty⟩

end StackGlue.Poll
