import LinkLayer.Top.CalledTables
import LinkLayer.Top.ClockBound
import LinkLayer.Top.PullSettles
import StackProofs.Top.Glue.PollLinkAtClock
import StackProofs.Top.Glue.PollLowerCrossed

/-! # After a pull of a poll no address waits to be reported

The pull phase takes Link's notices to IP until there is none, at the clock of the stack. Then no test of an address is
over at that clock, nor any wait of Link's for a neighbor: Link is settled once it is told the time. It has no notice for IP
(`PublicReached.pull_phase_places`). The calls to send that a poll makes after it keep what that says of the addresses
(`link_rests_sends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- No test of an address is over at the clock of the stack, and no report that one is assigned waits for IP. -/
abbrev LinkRests {im : IpMemory} (s : ifaceOn! lm im) : Prop := TestsRest s.stack.last_now False s.stack.link

/-- No wait of Link's for a neighbor or an address is over at the clock of the stack, and Link has no notice left for IP. -/
abbrev LinkPulled {im : IpMemory} (s : ifaceOn! lm im) : Prop :=
  LinkSettled s.stack.last_now (advancedLink s.stack.link s.stack.last_now) (advancedLink s.stack.link s.stack.last_now) ∧
    s.stack.link.owed_up_len = 0#usize

theorem link_rests_sends {owed : Prop} : LinkSends fun now (link : lm.State) => TestsRest now owed link :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advanced, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- Link at the clock of a pull that hands nothing up is settled. -/
private theorem LinkRelated.settles {b : PublicBase p} {link next : p.link.State} {now : U64}
    (related : LinkRelated b (limited core.num.Usize.MAX (advancedLink link now))) (called : LinkCalled .DEFAULT False link)
    (behind : link.now.val ≤ now.val) (low : now.val + 1 < U64.max) (run : p.link.takes.pull link now = ok (.Nothing, next)) :
    LinkSettled now (advancedLink next now) (advancedLink next now) := by
  have after := related.pull_unlimited run
  have called' := called.pull run
  have room : 2 < next.upward_notices.val := by rw [called'.notices_val]; decide
  cases medium : b.medium with
  | Ethernet =>
    exact .of_pull (a := link) (b := next) (.of_limited (related.ethernet medium)) (.of_limited (after.ethernet medium))
      called.ready.1 room behind low run
  | Ip =>
    have quiet := (after.quiet medium).of_limited
    exact .of_bare quiet quiet.medium (called'.advance (advance_eq _ _ now)) room
      (advancedLink_reaches next now) (congrArg (·.val) (pulled_empty run))

/-- **After the pull phase of a poll** Link is as `LinkPulled` says. -/
theorem PublicReached.pull_phase_places (reached : PublicReached p state m) {quiet : Bool} {next : p.Iface}
    {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set)) :
    LinkPulled next := by
  obtain ⟨_, _, maintained⟩ := pull_phase_maintained run
  obtain ⟨_, _, _, pulled, link, -, clock⟩ := maintenance_now_pulls maintained
  have ready := reached.lower.ready
  have half := stack_time_half reached.lower.maxTime
  have low : state.ifaceState.stack.last_now.val + 1 < U64.max := by omega
  unfold LinkPulled
  rw [link, clock]
  rcases pull_drains pulled with ⟨_, drained⟩ | ⟨rfl, empty, early⟩
  · obtain ⟨clock, _, drained⟩ := drain_link_up_drains drained
    rw [clock]
    have rests {l i u r} {now : U64}
        (run : StackEffect.DrainRun (lm := p.link) (im := p.ip) (socketUpper p.tcp p.udp) now l i u r) (low : now.val + 1 < U64.max)
        (related : LinkRelated m.base (limited core.num.Usize.MAX (advancedLink l now))) (called : LinkCalled .DEFAULT False l)
        (behind : l.now.val ≤ now.val) :
        LinkSettled now (advancedLink r.1 now) (advancedLink r.1 now) ∧ r.1.owed_up_len = 0#usize := by
      induction run with
      | stop pull => exact ⟨related.settles called behind low pull, pulled_empty pull⟩
      | taken pull _ _ ih | up pull _ _ _ _ _ ih =>
        exact ih (related.pull_unlimited pull) (called.pull pull)
          (LinkLayerTop.ClockBound.pull behind le_rfl pull)
    exact rests drained low reached.lower.link_at_clock reached.lower.called ready.linkClock
  · have due := ready.linkDue
    have quiet : Quiet state.ifaceState.stack.link state.ifaceState.stack.last_now := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨empty, by scalar_tac⟩, by scalar_tac⟩
    exact ⟨reached.lower.link_at_clock.settles reached.lower.called ready.linkClock low (pull_quiet p.link.mem quiet), empty⟩

end StackGlue.Poll
