import LinkLayer.Top.SendAnyLimit
import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.WakeLate
import LinkLayer.Top.WakeLookup
import LinkLayer.Top.WakeSolicit
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollNetTraceReached

/-! # Link's wake at a reached state, for a deadline that has passed

`PublicReached.link_wake_late`: when a deadline of Neighbor Discovery is overdue at `t + 1`, however long ago it passed,
Link's wake is at `t` or before. It asks that no anycast address was asked for.
`PublicReached.link_wake_by_solicitation`: the same for the first Router Solicitation, which has no such exception.
`PublicReached.link_wake_by_lookup`: the same for an ARP lookup, also where the link has no IPv6. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the Link of a reached state is by its log, for each medium. Only an Ethernet with IPv6 has deadlines of
Neighbor Discovery; the clock of an Ethernet may be behind the log. -/
theorem PublicReached.link_by_medium {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    (∃ (s : p.link.State) (h : List PollLinkEv), BareIpLogRel True m.base.linkCfg s m.linkLog h) ∨
      (∃ clock h, DisabledV6EthClockRel m.base.linkCfg (unlimitedStack state.ifaceState.stack).link clock m.linkLog h) ∨
      ∃ clock h, LinkClockRel m.base.linkCfg (unlimitedStack state.ifaceState.stack).link clock m.linkLog h := by
  have staged : ∃ clock h, (configuredLinkStagedClockLaws p.link p.ip m.base.linkCfg m.base.mtu m.base.medium True).Stage
      (unlimitedStack state.ifaceState.stack).link clock m.linkLog h := by
    rcases reached.lower.lower with staged | aligned
    · have stage := staged.link
      change ((configuredLinkStagedClockLaws p.link p.ip m.base.linkCfg m.base.mtu m.base.medium True).cast
        m.base.linkRel.symm).Stage _ _ _ _ at stage
      rw [LinkStagedClockLaws.cast_stage] at stage
      exact ⟨_, _, stage⟩
    · have rel := aligned.link
      rw [m.base.linkRel] at rel
      exact ⟨_, _, LinkStagedClockLaws.of_rel _ rel⟩
  obtain ⟨_, _, staged⟩ := staged
  cases medium : m.base.medium with
  | Ip => rw [medium] at staged; exact .inl ⟨_, _, staged.1.1⟩
  | Ethernet =>
    rw [medium] at staged
    by_cases six : 1280 ≤ m.base.mtu.val
    · rw [configuredLinkStage_ethernet six] at staged
      exact .inr (.inr ⟨_, _, staged.1⟩)
    · rw [configuredLinkStage_disabledV6 six] at staged
      exact .inr (.inl ⟨_, _, staged.1⟩)

private theorem PublicReached.unlimited_called {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : LinkLayerTop.LinkCalled fictionet_layer_link.memory.Config.DEFAULT False (unlimitedStack state.ifaceState.stack).link :=
  reached.lower.called.set_receive_limit (LinkLayerTop.set_receive_limit_eq ..)

theorem PublicReached.link_wake_late {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (none_ : NoAnycast m.linkLog) :
    ∃ w, p.link.takes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      ∀ t, ¬ Ahead m.base.linkCfg m.linkLog (t + 1) → w.val ≠ U64.max ∧ w.val ≤ t := by
  rcases reached.link_by_medium with ⟨_, _, bare⟩ | ⟨_, _, off⟩ | ⟨_, _, on⟩
  · exact (wake_returns _).imp fun _ ran => ⟨ran, fun _ late => absurd bare.ahead late⟩
  · exact (wake_returns _).imp fun _ ran => ⟨ran, fun _ late => absurd off.at_target.ahead late⟩
  · obtain ⟨w, ran, late⟩ := on.wake_late reached.unlimited_called.puts_nothing_off none_
    exact ⟨w, (LinkLayerTop.wake_any_limit ..).symm.trans ran, late⟩

/-- While the first Router Solicitation has not gone, Link's wake is by the end of the longest delay before it. -/
theorem PublicReached.link_wake_by_solicitation {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ w, p.link.takes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      ∀ t, Unsolicited m.base.linkCfg m.linkLog t → w.val ≠ U64.max ∧ w.val ≤ t := by
  rcases reached.link_by_medium with ⟨_, _, bare⟩ | ⟨_, _, off⟩ | ⟨_, _, on⟩
  · exact (wake_returns _).imp fun _ ran => ⟨ran, fun _ late => absurd late bare.not_unsolicited⟩
  · exact (wake_returns _).imp fun _ ran => ⟨ran, fun _ late => absurd late off.at_target.not_unsolicited⟩
  · obtain ⟨w, ran, late⟩ := on.wake_by_solicitation reached.unlimited_called.puts_nothing_off
    exact ⟨w, (LinkLayerTop.wake_any_limit ..).symm.trans ran, late⟩

/-- While an ARP lookup is due, to ask again or to end, Link's wake is by then. -/
theorem PublicReached.link_wake_by_lookup {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ w, p.link.takes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      ∀ t, LookupDue m.base.linkCfg m.linkLog t → w.val ≠ U64.max ∧ w.val ≤ t := by
  rcases reached.link_by_medium with ⟨_, _, bare⟩ | ⟨_, _, off⟩ | ⟨_, _, on⟩
  · exact (wake_returns _).imp fun _ ran => ⟨ran, fun _ late => absurd late bare.no_lookup_due⟩
  · obtain ⟨w, ran, late⟩ := off.wake_by_lookup m.base.linkHold reached.unlimited_called.puts_nothing_off
    exact ⟨w, (LinkLayerTop.wake_any_limit ..).symm.trans ran, late⟩
  · obtain ⟨w, ran, late⟩ := on.wake_by_lookup m.base.linkHold reached.unlimited_called.puts_nothing_off
    exact ⟨w, (LinkLayerTop.wake_any_limit ..).symm.trans ran, late⟩

#print axioms PublicReached.link_wake_late
#print axioms PublicReached.link_wake_by_lookup

end StackGlue.Poll
