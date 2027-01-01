import LinkLayer.Top.Calm
import LinkLayer.Top.PlacesKept
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import LinkLayer.Top.PullAnyLimit

/-! # After a pull of a poll no address waits to be reported

The pull phase takes Link's notices to IP until there is none, at the clock of the stack. Then no test of an address is over at
that clock, nor any wait of Link's for a neighbor, and Link has no notice for IP (`PublicReached.pull_phase_places`), and on
Ethernet with IPv6 Link is settled (`PublicReached.pull_phase_calm`). The calls to send that a poll makes after it keep what
that says of the addresses (`link_rests_sends`, `link_calm_sends`). -/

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
  PlacesRest s.stack.last_now s.stack.link ∧ s.stack.link.owed_up_len = 0#usize

theorem link_rests_sends {owed : Prop} : LinkSends fun now (link : lm.State) => TestsRest now owed link :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advanced, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩

theorem link_calm_sends : LinkSends fun now (link : lm.State) => LinkCalm now link where
  want := LinkLayerArp.want_preserves LinkCalm.keeper
  send_to := LinkCalm.send_to
  wrap_resolved := LinkLayerArp.wrap_resolved_preserves LinkCalm.keeper
  advance kept ran := (LinkCalm.keeper.start kept ran).holds
  prepare := LinkLayerArp.prepare_preserves LinkCalm.keeper
  emit := LinkLayerArp.emit_preserves LinkCalm.keeper
  want_retry kept ran := LinkLayerArp.want_preserves LinkCalm.keeper kept (want_of_want_retry _ ran)
  header := LinkCalm.header
  wrap := LinkLayerArp.wrap_preserves LinkCalm.keeper
  pull := LinkCalm.pull

/-- On Ethernet with IPv6 no wait of Link's is over. -/
abbrev PublicCalm {p : PublicProfile} (base : PublicBase p) (s : p.Iface) : Prop :=
  base.medium = .Ethernet → 1280 ≤ base.mtu.val → LinkCalm s.stack.last_now s.stack.link

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- A pull of Link, from a state a program reaches. -/
private theorem PublicReached.link_pull_rests (reached : PublicReached p state m) {answer} {link : p.link.State}
    (run : p.link.takes.pull state.ifaceState.stack.link state.ifaceState.stack.last_now = ok (answer, link)) :
    PlacesRest state.ifaceState.stack.last_now link := by
  obtain ⟨clock, ⟨behind, early⟩, held⟩ := reached.link_log_held
  have ready := (reached.lower.called.set_receive_limit
    (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX)).ready.1
  have half := stack_time_half reached.lower.maxTime
  obtain ⟨_, run, left⟩ := pull_any_receive_limit (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX) run
  cases Library.ok_inj ((LinkLayerTop.set_receive_limit_eq ..).symm.trans left)
  refine (PlacesRest.any_limit (limit := core.num.Usize.MAX)).mp ?_
  have untested (none_ : ∀ i < (unlimitedStack state.ifaceState.stack).link.nd.own_len.val, ∀ own,
      (unlimitedStack state.ifaceState.stack).link.nd.own.val[i]? = some own → own.state = .Assigned)
      (empty : ∀ row ∈ (unlimitedStack state.ifaceState.stack).link.nd.cache.val, row.address = 0#u128) :=
    ((PlacesKept.refl (.of_empty (.of_untested ready none_) empty)).pull run).toPlacesRest
  cases medium : m.base.medium <;> simp only [medium, configuredLinkLogRelForMedium] at held
  case Ip =>
    obtain ⟨⟨_, body⟩, -⟩ := held
    exact untested (fun i inside own read => (body.inv.own_assigned i inside own read).assigned) body.inv.cache_empty
  case Ethernet =>
    split at held <;> obtain ⟨⟨_, body⟩, -⟩ := held
    · exact .of_pull ready body.inv ((congrArg (·.val) (LinkReceiveLimit.limited_now ..)).trans_le behind) (by omega) run
    · have none_ : (unlimitedStack state.ifaceState.stack).link.nd.own_len = 0#usize := body.inv.nd_empty.own_len_zero
      exact untested (fun i inside => absurd inside (by rw [none_]; exact Nat.not_lt_zero i)) body.inv.nd_empty.cache_empty

/-- The last pull of a pull phase hands nothing up. What pulls at the clock of the stack keep holds before it. -/
private theorem PublicReached.pull_phase_last (reached : PublicReached p state m) {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set))
    {Kept : p.link.State → Prop} (first : Kept state.ifaceState.stack.link)
    (pulls : ∀ {a answer b}, Kept a → p.link.takes.pull a state.ifaceState.stack.last_now = ok (answer, b) → Kept b) :
    next.stack.last_now = state.ifaceState.stack.last_now ∧
      ∃ link, Kept link ∧ p.link.takes.pull link state.ifaceState.stack.last_now = ok (.Nothing, next.stack.link) := by
  obtain ⟨_, _, maintained⟩ := pull_phase_maintained run
  obtain ⟨_, _, _, pulled, link, -, clock⟩ := maintenance_now_pulls maintained
  rw [link, clock]
  rcases pull_drains pulled with ⟨_, drained⟩ | ⟨rfl, empty, early⟩
  · obtain ⟨clock, _, drained⟩ := drain_link_up_drains drained
    refine ⟨clock, ?_⟩
    have last {l i u r} {now : U64} (run : StackEffect.DrainRun (lm := p.link) (im := p.ip) (socketUpper p.tcp p.udp) now l i u r)
        (pulls : ∀ {a answer b}, Kept a → p.link.takes.pull a now = ok (answer, b) → Kept b) (kept : Kept l) :
        ∃ link, Kept link ∧ p.link.takes.pull link now = ok (.Nothing, r.1) := by
      induction run with
      | stop pull => exact ⟨_, kept, pull⟩
      | taken pull _ _ ih | up pull _ _ _ _ _ ih => exact ih (pulls kept pull)
    exact last drained pulls first
  · have due := reached.lower.ready.linkDue
    refine ⟨rfl, _, first, pull_quiet p.link.mem ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨empty, by scalar_tac⟩, by scalar_tac⟩

section

variable {quiet : Bool} {next : p.Iface} {set : p.Sockets}

/-- **After the pull phase of a poll** Link is as `LinkPulled` says. -/
theorem PublicReached.pull_phase_places (reached : PublicReached p state m)
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set)) :
    LinkPulled next := by
  have more {a answer b} (kept : PlacesRest state.ifaceState.stack.last_now a)
      (run : p.link.takes.pull a state.ifaceState.stack.last_now = ok (answer, b)) :
      PlacesRest state.ifaceState.stack.last_now b := ((PlacesKept.refl kept).pull run).toPlacesRest
  obtain ⟨clock, a, kept, last⟩ := reached.pull_phase_last run
    (Kept := fun a => a = state.ifaceState.stack.link ∨ PlacesRest state.ifaceState.stack.last_now a) (.inl rfl)
    fun kept run => .inr (kept.elim (fun same => reached.link_pull_rests (same ▸ run)) (more · run))
  exact ⟨clock ▸ kept.elim (fun same => reached.link_pull_rests (same ▸ last)) (more · last), pulled_empty last⟩

/-- **After the pull phase of a poll** no wait of Link's is over, on Ethernet with IPv6. -/
theorem PublicReached.pull_phase_calm (reached : PublicReached p state m)
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set))
    (ethernet : m.base.medium = .Ethernet) (six : 1280 ≤ m.base.mtu.val) : LinkCalm next.stack.last_now next.stack.link := by
  obtain ⟨clock, ⟨behind, early⟩, held⟩ := reached.link_log_held
  simp only [ethernet, configuredLinkLogRelForMedium, six, ↓reduceIte] at held
  have half := stack_time_half reached.lower.maxTime
  have room : 2 < state.ifaceState.stack.link.upward_notices.val := by rw [reached.lower.called.notices_val]; decide
  obtain ⟨same, _, order, last⟩ := reached.pull_phase_last run (Kept := InOrder state.ifaceState.stack.last_now)
    ⟨reached.lower.called.ready.1, by omega, room, clock, _, _, _, held.1, behind, early⟩ .pull
  exact same ▸ .of_pull order last

end

end StackGlue.Poll
