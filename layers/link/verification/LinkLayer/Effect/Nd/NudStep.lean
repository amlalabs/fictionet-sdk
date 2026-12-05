import FictionetLayerLink
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.InState
import LinkLayer.Effect.Nd.Soliciting
import LinkLayer.Effect.Nd.Same
import LinkLayer.Effect.Nd.RetransTimeout

/-! # `nd::nud_step`, the one place proofs read it

One step of address resolution and unreachability detection (RFC 4861
Appendix C) on the entry `e` for the event `ev`. `NudRun e ev r` lists the
outcomes, each stated with the functions the step calls (`in_state`,
`soliciting`, `same`, `retrans_timeout`); `nud_step_effect` says the step
returns `r` exactly when `NudRun e ev r` holds. The equations after it are
the cases callers use many times, proved from `nud_step_effect`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The outcomes of `nd::nud_step e ev`. -/
inductive NudRun : Option nd.Entry → nd.Event → Option nd.Entry × nd.Actions → Prop
  /-- No entry, a packet to send: a new INCOMPLETE entry, solicit by multicast. -/
  | create {router : nd.IsRouter} {a : nd.Actions}
      (solicit : nd.soliciting .Multicast = ok a) :
      NudRun none (.Send router)
        (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router }, a)
  /-- No entry, any other event: still no entry, no actions. -/
  | absent {ev : nd.Event} (notSend : ∀ router, ev ≠ .Send router) :
      NudRun none ev (none, nd.NO_ACTIONS)
  /-- A packet sent through a STALE entry: the entry enters DELAY. -/
  | sendDelay {en : nd.Entry} {router : nd.IsRouter} {e1 : nd.Entry}
      (stale : en.reach = .Stale) (enter : nd.in_state en .Delay = ok e1) :
      NudRun (some en) (.Send router) (some e1, nd.NO_ACTIONS)
  /-- A packet sent through an entry in any other state: the entry is kept. -/
  | sendSame {en : nd.Entry} {router : nd.IsRouter} {r : Option nd.Entry × nd.Actions}
      (notStale : en.reach ≠ .Stale) (same : nd.same (some en) = ok r) :
      NudRun (some en) (.Send router) r
  /-- Upper-layer confirmation of an INCOMPLETE entry: the entry is kept. -/
  | confirmSame {en : nd.Entry} {r : Option nd.Entry × nd.Actions}
      (incomplete : en.reach = .Incomplete) (same : nd.same (some en) = ok r) :
      NudRun (some en) .UpperConfirm r
  /-- Upper-layer confirmation of any other entry: the entry enters REACHABLE. -/
  | confirmReachable {en : nd.Entry} {e1 : nd.Entry}
      (notIncomplete : en.reach ≠ .Incomplete) (enter : nd.in_state en .Reachable = ok e1) :
      NudRun (some en) .UpperConfirm (some e1, nd.NO_ACTIONS)
  /-- ReachableTime ran out on a REACHABLE entry: the entry enters STALE. -/
  | reachableStale {en : nd.Entry} {e1 : nd.Entry}
      (reachable : en.reach = .Reachable) (enter : nd.in_state en .Stale = ok e1) :
      NudRun (some en) .ReachableTimeout (some e1, nd.NO_ACTIONS)
  /-- ReachableTime ran out on an entry in any other state: the entry is kept. -/
  | reachableSame {en : nd.Entry} {r : Option nd.Entry × nd.Actions}
      (notReachable : en.reach ≠ .Reachable) (same : nd.same (some en) = ok r) :
      NudRun (some en) .ReachableTimeout r
  /-- The DELAY timer ran out on a DELAY entry: the entry enters PROBE, solicit by unicast. -/
  | delayProbe {en : nd.Entry} {e1 : nd.Entry} {a : nd.Actions}
      (delay : en.reach = .Delay) (enter : nd.in_state en .Probe = ok e1)
      (solicit : nd.soliciting .Unicast = ok a) :
      NudRun (some en) .DelayTimeout (some e1, a)
  /-- The DELAY timer ran out on an entry in any other state: the entry is kept. -/
  | delaySame {en : nd.Entry} {r : Option nd.Entry × nd.Actions}
      (notDelay : en.reach ≠ .Delay) (same : nd.same (some en) = ok r) :
      NudRun (some en) .DelayTimeout r
  /-- The retransmission timer ran out after `sent` solicitations: `retrans_timeout`. -/
  | retrans {en : nd.Entry} {sent : U8} {r : Option nd.Entry × nd.Actions}
      (retrans : nd.retrans_timeout en sent = ok r) :
      NudRun (some en) (.RetransTimeout sent) r
  /-- The link failed: the entry is dropped, no actions. -/
  | linkFailure {en : nd.Entry} :
      NudRun (some en) .LinkFailure (none, nd.NO_ACTIONS)

/-- Every event on every entry has an outcome. -/
private theorem nud_run_exists (e : Option nd.Entry) (ev : nd.Event) :
    ∃ r, NudRun e ev r := by
  rcases e with _ | en
  · cases ev
    case Send router => exact ⟨_, .create (soliciting_eq _)⟩
    all_goals exact ⟨_, .absent (by intro _ heq; cases heq)⟩
  · cases ev with
    | Send router =>
      by_cases stale : en.reach = .Stale
      · exact ⟨_, .sendDelay stale (in_state_eq _ _)⟩
      · exact ⟨_, .sendSame stale (same_eq _)⟩
    | UpperConfirm =>
      by_cases incomplete : en.reach = .Incomplete
      · exact ⟨_, .confirmSame incomplete (same_eq _)⟩
      · exact ⟨_, .confirmReachable incomplete (in_state_eq _ _)⟩
    | ReachableTimeout =>
      by_cases reachable : en.reach = .Reachable
      · exact ⟨_, .reachableStale reachable (in_state_eq _ _)⟩
      · exact ⟨_, .reachableSame reachable (same_eq _)⟩
    | DelayTimeout =>
      by_cases delay : en.reach = .Delay
      · exact ⟨_, .delayProbe delay (in_state_eq _ _) (soliciting_eq _)⟩
      · exact ⟨_, .delaySame delay (same_eq _)⟩
    | RetransTimeout sent =>
      obtain ⟨r, retrans⟩ := retrans_timeout_total en sent
      exact ⟨r, .retrans retrans⟩
    | LinkFailure =>
      exact ⟨_, .linkFailure⟩

theorem nud_step_of_run (e : Option nd.Entry) (ev : nd.Event) (r : Option nd.Entry × nd.Actions)
    (h : NudRun e ev r) : nd.nud_step e ev = ok r := by
  unfold nd.nud_step
  cases h with
  | create solicit =>
    simp only [solicit, Std.bind_ok]
  | absent notSend =>
    cases ev
    case Send router => exact absurd rfl (notSend router)
    all_goals rfl
  | @sendDelay en router e1 stale enter =>
    obtain ⟨reach, link, router⟩ := en
    simp only at stale
    subst stale
    rw [in_state_eq, ok.injEq] at enter
    subst enter
    simp only [Std.bind_ok, in_state_eq]
    rfl
  | @sendSame en router r notStale same =>
    obtain ⟨reach, link, router⟩ := en
    cases reach
    case Stale => exact absurd rfl notStale
    all_goals
      simp only [Std.bind_ok, same]
      rfl
  | @confirmSame en r incomplete same =>
    obtain ⟨reach, link, router⟩ := en
    simp only at incomplete
    subst incomplete
    simp only [Std.bind_ok, same]
    rfl
  | @confirmReachable en e1 notIncomplete enter =>
    obtain ⟨reach, link, router⟩ := en
    rw [in_state_eq, ok.injEq] at enter
    subst enter
    cases reach
    case Incomplete => exact absurd rfl notIncomplete
    all_goals
      simp only [Std.bind_ok, in_state_eq]
      rfl
  | @reachableStale en e1 reachable enter =>
    obtain ⟨reach, link, router⟩ := en
    simp only at reachable
    subst reachable
    rw [in_state_eq, ok.injEq] at enter
    subst enter
    simp only [Std.bind_ok, in_state_eq]
    rfl
  | @reachableSame en r notReachable same =>
    obtain ⟨reach, link, router⟩ := en
    cases reach
    case Reachable => exact absurd rfl notReachable
    all_goals
      simp only [Std.bind_ok, same]
      rfl
  | @delayProbe en e1 a delay enter solicit =>
    obtain ⟨reach, link, router⟩ := en
    simp only at delay
    subst delay
    rw [in_state_eq, ok.injEq] at enter
    subst enter
    simp only [Std.bind_ok, in_state_eq, solicit]
    rfl
  | @delaySame en r notDelay same =>
    obtain ⟨reach, link, router⟩ := en
    cases reach
    case Delay => exact absurd rfl notDelay
    all_goals
      simp only [Std.bind_ok, same]
      rfl
  | retrans retrans =>
    exact retrans
  | linkFailure =>
    rfl

theorem nud_step_to_run (e : Option nd.Entry) (ev : nd.Event) (r : Option nd.Entry × nd.Actions)
    (h : nd.nud_step e ev = ok r) : NudRun e ev r := by
  obtain ⟨r0, run⟩ := nud_run_exists e ev
  rw [nud_step_of_run e ev r0 run, ok.injEq] at h
  subst h
  exact run

/-- Effect of `nd::nud_step`: its result is exactly one of the `NudRun` outcomes. -/
theorem nud_step_effect (e : Option nd.Entry) (ev : nd.Event) (r : Option nd.Entry × nd.Actions) :
    nd.nud_step e ev = ok r ↔ NudRun e ev r :=
  ⟨nud_step_to_run e ev r, nud_step_of_run e ev r⟩

/-- Every event on every entry returns. -/
theorem nud_step_total (e : Option nd.Entry) (ev : nd.Event) :
    ∃ r, nd.nud_step e ev = ok r :=
  let ⟨r, run⟩ := nud_run_exists e ev
  ⟨r, nud_step_of_run e ev r run⟩

/-- No entry, a packet to send: a new INCOMPLETE entry, solicit by multicast. -/
theorem nud_step_none_send (router : nd.IsRouter) :
    nd.nud_step none (.Send router) =
      ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router },
        { nd.NO_ACTIONS with solicit := .Multicast }) :=
  (nud_step_effect _ _ _).mpr (.create (soliciting_eq _))

/-- No entry, upper-layer confirmation: still no entry, no actions. -/
theorem nud_step_none_confirm :
    nd.nud_step none .UpperConfirm = ok (none, nd.NO_ACTIONS) :=
  (nud_step_effect _ _ _).mpr (.absent (by intro _ heq; cases heq))

/-- A packet sent through a STALE entry: the entry enters DELAY, no actions. -/
theorem nud_step_send_stale {en : nd.Entry} (router : nd.IsRouter) (stale : en.reach = .Stale) :
    nd.nud_step (some en) (.Send router) = ok (some { en with reach := .Delay }, nd.NO_ACTIONS) :=
  (nud_step_effect _ _ _).mpr (.sendDelay stale (in_state_eq _ _))

/-- ReachableTime ran out on a REACHABLE entry: the entry enters STALE, no actions. -/
theorem nud_step_reachable_timeout {en : nd.Entry} (reachable : en.reach = .Reachable) :
    nd.nud_step (some en) .ReachableTimeout = ok (some { en with reach := .Stale }, nd.NO_ACTIONS) :=
  (nud_step_effect _ _ _).mpr (.reachableStale reachable (in_state_eq _ _))

/-- The DELAY timer ran out on a DELAY entry: the entry enters PROBE, solicit by unicast. -/
theorem nud_step_delay_timeout {en : nd.Entry} (delay : en.reach = .Delay) :
    nd.nud_step (some en) .DelayTimeout =
      ok (some { en with reach := .Probe }, { nd.NO_ACTIONS with solicit := .Unicast }) :=
  (nud_step_effect _ _ _).mpr (.delayProbe delay (in_state_eq _ _) (soliciting_eq _))

/-- The retransmission timer: what `retrans_timeout` returns. -/
theorem nud_step_retrans {en : nd.Entry} {sent : U8} {r : Option nd.Entry × nd.Actions}
    (retrans : nd.retrans_timeout en sent = ok r) :
    nd.nud_step (some en) (.RetransTimeout sent) = ok r :=
  (nud_step_effect _ _ _).mpr (.retrans retrans)

end LinkEffect
