import FictionetLayerLink
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.Soliciting

/-! # `nd::retrans_timeout`, the one place proofs read it

What an entry does when its retransmission timer fires after `sent`
solicitations (RFC 4861 section 7.3.3): INCOMPLETE solicits again by
multicast until `MAX_MULTICAST_SOLICIT`, then drops the entry and reports
the queued packets unreachable; PROBE solicits again by unicast until
`MAX_UNICAST_SOLICIT`, then drops the entry; every other state is kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The outcomes of `nd::retrans_timeout en sent`. -/
inductive RetransRun (en : nd.Entry) (sent : U8) : Option nd.Entry × nd.Actions → Prop
  /-- INCOMPLETE below `MAX_MULTICAST_SOLICIT`: keep the entry, solicit by multicast. -/
  | incompleteResend {a : nd.Actions}
      (incomplete : en.reach = .Incomplete) (below : sent < nd.MAX_MULTICAST_SOLICIT)
      (solicit : nd.soliciting .Multicast = ok a) :
      RetransRun en sent (some en, a)
  /-- INCOMPLETE at `MAX_MULTICAST_SOLICIT`: drop the entry, the queued packets are unreachable. -/
  | incompleteUnreachable
      (incomplete : en.reach = .Incomplete) (spent : ¬ sent < nd.MAX_MULTICAST_SOLICIT) :
      RetransRun en sent (none, { nd.NO_ACTIONS with queued := .Unreachable })
  /-- REACHABLE, STALE or DELAY: keep the entry, no actions. -/
  | idle (idle : en.reach = .Reachable ∨ en.reach = .Stale ∨ en.reach = .Delay) :
      RetransRun en sent (some en, nd.NO_ACTIONS)
  /-- PROBE below `MAX_UNICAST_SOLICIT`: keep the entry, solicit by unicast. -/
  | probeResend {a : nd.Actions}
      (probe : en.reach = .Probe) (below : sent < nd.MAX_UNICAST_SOLICIT)
      (solicit : nd.soliciting .Unicast = ok a) :
      RetransRun en sent (some en, a)
  /-- PROBE at `MAX_UNICAST_SOLICIT`: drop the entry, no actions. -/
  | probeUnreachable
      (probe : en.reach = .Probe) (spent : ¬ sent < nd.MAX_UNICAST_SOLICIT) :
      RetransRun en sent (none, nd.NO_ACTIONS)

theorem retrans_timeout_to_run (en : nd.Entry) (sent : U8) (r : Option nd.Entry × nd.Actions)
    (h : nd.retrans_timeout en sent = ok r) : RetransRun en sent r := by
  obtain ⟨reach, link, router⟩ := en
  unfold nd.retrans_timeout at h
  cases reach
  · by_cases below : sent < nd.MAX_MULTICAST_SOLICIT
    · simp only [eq_true below, ↓reduceIte, soliciting_eq, Std.bind_ok, ok.injEq] at h
      subst h
      exact .incompleteResend rfl below (soliciting_eq _)
    · simp only [eq_false below, ↓reduceIte, ok.injEq] at h
      subst h
      have run := RetransRun.incompleteUnreachable (en := { reach := .Incomplete, link, router })
        rfl below
      rwa [no_actions_eq] at run
  · simp only [ok.injEq] at h
    subst h
    exact .idle (Or.inl rfl)
  · simp only [ok.injEq] at h
    subst h
    exact .idle (Or.inr (Or.inl rfl))
  · simp only [ok.injEq] at h
    subst h
    exact .idle (Or.inr (Or.inr rfl))
  · by_cases below : sent < nd.MAX_UNICAST_SOLICIT
    · simp only [eq_true below, ↓reduceIte, soliciting_eq, Std.bind_ok, ok.injEq] at h
      subst h
      exact .probeResend rfl below (soliciting_eq _)
    · simp only [eq_false below, ↓reduceIte, ok.injEq] at h
      subst h
      exact .probeUnreachable rfl below

theorem retrans_timeout_of_run (en : nd.Entry) (sent : U8) (r : Option nd.Entry × nd.Actions)
    (h : RetransRun en sent r) : nd.retrans_timeout en sent = ok r := by
  unfold nd.retrans_timeout
  cases h with
  | incompleteResend incomplete below solicit =>
    simp only [incomplete, eq_true below, ↓reduceIte, solicit, Std.bind_ok]
  | incompleteUnreachable incomplete spent =>
    simp only [incomplete, eq_false spent, ↓reduceIte, no_actions_eq]
  | idle idle =>
    rcases idle with reach | reach | reach <;> simp only [reach]
  | probeResend probe below solicit =>
    simp only [probe, eq_true below, ↓reduceIte, solicit, Std.bind_ok]
  | probeUnreachable probe spent =>
    simp only [probe, eq_false spent, ↓reduceIte]

/-- Effect of `nd::retrans_timeout`: its result is exactly one of the `RetransRun` outcomes. -/
theorem retrans_timeout_effect (en : nd.Entry) (sent : U8) (r : Option nd.Entry × nd.Actions) :
    nd.retrans_timeout en sent = ok r ↔ RetransRun en sent r :=
  ⟨retrans_timeout_to_run en sent r, retrans_timeout_of_run en sent r⟩

/-- Every retransmission timeout has an outcome. -/
theorem retrans_timeout_total (en : nd.Entry) (sent : U8) :
    ∃ r, nd.retrans_timeout en sent = ok r := by
  rcases reach : en.reach
  · by_cases below : sent < nd.MAX_MULTICAST_SOLICIT
    · exact ⟨_, retrans_timeout_of_run _ _ _ (.incompleteResend reach below (soliciting_eq _))⟩
    · exact ⟨_, retrans_timeout_of_run _ _ _ (.incompleteUnreachable reach below)⟩
  · exact ⟨_, retrans_timeout_of_run _ _ _ (.idle (Or.inl reach))⟩
  · exact ⟨_, retrans_timeout_of_run _ _ _ (.idle (Or.inr (Or.inl reach)))⟩
  · exact ⟨_, retrans_timeout_of_run _ _ _ (.idle (Or.inr (Or.inr reach)))⟩
  · by_cases below : sent < nd.MAX_UNICAST_SOLICIT
    · exact ⟨_, retrans_timeout_of_run _ _ _ (.probeResend reach below (soliciting_eq _))⟩
    · exact ⟨_, retrans_timeout_of_run _ _ _ (.probeUnreachable reach below)⟩

theorem retrans_timeout_incomplete_resend {en : nd.Entry} {sent : U8}
    (incomplete : en.reach = .Incomplete) (below : sent < nd.MAX_MULTICAST_SOLICIT) :
    nd.retrans_timeout en sent = ok (some en, { nd.NO_ACTIONS with solicit := .Multicast }) :=
  (retrans_timeout_effect _ _ _).mpr (.incompleteResend incomplete below (soliciting_eq _))

theorem retrans_timeout_incomplete_unreachable {en : nd.Entry} {sent : U8}
    (incomplete : en.reach = .Incomplete) (spent : ¬ sent < nd.MAX_MULTICAST_SOLICIT) :
    nd.retrans_timeout en sent = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) :=
  (retrans_timeout_effect _ _ _).mpr (.incompleteUnreachable incomplete spent)

theorem retrans_timeout_probe_resend {en : nd.Entry} {sent : U8}
    (probe : en.reach = .Probe) (below : sent < nd.MAX_UNICAST_SOLICIT) :
    nd.retrans_timeout en sent = ok (some en, { nd.NO_ACTIONS with solicit := .Unicast }) :=
  (retrans_timeout_effect _ _ _).mpr (.probeResend probe below (soliciting_eq _))

theorem retrans_timeout_probe_unreachable {en : nd.Entry} {sent : U8}
    (probe : en.reach = .Probe) (spent : ¬ sent < nd.MAX_UNICAST_SOLICIT) :
    nd.retrans_timeout en sent = ok (none, nd.NO_ACTIONS) :=
  (retrans_timeout_effect _ _ _).mpr (.probeUnreachable probe spent)

end LinkEffect
