import LinkLayer.Lemmas.Progress.SolicitDue
import LinkLayer.Top.Ahead
import LinkLayer.Top.Form.Ethernet.Clock

/-! # Link asks to be woken for the first Router Solicitation

RFC 4861 6.3.7: the first solicitation goes after a delay of at most MAX_RTR_SOLICITATION_DELAY. `Unsolicited c₀ l t`:
by the history `l` that delay is over at `t` and none went. Then the link asks to be woken at `t` or before
(`LinkClockRel.wake_by_solicitation`), however late it is polled and whatever a router advertised. A link without IPv6
never solicits. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {clock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
  {t : Nat}

/-- IPv6 is on, the longest delay before the first Router Solicitation is over at `t`, and none went. -/
def Unsolicited (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (t : Nat) : Prop :=
  ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ cs.state.nd.ipv6Disabled = false ∧
    cs.state.nd.rs = [] ∧ ∃ e, cs.state.nd.enabled = some e ∧ e + 1000 ≤ t

/-- The ticks a link starts with change nothing about it. -/
theorem Unsolicited.after_start {start : List LinkConfigEv} (late : Unsolicited c₀ l t) (ticks : OnlyTicks start)
    (taught : TaughtLate c₀ l) (allowed : (linkConfigRfc c₀).Allowed (start ++ l)) : Unsolicited c₀ (start ++ l) t := by
  obtain ⟨_, runs, on, none_, e, enabled, over⟩ := late
  obtain ⟨cs, whole⟩ := allowed
  obtain ⟨_, runs', same⟩ := ticks_left_out ticks taught whole
  have agree := (linkConfigRuns_agree runs runs').2
  rw [agree.ipv6Disabled_eq] at on
  rw [agree.rs_eq] at none_
  rw [agree.enabled_eq] at enabled
  obtain rfl | ⟨-, -, -, unused, -⟩ := same
  · exact ⟨_, whole, on, none_, e, enabled, over⟩
  · rw [unused] at enabled; cases enabled

/-- While the first solicitation has not gone, the link asks to be woken by the end of the longest delay before it. -/
theorem LinkClockRel.wake_by_solicitation (rel : LinkClockRel c₀ s clock l h)
    (free : LinkEffect.deferredAt s.deferred s.now = false) :
    ∃ w, lm.layer.wake s = ok w ∧ ∀ t, Unsolicited c₀ l t → w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨_, body⟩ := rel
  refine ⟨_, LinkEffect.wake_plain lm.mem s free, fun t ⟨_, runs, _, none_, e, enabled, over⟩ => ?_⟩
  have agree := (linkConfigRuns_agree runs body.at_target.runs).2
  have due := due_by_solicitation body.at_target.inv body.at_target.solicit_at (agree.enabled_eq ▸ enabled)
    (agree.rs_eq ▸ none_)
  change s.due.val ≤ _ at due
  have plain : (LinkEffect.plainWake s).val ≤ s.due.val := by
    unfold LinkEffect.plainWake
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.le_of_lt ‹_›
      · exact Nat.le_refl _
  have := U64.max_eq
  unfold activeAt at due
  omega

/-- Without IPv6 none is waited for. -/
theorem DisabledV6EthConfigRel.not_unsolicited (rel : DisabledV6EthConfigRel c₀ s l h) : ¬ Unsolicited c₀ l t := by
  obtain ⟨_, body⟩ := rel
  rintro ⟨_, runs, on, -⟩
  rw [(linkConfigRuns_agree runs body.runs).2.ipv6Disabled_eq, body.inv.q_ipv6_disabled] at on
  cases on

/-- On bare IP none is waited for. -/
theorem BareIpLogRel.not_unsolicited {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) : ¬ Unsolicited c₀ l t := by
  obtain ⟨_, body⟩ := rel
  rintro ⟨_, runs, -, -, _, enabled, -⟩
  rw [(linkConfigRuns_agree runs body.runs).2.enabled_eq, body.inv.nd_enabled_none] at enabled
  cases enabled

end LinkLayerForm
