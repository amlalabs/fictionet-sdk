import LinkLayer.Top.Form.Finish
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Form.Ethernet.Recover

/-! # A state of the form is finished in time, or it is too late

`TooLate c₀ cs t`: a deadline of Neighbor Discovery is missed, or passes before `t` with no deferral left
that excuses it. No event mends that (`TooLate.step`, `TooLate.same`, `TooLate.not_done`). On Ethernet with
IPv6 there is no third case (`LinkConfigRelBody.finishes_or_late`). -/

open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {cs next : LinkConfigState} {t : Nat}

def TooLate (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) (t : Nat) : Prop :=
  cs.state.nd.missedDeadline = true ∨
    cs.state.nd.Overdue (effectiveConfig c₀ cs) t ∧ ∀ x, t ≤ x → cs.state.nd.deferrals x = none

/-- It reads Neighbor Discovery alone, and no setting that moves. -/
theorem TooLate.same (late : TooLate c₀ cs t) (nd : next.state.nd = cs.state.nd) : TooLate c₀ next t := by
  unfold TooLate
  rw [nd]
  exact late

theorem TooLate.not_done (late : TooLate c₀ cs t) : ¬ _root_.Link.Calls.Done (effectiveConfig c₀ cs) cs.state := by
  intro done
  rcases late with missed | ⟨overdue, -⟩
  · rw [done.2.2.1] at missed
    cases missed
  · exact LinkLayerProgress.overdue_not_done overdue done

/-- An event of Link's rules at `t` or later leaves it too late. One with no time is Link's own. -/
theorem TooLate.step (late : TooLate c₀ cs t) {e : _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (took : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state e q)
    (own : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none →
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).Own e)
    (later : ∀ t', (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some t' → t ≤ t') :
    TooLate c₀ { cs with state := q } t := by
  rcases late with missed | ⟨overdue, none_⟩
  · exact .inl (LinkLayerProgress.step_missedDeadline_mono took missed)
  · cases timed : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e with
    | none =>
      refine .inr ⟨LinkLayerProgress.untimed_own_preserves_overdue took (own timed) timed overdue, ?_⟩
      rw [LinkLayerProgress.untimed_own_keeps_deferrals took (own timed) timed]
      exact none_
    | some t' =>
      exact .inl (LinkLayerProgress.timed_step_sets_missed took timed
        (LinkLayerProgress.overdue_mono overdue (later t' timed) none_))

/-- Two runs over one log agree on it. -/
theorem TooLate.agree (late : TooLate c₀ cs t) (agree : LinkLayerProgress.StateAgree cs.state next.state) :
    TooLate c₀ next t := by
  rcases late with missed | ⟨overdue, none_⟩
  · exact .inl (by rw [← agree.missedDeadline_eq]; exact missed)
  · exact .inr ⟨(agree.overdue_iff (c := effectiveConfig c₀ cs) t).mp overdue,
      fun x le => by rw [← agree.deferrals_eq]; exact none_ x le⟩

theorem TooLate.not_recoverable (late : TooLate c₀ cs t) {l : List LinkConfigEv}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    ¬ (linkConfigRfc c₀).Recoverable l t := by
  rcases late with missed | ⟨overdue, none_⟩
  · exact linkConfig_missedDeadline_not_recoverable runs missed t
  · exact linkConfig_overdue_not_recoverable runs overdue none_

/-- An IPv4 address taken or given up leaves Neighbor Discovery as it is. -/
theorem address4_keeps_nd {rq : StackBoundary.Address4Request} {q : _root_.Link.Calls.State}
    (took : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.address4 rq) q) : q.nd = cs.state.nd := by
  cases rq with
  | install _ => simp [_root_.Link.Calls.Step] at took; rw [took]; split <;> rfl
  | withdraw _ => simp [_root_.Link.Calls.Step] at took; rw [took]

theorem LinkConfigRelBody.finishes_or_late {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (body : LinkConfigRelBody c₀ s l h cs) (le : s.now.val ≤ t) : Finishes c₀ cs t ∨ TooLate c₀ cs t := by
  by_cases missed : cs.state.nd.missedDeadline = true
  · exact .inr (.inl missed)
  have clean := Bool.eq_false_of_not_eq_true missed
  by_cases overdue : cs.state.nd.Overdue (effectiveConfig c₀ cs) t
  · exact .inr (.inr ⟨overdue, no_deferral_of_quiet body.inv body.quiet clean le overdue⟩)
  obtain ⟨dropped, live, perm, gone, held⟩ := body.inv.owed_nd_rel
  cases dropped with
  | nil =>
    exact .inl (linkConfig_not_overdue_finishes body.inv clean overdue (by rw [body.inv.clock_eq]; exact le)
      perm held)
  | cons x rest =>
    obtain ⟨⟨-, any⟩, bad | ⟨ready, past, none_⟩⟩ := gone x List.mem_cons_self
    · exact absurd bad missed
    · refine absurd ⟨body.inv.ipv6_enabled, .inr (.inr (.inr (.inl ⟨x, ?_, any, ready, ?_, ?_⟩)))⟩ overdue
      · exact perm.mem_iff.mpr List.mem_cons_self
      · have : maxAnycastDelayTime = 1000 := rfl
        omega
      · rintro ⟨s', held', -⟩
        rw [none_ (t - 1) (by omega)] at held'
        cases held'

end LinkLayerForm
