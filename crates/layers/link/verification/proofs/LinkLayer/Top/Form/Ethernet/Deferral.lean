import LinkLayer.Inv.State.RecordDeferral
import LinkLayer.Top.Deps.NsLateNative
import LinkLayer.Top.Deps.Quiet
import LinkLayer.Lemmas.WakeProgress.HeldQuiet
import LinkLayer.Top.Form.Ethernet.Recover

/-! # The log of an Ethernet link with IPv6 takes a "later"

`LinkConfigRelBody.deferral`: the log grows by one deferral at the link's time, when the timers have run
(`Settled`). It serves the link that was told of it (`markDeferred`) and the one that was not. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
  {cs : LinkConfigState}

/-- The state of the rules after a deferral at `t`. -/
abbrev deferredState (q : _root_.Link.Calls.State) (t : Nat) (src m : Bool) : _root_.Link.Calls.State :=
  { q with nd := { q.nd.withDeferral t src with missedDeadline := m } }

/-- `s'` is the link with the deferral, told of it or not. What was in time stays so, and after it nothing is overdue at
the next time, under any slack. -/
theorem LinkConfigRelBody.deferral (body : LinkConfigRelBody c₀ s l h cs) (settled : LinkLayerNdBridge.Settled s)
    {s' : lm.State} (nd : s'.nd = s.nd) (time : s'.now = s.now) (longer : s.owed_up_len.val ≤ s'.owed_up_len.val)
    (ups : s'.owed_up.val.length = s.owed_up.val.length)
    (solicit : SolicitAtInv s') (cap : ResolutionCapacity s')
    (clean : ∀ {q t}, SettledAt (effectiveConfig c₀ cs) s q t → SettledAt (effectiveConfig c₀ cs) s' q t)
    (inv : ∀ src m, (cs.state.nd.missedDeadline = true ∨ cs.state.nd.Overdue (effectiveConfig c₀ cs) s.now.val →
      m = true) → StateInv (effectiveConfig c₀ cs) s' (deferredState cs.state s.now.val src m)) (now : U64) :
    ∃ cs', LinkConfigRelBody c₀ s' (l ++ [.normal (.deferred s.now.val)]) (h ++ [.deferred (Machines.callTime now)]) cs' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l [.normal (.deferred s.now.val)] s.now.val s.now.val ∧
      ∀ slack, ¬ cs'.state.nd.Overdue { effectiveConfig c₀ cs' with timerSlack := slack } (s.now.val + 1) := by
  classical
  let src : Bool := decide (∃ a, cs.state.nd.assignedUnicast a = true)
  obtain ⟨m, missed⟩ := _root_.Link.Calls.exists_missedAt (effectiveConfig c₀ cs) cs.state.nd s.now.val
  have at_ : cs.state.at s.now.val = cs.state := by
    show ({ cs.state with arp := { cs.state.arp with clock := s.now.val } } : _root_.Link.Calls.State) = cs.state
    rw [← body.inv.clock_eq]
  have step : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.deferred s.now.val)
      (deferredState cs.state s.now.val src m) :=
    ⟨le_of_eq body.inv.clock_eq, m, missed, src, by simp [src], by rw [at_]⟩
  replace inv := inv src m missed.mpr
  have put : (deferredState cs.state s.now.val src m).nd.deferrals s'.now.val = some src := by
    simp [_root_.Link.Calls.NdState.withDeferral, time]
  have late : (deferredState cs.state s.now.val src m).nd.deferrals s'.now.val = some false →
      ¬ cs.state.nd.AwaitsTest → ∀ p ∈ cs.state.nd.owedNs, s'.now.val < LinkLayerProgress.nsDue cs.state.nd p.1 := by
    intro unplaced sends
    rw [put, Option.some.injEq] at unplaced
    rw [time]
    exact nsDue_of_native body.inv (of_decide_eq_false unplaced) settled (fun _ => body.cap_fresh.1.room_for_nd) sends
  have next (slack : Nat) := LinkLayerWakeProgress.not_overdue_next_of_held_under (slack := slack) inv
    (fun unplaced sends p owed => Nat.lt_add_right _ (late unplaced sends p owed))
    (fun unplaced => by rw [put, Option.some.injEq] at unplaced; exact of_decide_eq_false unplaced)
    (by rw [put]; rfl)
    (settled.of_nd nd time longer ups) fun _ => cap.room_for_nd
  refine ⟨{ cs with state := deferredState cs.state s.now.val src m },
    { runs := linkConfigRuns_append_normal body.runs (runs_single step)
      kept := linkConfigKept_extend_normal body.runs (runs_single step) body.kept
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      plain := body.plain.event
      inv
      solicit_at := solicit
      cap_fresh := ⟨cap, body.cap_fresh.2⟩
      quiet := fun _ kept overdue => ?_
      ns_late := fun unplaced sends p owed => (late unplaced sends p owed).le
      quiet_next := fun _ => next (effectiveConfig c₀ cs).timerSlack },
    linkConfig_onTime_of_cleanAt body.runs (runs_single step) body.inv inv body.quiet le_rfl (le_of_eq body.inv.clock_eq)
      fun ⟨met, ahead, live, owed, rows⟩ => clean ⟨?_, fun late => ahead ((overdue_withDeferral _ _ _ _ _).mp late), live, owed,
        rows.imp fun _ _ row => ?_⟩, by rwa [time] at next⟩
  · rw [time] at overdue
    exact absurd (missed.mpr (.inr ((overdue_withDeferral _ _ _ _ _).mp overdue))) (by simpa using kept)
  · exact Bool.eq_false_of_not_eq_true fun late => (missed.mp late).elim (by simp [met]) ahead
  · simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.withDeferral] using row

end LinkLayerForm
