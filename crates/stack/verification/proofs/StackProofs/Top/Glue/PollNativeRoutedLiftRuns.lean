import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.Finish
import IpLayer.Top.Multicast.ReportsAt
import IpLayer.Top.Runs.TakenStep
import StackProofs.Top.Glue.PollEntryIpOpenedRuns

/-! Runs of IP's rules (`ipNativeRoutedRfc`), beside `IpLayer.Top.Runs`: what an event with a time
of its own keeps, that a run of the older relation is one of
these, and `ipNativeRouted_onTime_of_runs`, by which the events of one call miss no deadline. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {i : Whole.Ids4}

/-- A run of the older relation in which no event ends an IPv4 reassembly is one
of the routed relation. -/
theorem ipNativeEvolvedRuns_toRouted {ctor : Whole.State → Prop} {l : List IpEvolvedEv}
    {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (other : ∀ e ∈ l, e.endsReasm4 = false) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l.map IpNativeRoutedEv.evolved) st := by
  induction h with
  | nil hi => exact .nil hi
  | snoc _ hs ih =>
    rw [List.map_append, List.map_singleton]
    exact .snoc (ih fun e inside => other e (List.mem_append_left _ inside))
      ⟨hs, IpEvolvedEv.noEnd4 (other _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩

/-- An event with a time of its own leaves every setting as it was. -/
theorem ipNativeRoutedStep_keeps_settings {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (timed : ipNativeRoutedTime c₀ e = some t) (hs : IpNativeRoutedStep c₀ st e st') :
    st'.SameSettings st := by
  cases e with
  | evolved ev =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ipEvolvedStep_keeps_settings timed hs.1
    exact ⟨a, b, c, d, ipEvolvedStep_tables timed hs.1, e, f, g⟩
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | inHost _ ev _ =>
    obtain ⟨_, _, move, rfl⟩ := hs.inside
    obtain ⟨loopback, timeout⟩ := ipEvolved_takenStep_lbto move.step
    have about := move.about
    have same : ev.loopbackAfter st.q.loopback = st.q.loopback ∧ ev.timeout4After st.q.timeout4 = st.q.timeout4 := by
      cases ev <;> first | exact ⟨rfl, rfl⟩ | exact False.elim (about.elim (absurd rfl) (absurd rfl))
    exact ⟨rfl, rfl, rfl, rfl, rfl, loopback.trans same.1, timeout.trans same.2,
      (ipEvolved_takenStep_gateway4 move.step :)⟩

theorem ipNativeRouted_overdue_mono {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (hs : IpNativeRoutedStep c₀ st e st')
    (ht : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t := by
  intro hov
  cases e with
  | evolved ev => exact ipNativeEvolved_overdue_mono hs.1 ht hov
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    obtain ⟨k, r, hm, hu, hl⟩ := hov
    exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩
  | routedRedirect4 _ k0 _ _ _ _ =>
    cases k0 with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact hov
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      obtain ⟨k, r, hm, hu, hl⟩ := hov
      exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩
  | inHost now ev taken =>
    have timed := hs.2.1
    obtain ⟨start, q, move, rfl⟩ := hs.inside
    obtain none_ | same := ht
    · cases none_
    rw [← Option.some.inj same] at hov ⊢
    have late := takenStep_overdue (t := now) move.step ?_ hov
    · exact late
    cases time : ipEvolvedTime c₀ (.normal ev) with
    | none => exact .inl time
    | some u => exact .inr (time.trans (congrArg some (timed u time)))

theorem ipNativeRouted_step_keeps_entry {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    {k : Key} {r : Reassembly} {t : Nat}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeRoutedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, ipNativeRoutedTime c₀ e = some te → t ≤ te)
    (hnot : ∀ te, ipNativeRoutedTime c₀ e = some te → ¬ st.q.Overdue te) :
    (k, r) ∈ st'.q.reasm := by
  have untimed : ipNativeRoutedTime c₀ e = none := by
    cases time : ipNativeRoutedTime c₀ e with
    | none => rfl
    | some te => exact absurd ⟨k, r, hmem, hun, lt_of_lt_of_le hlate (hfrom te time)⟩ (hnot te time)
  cases e with
  | evolved ev => exact ipEvolvedStep_untimed_keeps hinv hs.1 hmem hun hsound untimed
  | orderedExpire4 _ _ _ => cases untimed
  | routedRedirect4 | inHost => cases untimed

/-- A log with an overdue datagram cannot be finished: only the timer ends the reassembly, and its time is over. -/
theorem ipNativeRouted_overdue_not_recoverable {l : List IpNativeRoutedEv} {st0 : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (over : st0.q.Overdue t) : ¬ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  intro ⟨ext0, _, hfrom0, finished⟩
  have hlogFin0 := RoutedOnTimeLog.of_finished finished
  obtain ⟨⟨_, hfinRun0, _, _, hreFin0, _⟩, _⟩ := finished
  obtain ⟨k, r, hm, hu, hlate⟩ := over
  have hkeep : ∀ ex : List IpNativeRoutedEv, (∃ rest, ext0 = ex ++ rest) →
      ∀ st', IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ ex) st' → (k, r) ∈ st'.q.reasm := by
    intro ex
    induction ex using List.reverseRecOn with
    | nil =>
      intro _ st' h'; rw [List.append_nil] at h'
      exact (ipNativeRoutedRuns_det hrun0 h').2.2.2.2.1 ▸ hm
    | append_singleton ex0 e ih =>
      intro ⟨rest, hext⟩ st' h'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipNativeRoutedRuns_snoc_inv h'
      have hk1 := ih ⟨e :: rest, by rw [hext]; simp⟩ st1 h1
      exact ipNativeRouted_step_keeps_entry (ipNativeRoutedRuns_specInv h1) hs1 hk1 hu
        (hsound0 k r hm hu) hlate (fun te hte => hfrom0 e (by rw [hext]; simp) te hte)
        (fun te hte => hlogFin0 (l ++ ex0) e rest st1 te (by rw [hext]; simp [List.append_assoc]) h1 hte)
  have := hkeep ext0 ⟨[], by simp⟩ _ (ipNativeRoutedRfcIds4_allowed hfinRun0)
  rw [hreFin0] at this; cases this

/-- Complete `OnTime` bridge for `ipNativeRoutedRfc`. -/
theorem ipNativeRouted_onTime_of_runs {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {t : Nat}
    (floor : 68 ≤ c₀.mtu.val) (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : OwedFits c₀ st.q.owed) (reports : st.ReportsGo c₀)
    (hat : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) l es t t := ipOwnClock_onTime.2 <| by
  intro hrec0
  obtain ⟨ext0, _, _, finished⟩ := id hrec0
  have hlog0 := RoutedOnTimeLog.of_finishes finished
  have hno0 : ¬ st0.q.Overdue t := fun over => ipNativeRouted_overdue_not_recoverable hrun0 hsound0 over hrec0
  have hExt : ∀ (es' : List IpNativeRoutedEv) (st' : IpEvolvedState),
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es') st' →
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es' →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ es') ∧ ¬ st'.q.Overdue t := by
    intro es'
    induction es' using List.reverseRecOn with
    | nil =>
      intro st' h' _; rw [List.append_nil] at h' ⊢
      exact ⟨hlog0, fun hov => hno0 (ipNativeRouted_overdue_runs h' hrun0 hov)⟩
    | append_singleton es1 e ih =>
      intro st' h' hat'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipNativeRoutedRuns_snoc_inv h'
      obtain ⟨hlog1, hno1⟩ := ih st1 h1 (fun x hx => hat' x (List.mem_append_left _ hx))
      have heAt : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t := by
        cases hte : ipNativeRoutedTime c₀ e with
        | none => exact Or.inl rfl
        | some te => exact Or.inr (congrArg some (hat' e (List.mem_append_right _ (by simp)) te hte))
      refine ⟨by rw [← List.append_assoc]; exact ipNativeRouted_onTimeLog_snoc hlog1 h1 (fun te hte => by
        rcases heAt with hn | hs
        · rw [hn] at hte; cases hte
        · rw [hs, Option.some.injEq] at hte; subst hte; exact hno1),
        fun hov => hno1 (ipNativeRouted_overdue_mono hs1 heAt hov)⟩
  obtain ⟨hlog, hno⟩ := hExt es st hrun.runsAny hat
  exact ipNativeRouted_recoverable_of_not_overdue floor hrun hlog hheld howed reports t hno

/-- The events of one call at `at_` that leave the open reassemblies as they were miss no deadline
at `at_`, nor at any time after it: what was not overdue before them is not overdue after them. -/
theorem ipNativeRouted_onTime_from_of_runs {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {at_ : Nat}
    (floor : 68 ≤ c₀.mtu.val) (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : OwedFits c₀ st.q.owed) (reports : st.ReportsGo c₀)
    (hat : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At at_ es)
    (kept : st.q.reasm = st0.q.reasm) {t : Nat} (later : at_ ≤ t) :
    OnTime (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) l es t t := ipOwnClock_onTime.2 <| by
  intro finishable
  have settled : ¬ st.q.Overdue t := fun over =>
    ipNativeRouted_overdue_not_recoverable hrun0 hsound0
      (by unfold Whole.State.Overdue at over ⊢; rwa [kept] at over) finishable
  obtain ⟨ext, _, _, finished⟩ :=
    ipOwnClock_onTime.1 (ipNativeRouted_onTime_of_runs floor hrun0 hsound0 hrun hheld howed reports hat) (finishable.mono later)
  exact ipNativeRouted_recoverable_of_not_overdue floor hrun (.of_finishes finished) hheld howed reports t settled

end RoutedRunTheory

#print axioms ipNativeEvolvedRuns_toRouted
#print axioms ipNativeRouted_overdue_mono
#print axioms ipNativeRouted_overdue_not_recoverable
#print axioms ipNativeRouted_onTime_of_runs
#print axioms ipNativeRouted_onTime_from_of_runs

end StackGlue.Poll
