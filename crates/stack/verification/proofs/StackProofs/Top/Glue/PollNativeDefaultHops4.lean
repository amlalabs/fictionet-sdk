import IpLayer.Top.Runs.DefaultRoutes4
import IpLayer.Top.Runs.OwnClock
import StackProofs.Top.Control.Arrive4

/-! # The next hops of owed IPv4 messages, over the events of a call

An event of the host's own chooses the hop of the message it makes and leaves the others (`Answered4`). So
`DefaultHops4` holds after it, while it brings no Redirect. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {log es : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
  {but : List UInt8 → Prop}

/-- An event with a rule of the host's own, that sends nothing, or the end of an IPv4 reassembly. -/
def HostRuled (e : IpNativeRoutedEv) : Prop :=
  (∃ ev, wholeEvent e = some ev ∧ ¬ sendsOrRoutes ev) ∨ ∃ now k owe, e = .orderedExpire4 now k owe

/-- What the event makes the host owe inside the host is of `but`. -/
def Exempt (but : List UInt8 → Prop) (e : IpNativeRoutedEv) : Prop := insideOnly e = true → ∀ f ∈ owedMade e, but f.bytes

theorem exempt_of_outside (outside : es.any insideOnly = false) : ∀ e ∈ es, Exempt but e :=
  fun e member inside => absurd inside (List.any_eq_false.mp outside e member)

/-- The time of the event fits a clock. -/
def FitsClock (c₀ : Config) (e : IpNativeRoutedEv) : Prop := ∀ time, ipNativeRoutedTime c₀ e = some time → time < 2 ^ 64

theorem HostRuled.of_between {now : Nat} (between : Between now e) : HostRuled e := by
  cases e with
  | orderedExpire4 => exact .inr ⟨_, _, _, rfl⟩
  | routedRedirect4 => exact between.elim
  | evolved e =>
    cases e with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev =>
      cases ev <;> first | exact .inl ⟨_, rfl, id⟩ | exact between.elim
    | _ => exact between.elim
  | inHost => exact between.elim

private theorem settingClock_of_wholeEvent {ev : Whole.Ev} (is_ : wholeEvent e = some ev) : e.settingClock = none := by
  unfold wholeEvent at is_
  split at is_ <;> first | rfl | cases is_

theorem HostRuled.quiet (ruled : HostRuled e) : SendsNothing e ∧ e.settingClock = none := by
  rcases ruled with ⟨ev, is_, quiet⟩ | ⟨_, _, _, rfl⟩
  · refine ⟨fun ev' _ rule => ?_, settingClock_of_wholeEvent is_⟩
    rw [rule_of_wholeEvent is_] at rule
    exact (Prod.mk.inj (Option.some.inj rule)).1 ▸ quiet
  · exact ⟨fun _ _ rule => (by cases rule), rfl⟩

private theorem owedMade_of_asks {ev : Whole.Ev} (step : IpNativeRoutedStep c₀ st e st') (is_ : wholeEvent e = some ev)
    (asks : Asks4 ev) : owedMade e = owedMadeBy ev := by
  cases e with
  | evolved e =>
    cases e <;> cases is_ <;> try rfl
    obtain ⟨⟨-, -, -, -, reports⟩, -⟩ := step
    rcases reports with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> (subst report; exact asks.elim)
  | inHost => cases is_; rfl
  | _ => cases is_

/-- **Such an event, with no Redirect, keeps `DefaultHops4`.** -/
theorem _root_.IpLayerTop.DefaultHops4.next (before : DefaultHops4 c₀ log st but) (step : IpNativeRoutedStep c₀ st e st')
    (ruled : HostRuled e) (answered : Answered4 c₀ st e st') (exempt : Exempt but e) (plain : TakesNoRedirect c₀ e)
    (fits : FitsClock c₀ e) : DefaultHops4 c₀ (log ++ [e]) st' but := by
  obtain ⟨stored, routes, hops⟩ := before
  obtain ⟨quiet, setting⟩ := ruled.quiet
  obtain ⟨same, -⟩ := ipNativeRoutedStep_host4 setting quiet step
  refine ⟨stored.step plain step, routes.step stored plain quiet setting step, ?_⟩
  rcases ruled with ⟨ev, is_, silent⟩ | ⟨now, k, owe, rfl⟩
  · by_cases asks : Asks4 ev
    · have made := owedMade_of_asks step is_ asks
      refine hops.made same (made ▸ answered.kept ev is_ asks) fun f inside four => ?_
      obtain ⟨now, time, single, first⟩ := answered.routed ev is_ asks f (made ▸ inside) four.version
      have own := ipNativeRoutedStep_takes_other step (rule_of_wholeEvent is_)
      cases e with
      | inHost => exact .inl (exempt rfl f inside)
      | _ => exact .inr (.inr ⟨fun _ _ _ no => (by cases no), ⟨now, fits now time⟩, time, .of_first routes four.long own single first⟩)
    · refine hops.quiet step ?_
      have still : touchesHops4 ev = false := by
        cases ev <;> first | rfl | exact absurd trivial asks | exact absurd trivial silent
      unfold wholeEvent at is_
      split at is_ <;> cases is_ <;> first | exact still | rfl
  · obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, -, -, _, _, _, -, -, -, each⟩, rfl⟩ := step
    · exact hops.left same fun f inside _ => by simpa using inside
    · refine hops.made same rfl fun f inside four => .inr (.inr ⟨fun _ _ _ no => (by cases no), ⟨now, fits now rfl⟩, rfl, ?_⟩)
      exact .of_first (address := {}) routes four.long (fun _ _ => rfl) (fun to_ => by cases to_) (by
        rw [hostConfigTaking_none]; exact orderedFirstHop_tried6.mpr (each f inside).2.2)

/-- A run of such events. -/
theorem _root_.IpLayerTop.DefaultHops4.run (before : DefaultHops4 c₀ log st but)
    (run : Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧
      (ReasmNoRedirect4 a.q → HostRuled e) ∧ Answered4 c₀ a e b ∧ Exempt but e) es st')
    (plain : ∀ e ∈ es, TakesNoRedirect c₀ e) (fits : ∀ e ∈ es, FitsClock c₀ e) : DefaultHops4 c₀ (log ++ es) st' but := by
  induction run with
  | nil same => subst same; rwa [List.append_nil]
  | snoc _ one ih =>
    have plain := List.forall_mem_append.mp plain
    have fits := List.forall_mem_append.mp fits
    rw [← List.append_assoc]
    have before := ih plain.1 fits.1
    exact before.next one.1 (one.2.1 before.stored) one.2.2.1 one.2.2.2 (plain.2 _ (.head _)) (fits.2 _ (.head _))

theorem AccountedRun.hops4 (run : AccountedRun c₀ st es st') (ruled : ∀ e ∈ es, HostRuled e) (exempt : ∀ e ∈ es, Exempt but e)
    (plain : ∀ e ∈ es, TakesNoRedirect c₀ e) (fits : ∀ e ∈ es, FitsClock c₀ e) (before : DefaultHops4 c₀ log st but) :
    DefaultHops4 c₀ (log ++ es) st' but :=
  before.run (runs_step_mem run fun e inside _ _ one => ⟨one.1, fun _ => ruled e inside, (one.2 []).2.2.2.1, exempt e inside⟩) plain
      fits

/-- What makes an IPv4 message is about no IPv6 packet. -/
private theorem JudgedStep.answered4 (step : JudgedStep c₀ st e st') : Answered4 c₀ st e st' := by
  by_cases asks : ∃ ev, wholeEvent e = some ev ∧ Asks4 ev
  · obtain ⟨ev, is_, asks⟩ := asks
    refine (step.2 (fun ev' p known judged => ?_) []).2.2.2.1
    cases Option.some.inj (is_.symm.trans known)
    cases ev <;> first | exact asks.elim | cases judged
  · exact .other fun ev is_ here => asks ⟨ev, is_, here⟩

theorem JudgedStep.hops4 (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st') (ruled : ∀ e ∈ es, HostRuled e)
    (exempt : ∀ e ∈ es, Exempt but e)
    (plain : ∀ e ∈ es, TakesNoRedirect c₀ e) (fits : ∀ e ∈ es, FitsClock c₀ e) (before : DefaultHops4 c₀ log st but) :
    DefaultHops4 c₀ (log ++ es) st' but :=
  before.run (runs_step_mem run fun e inside _ _ one => ⟨one.1, fun _ => ruled e inside, one.answered4, exempt e inside⟩) plain fits

private theorem AnsweredStep4.ruled (step : AnsweredStep4 c₀ st e st') (plain : TakesNoRedirect c₀ e)
    (stored : ReasmNoRedirect4 st.q) : HostRuled e := by
  rcases step with ⟨step, ⟨⟨_, ends⟩, -⟩ | rule⟩
  · cases e with
    | orderedExpire4 => exact .inr ⟨_, _, _, rfl⟩
    | routedRedirect4 | inHost => cases ends
    | evolved e =>
      cases e with
      | configuredExpire4 => exact (Bool.false_ne_true step.2.1.symm).elim
      | normal ev | routed ev | taken ev =>
        cases ev with
        | refused lost =>
          cases lost <;> cases ends
          all_goals exact .inl ⟨_, rfl, id⟩
        | _ =>
          cases ends
          all_goals exact .inl ⟨_, rfl, id⟩
      | _ => cases ends
  · cases is_ : wholeEvent e with
    | some ev =>
      have kind := (rule.2 ev _ (rule_of_wholeEvent is_)).1
      exact .inl ⟨ev, is_, fun sends => by cases ev <;> first | exact sends | exact kind⟩
    | none =>
      refine absurd plain (rule.1.2.2 ?_ stored)
      cases e with
      | evolved e => cases e <;> first | rfl | cases is_
      | inHost => cases is_
      | _ => rfl

private theorem AnsweredStep4.outside (step : AnsweredStep4 c₀ st e st') : insideOnly e = false := by
  rcases step with ⟨-, ⟨⟨_, ends⟩, -⟩ | rule⟩
  · cases e <;> first | rfl | cases ends
  · exact rule.1.1

/-- A run of an IPv4 arrival that hands no datagram back. -/
theorem RunsAnswered4.hops4 (run : RunsAnswered4 c₀ st es st') (none_ : ∀ e ∈ es, HandsNoneBack c₀ e)
    (plain : ∀ e ∈ es, TakesNoRedirect c₀ e) (fits : ∀ e ∈ es, FitsClock c₀ e) (before : DefaultHops4 c₀ log st but) :
    DefaultHops4 c₀ (log ++ es) st' but :=
  before.run (runs_step_mem run fun e inside _ _ one => ⟨one.1, one.ruled (plain e inside),
    one.2.elim (fun ends => (ends.2 []).2.2.2.1) fun rule => (answerRule4_explained [] one.1 rule (none_ e inside)).2.2.2.1,
    fun here => absurd here (by rw [one.outside]; exact Bool.false_ne_true)⟩)
    plain fits

/-- The time of an event that moved the clock is no later than the last of the log, which IP's clock shows. -/
theorem fitsClock_of_latest {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {now : U64}
    (clock : now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (log ++ es))
    (taken : ∀ e ∈ es, e.refusedInside = false) : ∀ e ∈ es, FitsClock c₀ e :=
  fun e inside time when => (le_latest_of_mem (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) time _
    ⟨e, List.mem_append_right _ inside, (ipMovesTo_outside (taken e inside)).trans when⟩).trans_lt (clock ▸ now.hBounds)

end StackGlue.Poll
