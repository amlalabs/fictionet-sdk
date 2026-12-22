import IpLayer.Top.Form.Rfc
import IpLayer.Top.Form.RunsBeside

/-! # What the rule about the IPv6 table changes in the running form

A step is the event's move (`IpEvolvedMove`) with one clause: the IPv6 table is the one a report
of the link makes. `Finished` and `controlOnly` ask something of every run of a log, so with fewer
steps they could ask less. On a log the form allows they ask the same: every run of the moves is
there a run of the steps (`ipNativeRouted_runs_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

/-- Two states with the same IPv6 table and as many places. -/
def TableAlike (a b : IpEvolvedState) : Prop :=
  a.q.six = b.q.six ∧ a.places6 = b.places6

theorem TableAlike.of_kept {a b a' b' : IpEvolvedState} (alike : TableAlike a b)
    (first : TableAlike a' a) (second : TableAlike b' b) : TableAlike a' b' :=
  ⟨first.1.trans (alike.1.trans second.1.symm), first.2.trans (alike.2.trans second.2.symm)⟩

theorem ipEvolvedStart_alike {ctor : Whole.State → Prop} {a b : IpEvolvedState}
    (first : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor a) (second : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor b) :
    TableAlike a b :=
  ⟨first.2.2.2.2.2.1.1.trans second.2.2.2.2.2.1.1.symm,
    first.1.2.2.2.2.2.trans second.1.2.2.2.2.2.symm⟩

theorem IpEvolvedStep.move {st st' : IpEvolvedState} {ev : IpEvolvedEv} (step : IpEvolvedStep c₀ st ev st') :
    IpEvolvedMove c₀ st ev st' := by
  cases ev with
  | normal => exact step.1
  | configuredReconfig6 => exact step.2
  | _ => exact step

/-- The plain host changes its table by a report only when the report changes it: of two hosts
alike, one keeps its table if the other does. -/
theorem hostStep_six_alike {H H' : Whole.Hosts} {ch : Whole.Choices} {a b a' b' : Whole.State}
    {ev : Whole.Ev} (quiet : ¬ ev.SetsHost) (alike : a.six = b.six) (first : Whole.HostStep H ch a ev a')
    (kept : a'.six = a.six) (second : Whole.HostStep H' ch b ev b') : b'.six = b.six := by
  cases ev with
  | linkMtu link =>
    rcases second with ⟨_, rfl⟩ | ⟨differs, _⟩
    · rfl
    rcases first with ⟨same, _⟩ | ⟨_, _, _, rfl⟩
    · exact absurd (same.trans (congrArg _ alike)) differs
    · exact absurd ((congrArg Whole.Six.router kept).trans (congrArg _ alike)) differs
  | linkAddress report =>
    rcases second with ⟨_, rfl⟩ | ⟨differs, _⟩
    · rfl
    rw [← alike] at differs
    rcases first with ⟨same, _⟩ | ⟨_, _, _, rfl⟩
    · exact absurd same differs
    · exact absurd (congrArg Whole.Six.configured kept) differs
  | setGateway4 => exact absurd trivial quiet
  | _ => exact Whole.step_six ((Whole.hostStep_iff id).1 second)

/-- The moves that are neither a plain step, nor a commit, nor a report leave the table. -/
theorem IpEvolvedMove.keeps_table {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (plain : ∀ e, ev ≠ .normal e) (commit : ∀ change, ev ≠ .commit change)
    (report : ∀ e e6 gw now six, ev ≠ .configuredReconfig6 e e6 gw now six)
    (move : IpEvolvedMove c₀ st ev st') : TableAlike st' st := by
  cases ev with
  | normal e => exact absurd rfl (plain e)
  | commit change => exact absurd rfl (commit change)
  | configuredReconfig6 e e6 gw now six => exact absurd rfl (report e e6 gw now six)
  | routed => obtain ⟨_, _, _, _, _, _, step, rfl⟩ := move; exact ⟨Whole.step_six step, rfl⟩
  | taken => obtain ⟨_, _, _, _, _, _, _, step, rfl⟩ := move; exact ⟨takenStep_six step, rfl⟩
  | routedWrap4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, moved⟩ := move
    rcases moved with ⟨_, ⟨_, step, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, _, _, rfl⟩ <;>
      exact ⟨(Whole.step_six step :), rfl⟩
  | routedWrap6 =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := move
    exact ⟨(Whole.step_six step :), rfl⟩
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := move; exact ⟨rfl, rfl⟩
    | group => obtain ⟨_, _, _, rfl⟩ := move; exact ⟨rfl, rfl⟩
    | timeout =>
      obtain ⟨_, step, rfl⟩ := move
      exact ⟨Whole.step_six ((Whole.hostStep_iff id).1 step), rfl⟩
  | configuredOut => obtain ⟨_, _, _, _, _, rfl⟩ := move; exact ⟨rfl, rfl⟩
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := move; exact ⟨rfl, rfl⟩
  | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := move; exact ⟨rfl, rfl⟩

/-- Of two states alike, a move of the one is a step if the other takes the same event as a step. -/
theorem IpEvolvedStep.beside {a b a' b' : IpEvolvedState} {ev : IpEvolvedEv} (alike : TableAlike a b)
    (first : IpEvolvedStep c₀ a ev a') (second : IpEvolvedMove c₀ b ev b') :
    IpEvolvedStep c₀ b ev b' ∧ TableAlike a' b' := by
  cases ev with
  | normal ev =>
    obtain ⟨⟨quiet, _, one, rfl⟩, kept⟩ := first
    obtain ⟨quiet', _, two, rfl⟩ := second
    have kept' := hostStep_six_alike quiet alike.1 one kept two
    exact ⟨⟨⟨quiet', _, two, rfl⟩, kept'⟩, alike.of_kept ⟨kept, rfl⟩ ⟨kept', rfl⟩⟩
  | commit =>
    obtain ⟨_, rfl⟩ := first
    exact ⟨second, by obtain ⟨_, rfl⟩ := second; exact ⟨rfl, alike.2⟩⟩
  | configuredReconfig6 =>
    obtain ⟨reported, _, _, one⟩ := first
    refine ⟨⟨by rw [← alike.1, ← alike.2]; exact reported, second⟩, ?_⟩
    obtain ⟨_, _, two⟩ := second
    rcases one with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases two with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨rfl, alike.2⟩
  | _ =>
    exact ⟨second, alike.of_kept
      ((IpEvolvedStep.move first).keeps_table (by simp) (by simp) (by simp))
      (second.keeps_table (by simp) (by simp) (by simp))⟩

theorem NativeExpire4Over.weaker {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (step : IpNativeEvolvedStep c₀ st ev st') : NativeExpire4Over (IpEvolvedMove c₀) c₀ st ev st' := by
  cases ev with
  | configuredExpire4 => exact step
  | _ => simp only [IpNativeEvolvedStep, NativeExpire4Over] at step ⊢; exact step.move

theorem NativeExpire4Over.beside {a b a' b' : IpEvolvedState} {ev : IpEvolvedEv} (alike : TableAlike a b)
    (first : IpNativeEvolvedStep c₀ a ev a') (second : NativeExpire4Over (IpEvolvedMove c₀) c₀ b ev b') :
    IpNativeEvolvedStep c₀ b ev b' ∧ TableAlike a' b' := by
  cases ev with
  | configuredExpire4 =>
    refine ⟨second, ?_⟩
    obtain ⟨_, _, _, _, _, _, rfl⟩ := first
    obtain ⟨_, _, _, _, _, _, rfl⟩ := second
    exact alike
  | _ =>
    simp only [IpNativeEvolvedStep, NativeExpire4Over] at first second ⊢
    exact IpEvolvedStep.beside alike first second

theorem RoutedOver.weaker {st st' : IpEvolvedState} {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st ev st') :
    RoutedOver (NativeExpire4Over (IpEvolvedMove c₀) c₀) c₀ st ev st' := by
  cases ev with
  | evolved => exact ⟨NativeExpire4Over.weaker step.1, step.2⟩
  | orderedExpire4 => exact step
  | routedRedirect4 _ k => cases k <;> exact step

theorem RoutedOver.beside {a b a' b' : IpEvolvedState} {ev : IpNativeRoutedEv} (alike : TableAlike a b)
    (first : IpNativeRoutedStep c₀ a ev a')
    (second : RoutedOver (NativeExpire4Over (IpEvolvedMove c₀) c₀) c₀ b ev b') :
    IpNativeRoutedStep c₀ b ev b' ∧ TableAlike a' b' := by
  cases ev with
  | evolved =>
    obtain ⟨step, alike'⟩ := NativeExpire4Over.beside alike first.1 second.1
    exact ⟨⟨step, second.2⟩, alike'⟩
  | orderedExpire4 =>
    refine ⟨second, ?_⟩
    obtain ⟨_, _, _, _, _, _, rfl⟩ := first
    obtain ⟨_, _, _, _, _, _, rfl⟩ := second
    exact alike
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      refine ⟨second, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := first
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := second
      exact alike
    | some =>
      refine ⟨second, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := first
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := second
      exact alike

/-- The runs of the moves, whatever table a report leads to. -/
abbrev IpNativeRoutedMoves (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (l : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (RoutedOver (NativeExpire4Over (IpEvolvedMove c₀) c₀) c₀) l st

/-- On a log the form allows, and on each first part of it, a run of the moves is a run of the steps. -/
theorem ipNativeRouted_runs_iff {log pre post : List IpNativeRoutedEv}
    (allowed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Allowed log) (part : log = pre ++ post)
    (st : IpEvolvedState) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ pre st ↔ IpNativeRoutedMoves c₀ e4₀ g4 g6 six₀ pre st :=
  runs_prefix_iff (strong := IpNativeRoutedStep c₀)
    (step := RoutedOver (NativeExpire4Over (IpEvolvedMove c₀) c₀) c₀) RoutedOver.weaker
    ipEvolvedStart_alike RoutedOver.beside allowed part st

/-- `Finished` asks of an allowed log what it would ask of the runs of the moves. -/
theorem ipNativeRouted_finished_iff {log : List IpNativeRoutedEv}
    (allowed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Allowed log) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished log ↔
      (∃ st, IpNativeRoutedMoves c₀ e4₀ g4 g6 six₀ log st ∧
        st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none) ∧
      ∀ pre e post st t, log = pre ++ e :: post → IpNativeRoutedMoves c₀ e4₀ g4 g6 six₀ pre st →
        ipNativeRoutedTime c₀ e = some t → ¬ st.q.Overdue t := by
  refine and_congr (exists_congr fun st =>
    and_congr_left' (ipNativeRouted_runs_iff allowed (List.append_nil log).symm st)) ?_
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun st =>
    forall_congr' fun _ => forall_congr' fun part => imp_congr_left (ipNativeRouted_runs_iff allowed part st)

private theorem latest_of_time {E B U W D : Type} {r r' : Machines.Rfc E B U W D} (same : r.time = r'.time)
    (log : List E) : r.latest log = r'.latest log := by
  induction log with
  | nil => rfl
  | cons _ _ ih => simp only [Machines.Rfc.latest, same, ih]

/-- `controlOnly` asks of an allowed log what it would ask of the runs of the moves. -/
theorem ipNativeRouted_controlOnly_iff {log : List IpNativeRoutedEv} {b : Whole.Below}
    (allowed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Allowed log) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly log b ↔
      ∀ st, IpNativeRoutedMoves c₀ e4₀ g4 g6 six₀ log st →
        st.ControlOnlyAt c₀ ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log) b :=
  forall_congr' fun st =>
    (imp_congr_left (ipNativeRouted_runs_iff allowed (List.append_nil log).symm st)).trans
      (Iff.of_eq (congrArg (fun t => _ → st.ControlOnlyAt c₀ t b) (latest_of_time (by rfl) log)))

end IpLayerTop
