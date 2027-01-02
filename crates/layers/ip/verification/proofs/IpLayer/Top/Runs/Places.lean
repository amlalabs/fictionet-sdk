import IpLayer.Top.Runs.Routed

/-! # The log decides the order in which the routes are tried

The place of the default route in use moves when a router was silent, and then by the routes that are live at the host's
clock. Both follow from the log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {s t s' t' : IpEvolvedState}

/-- Two hosts at the same clock that use the same default routes. -/
structure SamePlaces (s t : IpEvolvedState) : Prop where
  aged : s.q.aged = t.q.aged
  default4 : s.default4 = t.default4
  default6 : s.default6 = t.default6

theorem SamePlaces.after {ev : Whole.Ev} {q p : Whole.State} (same : SamePlaces s t) (routes4 : s.routes4 = t.routes4)
    (routes6 : s.routes6 = t.routes6) (one : q.aged = ev.agedAfter s.q.aged) (two : p.aged = ev.agedAfter t.q.aged) :
    SamePlaces (s.after ev q) (t.after ev p) where
  aged := by rw [one, two, same.aged]
  default4 := by simp only [IpEvolvedState.passed4, same.aged, same.default4, routes4]
  default6 := by simp only [IpEvolvedState.passed6, same.aged, same.default6, routes6]

theorem hostStep_agedAfter {H : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.HostStep H ch q ev q') : q'.aged = ev.agedAfter q.aged := by
  by_cases reconfig : ev.Reconfig
  · rw [(step.reconfig_frame reconfig).2.2.1]
    cases ev <;> first | rfl | exact absurd reconfig id
  · obtain step | ⟨_, _, rfl, lost⟩ := step.step_or_loses reconfig
    · exact Whole.step_agedAfter step
    · rw [lost.frame]; rfl

theorem takenStep_agedAfter {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg IpLayerHost.ipChoices q ev q') : q'.aged = ev.agedAfter q.aged := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> rfl
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; cases owe <;> rfl
  | refused => rw [Whole.Loses.frame step]; rfl
  | _ => exact Whole.step_agedAfter (takenStep_plain rfl step)

/-- A sent packet moves neither the clock nor a place. -/
private theorem IpEvolvedStep.wrap_keeps {ev : IpEvolvedEv} (step : IpEvolvedStep c₀ s ev s')
    (wrap : (∃ e now address router redirect, ev = .routedWrap4 e now address router redirect) ∨
      ∃ e now address router, ev = .routedWrap6 e now address router) : SamePlaces s' s := by
  rcases wrap with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, ⟨_, ⟨_, sent, rfl⟩, rfl⟩, rfl⟩ := step
    exact ⟨Whole.step_agedAfter sent, rfl, rfl⟩
  · obtain ⟨_, _, _, _, rfl, -, -, -, ⟨_, sent, rfl⟩, rfl⟩ := step
    exact ⟨Whole.step_agedAfter sent, rfl, rfl⟩

theorem SamePlaces.of_kept (same : SamePlaces s t) (one : SamePlaces s' s) (two : SamePlaces t' t) : SamePlaces s' t' :=
  ⟨one.aged.trans (same.aged.trans two.aged.symm), one.default4.trans (same.default4.trans two.default4.symm),
    one.default6.trans (same.default6.trans two.default6.symm)⟩

private theorem SamePlaces.evolved {ev : IpEvolvedEv} (same : SamePlaces s t) (routes4 : s.routes4 = t.routes4)
    (routes6 : s.routes6 = t.routes6) (one : IpEvolvedStep c₀ s ev s') (two : IpEvolvedStep c₀ t ev t') :
    SamePlaces s' t' := by
  cases ev with
  | normal =>
    obtain ⟨⟨-, _, ⟨_, one, rfl⟩, rfl⟩, -⟩ := one
    obtain ⟨⟨-, _, ⟨_, two, rfl⟩, rfl⟩, -⟩ := two
    exact same.after routes4 routes6 (hostStep_agedAfter one :) (hostStep_agedAfter two :)
  | routed =>
    obtain ⟨-, -, -, -, -, _, ⟨_, one, rfl⟩, rfl⟩ := one
    obtain ⟨-, -, -, -, -, _, ⟨_, two, rfl⟩, rfl⟩ := two
    exact same.after routes4 routes6 (Whole.step_agedAfter one :) (Whole.step_agedAfter two :)
  | taken =>
    obtain ⟨-, -, -, -, -, -, _, ⟨_, one, rfl⟩, rfl⟩ := one
    obtain ⟨-, -, -, -, -, -, _, ⟨_, two, rfl⟩, rfl⟩ := two
    exact same.after routes4 routes6 (takenStep_agedAfter one :) (takenStep_agedAfter two :)
  | routedWrap4 => exact same.of_kept (one.wrap_keeps (.inl ⟨_, _, _, _, _, rfl⟩)) (two.wrap_keeps (.inl ⟨_, _, _, _, _, rfl⟩))
  | routedWrap6 => exact same.of_kept (one.wrap_keeps (.inr ⟨_, _, _, _, rfl⟩)) (two.wrap_keeps (.inr ⟨_, _, _, _, rfl⟩))
  | commit => obtain ⟨-, rfl⟩ := one; obtain ⟨-, rfl⟩ := two; exact ⟨same.aged, rfl, rfl⟩
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨-, rfl⟩ := one; obtain ⟨-, rfl⟩ := two; exact { same with }
    | group => obtain ⟨-, -, -, rfl⟩ := one; obtain ⟨-, -, -, rfl⟩ := two; exact { same with }
    | timeout =>
      obtain ⟨_, one, rfl⟩ := one
      obtain ⟨_, two, rfl⟩ := two
      exact { same with aged := by rw [hostStep_agedAfter one, hostStep_agedAfter two, same.aged] }
  | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, _, _, rfl⟩ := two; exact { same with }
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, rfl⟩ := two; exact { same with }
  | groupOut => obtain ⟨_, _, _, rfl⟩ := one; obtain ⟨_, _, _, rfl⟩ := two; exact { same with }
  | groupOutUnsent => obtain ⟨_, _, rfl⟩ := one; obtain ⟨_, _, rfl⟩ := two; exact { same with }
  | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, _, _, rfl⟩ := two; exact { same with }
  | configuredReconfig6 =>
    obtain ⟨-, _, _, _, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := one <;> obtain ⟨-, _, _, _, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := two <;>
      exact { same with }

/-- Every run of a log comes to the same clock and the same default routes in use. -/
theorem ipNativeRoutedRuns_places_det {log : List IpNativeRoutedEv} (one : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log s)
    (two : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log t) : SamePlaces s t := by
  induction one generalizing t with
  | nil made =>
    have made' := ipNativeRoutedRuns_nil_inv two
    exact ⟨made.1.2.2.2.2.2.2.2.trans made'.1.2.2.2.2.2.2.2.symm, made.2.2.2.1.trans made'.2.2.2.1.symm,
      made.2.2.2.2.2.1.trans made'.2.2.2.2.2.1.symm⟩
  | @snoc _ _ _ ev one last ih =>
    obtain ⟨_, two, last'⟩ := ipNativeRoutedRuns_snoc_inv two
    obtain ⟨-, -, routes4, routes6, -⟩ := ipNativeRoutedRuns_det one two
    have same := ih two
    cases ev with
    | evolved => exact same.evolved routes4 routes6 last.1 last'.1
    | inHost =>
      obtain ⟨_, _, first, rfl⟩ := last.inside
      obtain ⟨_, _, second, rfl⟩ := last'.inside
      exact { same with
        aged := (takenStep_agedAfter first.step).trans
          ((congrArg _ same.aged).trans (takenStep_agedAfter second.step).symm) }
    | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := last; obtain ⟨_, _, _, _, _, _, rfl⟩ := last'; exact { same with }
    | routedRedirect4 _ k =>
      cases k with
      | none =>
        obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := last
        obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := last'
        exact { same with }
      | some =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := last
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := last'
        exact { same with }

/-- **Every run of a log tries the routes in the same order.** -/
theorem ipNativeRoutedRuns_tried_det {log : List IpNativeRoutedEv} (one : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log s)
    (two : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log t) : s.tried4 = t.tried4 ∧ s.tried6 = t.tried6 := by
  obtain ⟨-, -, routes4, routes6, -⟩ := ipNativeRoutedRuns_det one two
  have same := ipNativeRoutedRuns_places_det one two
  exact ⟨by rw [IpEvolvedState.tried4, same.default4, routes4], by rw [IpEvolvedState.tried6, same.default6, routes6]⟩

end IpLayerTop
