import IpLayer.Top.Form.Draws4
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Top.Routes.DefaultPlace
import IpLayer.Top.Routes.PassedGone
import IpLayer.Top.Runs.Places
import IpLayer.Top.Runs.Setting

/-! # Why IP passes a default route over

IP tries the IPv6 default routes in the order set. It goes on to a later one only when each before it has expired, or the link
reported that its router did not answer (`defaults6_passed`). -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- The router of `row` was reported silent in `told`, or `row` is no default route in force at `now`. -/
def GivenUp6 (told : List Whole.Below) (now : Nat) (row : routes.Route6) : Prop :=
  liveDefault6 now row = false ∨ .unreachable (natBytes 16 row.gateway.val) true ∈ told

theorem GivenUp6.later {told more : List Whole.Below} {now later : Nat} {row : routes.Route6} (gone : GivenUp6 told now row)
    (after : now ≤ later) : GivenUp6 (told ++ more) later row :=
  gone.imp (fun dead => decide_eq_false fun ⟨whole, router, before⟩ =>
    of_decide_eq_false dead ⟨whole, router, after.trans_lt before⟩) (List.mem_append_left _)

/-- After an event the clock stands where it did, or at the time of the event. The default route in use stays, is the first of
routes just set, or is behind one whose router the link reported silent. -/
private theorem step_places (step : IpNativeRoutedStep c₀ st e st') :
    (st'.q.aged = st.q.aged ∨ ipNativeRoutedTime c₀ e = some st'.q.aged) ∧
      (st'.default6 = 0 ∨ st'.routes6 = st.routes6 ∧ (st'.default6 = st.default6 ∨
        ∃ hop, .unreachable hop true ∈ ipNativeRoutedBelow c₀ e ∧
          st'.default6 = st.passed6 st.q.aged (.linkUnreachable hop true))) := by
  have clock {ev : Whole.Ev} {now : Nat} (is : now = ev.agedAfter st.q.aged) :
      now = st.q.aged ∨ ipEvolvedTime c₀ (.normal ev) = some now := by
    cases ev <;> first | exact .inl is | exact .inr (congrArg some is.symm)
  have place (ev : Whole.Ev) (below : ipNativeRoutedBelow c₀ e = ipEvolvedBelow c₀ (.normal ev)) :
      st.passed6 st.q.aged ev = st.default6 ∨ ∃ hop, .unreachable hop true ∈ ipNativeRoutedBelow c₀ e ∧
        st.passed6 st.q.aged ev = st.passed6 st.q.aged (.linkUnreachable hop true) := by
    cases ev with
    | linkUnreachable hop silent =>
      cases silent
      · exact .inl rfl
      · exact .inr ⟨hop, below ▸ List.mem_singleton_self _, rfl⟩
    | _ => exact .inl rfl
  cases e with
  | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
  | inHost =>
    obtain ⟨_, _, move, rfl⟩ := step.inside
    exact ⟨(clock (takenStep_agedAfter move.step :)).imp_right fun at_ => congrArg some (step.2.1 _ at_).symm,
      .inr ⟨rfl, .inl rfl⟩⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨-, -, -, -, -, _, _, -, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | some =>
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step
      exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
  | evolved e =>
    replace step := step.1
    cases e with
    | normal ev =>
      obtain ⟨⟨-, _, ⟨_, ran, rfl⟩, rfl⟩, -⟩ := step
      exact ⟨clock (hostStep_agedAfter ran :), .inr ⟨rfl, place ev rfl⟩⟩
    | routed ev =>
      obtain ⟨-, -, -, -, -, _, ⟨_, ran, rfl⟩, rfl⟩ := step
      exact ⟨clock (Whole.step_agedAfter ran :), .inr ⟨rfl, place ev rfl⟩⟩
    | taken ev =>
      obtain ⟨-, -, -, -, -, -, _, ⟨_, ran, rfl⟩, rfl⟩ := step
      exact ⟨clock (takenStep_agedAfter ran :), .inr ⟨rfl, place ev rfl⟩⟩
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, ⟨_, ⟨_, ran, rfl⟩, rfl⟩, rfl⟩ := step
      exact ⟨.inl (Whole.step_agedAfter ran :), .inr ⟨rfl, .inl rfl⟩⟩
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -, -, -, ⟨_, ran, rfl⟩, rfl⟩ := step
      exact ⟨.inl (Whole.step_agedAfter ran :), .inr ⟨rfl, .inl rfl⟩⟩
    | commit => obtain ⟨-, rfl⟩ := step; exact ⟨.inl rfl, .inl rfl⟩
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨-, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
      | group => obtain ⟨-, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
      | timeout => obtain ⟨_, ran, rfl⟩ := step; exact ⟨.inl (hostStep_agedAfter ran), .inr ⟨rfl, .inl rfl⟩⟩
    | configuredOut => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | configuredOutUnsent => obtain ⟨_, -, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | groupOut => obtain ⟨_, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | groupOutUnsent => obtain ⟨_, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | configuredExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩
    | configuredReconfig6 =>
      obtain ⟨-, -, -, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := step <;> exact ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩⟩

variable {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}

/-- The clock is no later than the last time in the log. -/
theorem aged_le_latest (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    st.q.aged ≤ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log := by
  induction runs with
  | nil start => exact start.1.2.2.2.2.2.2.2.le
  | @snoc _ _ _ e _ step ih =>
    rw [latest_append]
    rcases (step_places step).1 with same | at_
    · omega
    · rw [latest_singleton_some _ e _ at_]; omega

/-- **Every default route before the one in use was given up**: it has expired, or the link reported that its router is silent. -/
theorem defaults6_passed (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ∀ i < st.default6, ∀ row, st.routes6[i]? = some row →
      GivenUp6 (log.flatMap (ipNativeRoutedBelow c₀)) ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log) row := by
  induction runs with
  | nil start => intro i before; rw [start.2.2.2.2.2.1] at before; omega
  | @snoc _ st st' e runs step ih =>
    have clock := aged_le_latest runs
    rw [latest_append, List.flatMap_append, List.flatMap_singleton]
    generalize (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest [e] = time
    have kept : ∀ i < st.default6, ∀ row, st.routes6[i]? = some row → GivenUp6 _ _ row := fun i before row at_ =>
      (ih i before row at_).later (more := ipNativeRoutedBelow c₀ e) (Nat.le_max_left _ time)
    rcases (step_places step).2 with first | ⟨rows, same | ⟨hop, told, moved⟩⟩
    · intro i before; omega
    · rw [rows, same]; exact kept
    · rw [rows, moved]
      refine passedDefault_gone kept (fun row dead => ?_) fun row is => ?_
      · exact (GivenUp6.later (told := []) (.inl dead) (clock.trans (Nat.le_max_left _ _))).imp_right (List.mem_append_right _)
      · exact .inr (List.mem_append_right _ (of_decide_eq_true is ▸ told))

end IpLayerTop
