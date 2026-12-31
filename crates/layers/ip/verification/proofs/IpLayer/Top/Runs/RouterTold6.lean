import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Form.TableMoves
import IpLayer.Top.Runs.Setting

/-! # IP goes by the router that the link named last

The IPv6 router that IP has from the link is the one in the last parameters that came up, or none (`router6_told`). -/

open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- The link's parameters, among what comes up. -/
def parametersOf (told : List Whole.Below) : List StackBoundary.LinkParameters :=
  told.filterMap fun | .linkParameters l => some l | _ => none

/-- The router in the last parameters. -/
def routerTold (told : List Whole.Below) : Option (List UInt8) := (parametersOf told).getLast?.bind (·.router)

/-- A step that takes parameters goes on with their router, any other with the one it had. -/
private theorem step_router6 (step : IpNativeRoutedStep c₀ st e st') :
    (parametersOf (ipNativeRoutedBelow c₀ e) = [] ∧ st'.q.six.router = st.q.six.router) ∨
      ∃ l, ipNativeRoutedBelow c₀ e = [.linkParameters l] ∧ st'.q.six.router = l.router := by
  cases e with
  | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact .inl ⟨rfl, rfl⟩
  | inHost => exact .inl ⟨rfl, congrArg (·.router) step.keeps_table.1⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨-, -, -, -, -, _, _, -, -, -, rfl⟩ := step; exact .inl ⟨rfl, rfl⟩
    | some => obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step; exact .inl ⟨rfl, rfl⟩
  | evolved e =>
    replace step := step.1
    cases e with
    | normal e =>
      obtain ⟨⟨quiet, _, ⟨_, host, rfl⟩, rfl⟩, same⟩ := step
      cases e with
      | linkMtu l =>
        refine .inr ⟨l, rfl, ?_⟩
        rcases host with ⟨is, rfl⟩ | ⟨other, _, _, rfl⟩
        · exact is.symm
        · exact absurd (congrArg (·.router) same) other
      | _ => exact .inl ⟨rfl, congrArg (·.router) same⟩
    | commit => obtain ⟨fits, rfl⟩ := step; exact .inl ⟨rfl, fits.router⟩
    | configuredReconfig6 =>
      obtain ⟨⟨-, made⟩, -, -, -, moved⟩ := step
      rcases moved with ⟨l, rfl, rfl⟩ | ⟨report, rfl, rfl⟩ <;> subst made
      · exact .inr ⟨l, rfl, rfl⟩
      · exact .inl ⟨rfl, by cases report <;> rfl⟩
    | routed e =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨-, ordinary, -⟩ := step
      exact .inl ⟨by cases e <;> first | rfl | exact absurd trivial ordinary, congrArg (·.router) table.1⟩
    | taken e =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨-, ordinary, -⟩ := step
      exact .inl ⟨by cases e <;> first | rfl | exact absurd trivial ordinary, congrArg (·.router) table.1⟩
    | routedWrap4 =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      exact .inl ⟨rfl, congrArg (·.router) table.1⟩
    | routedWrap6 =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      exact .inl ⟨rfl, congrArg (·.router) table.1⟩
    | _ => exact .inl ⟨rfl, congrArg (·.router) ((IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)).1⟩

/-- **The IPv6 router that IP has from the link** is the one in the last parameters that came up. -/
theorem router6_told {e4₀ : List Cidr4} {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {six₀ : StartSix}
    (none_ : six₀.table.router = none) {log : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    st.q.six.router = routerTold (log.flatMap (ipNativeRoutedBelow c₀)) := by
  induction runs with
  | nil start =>
    obtain ⟨-, -, -, -, -, -, -, ⟨six, -⟩, -⟩ := start
    exact (congrArg (·.router) six).trans none_
  | snoc _ step ih =>
    rw [List.flatMap_append, List.flatMap_singleton, routerTold, parametersOf, List.filterMap_append,
      ← parametersOf, ← parametersOf]
    rcases step_router6 step with ⟨silent, same⟩ | ⟨l, below, is⟩
    · rw [silent, List.append_nil, same, ih, routerTold]
    · rw [below, is]; simp [parametersOf]

end IpLayerTop
