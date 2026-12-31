import StackProofs.Top.Glue.PollNativeRoutedLiftBase

/-! The owed messages that IP's log sends, in order, each with the clock of its event. -/

open FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The owed messages a host event sends, with its clock. -/
def ipOwedOutputsBy : Whole.Ev → List (Nat × StackBoundary.Frame)
  | .out now frame => [(now, frame)]
  | _ => []

/-- The owed messages and the reports of groups an event of IP's log sends, with its clock. -/
def ipOwedOutputsOf : IpNativeRoutedEv → List (Nat × StackBoundary.Frame)
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.taken ev _ _ _ _)
  | .evolved (.routedWrap4 ev _ _ _ _) | .evolved (.routedWrap6 ev _ _ _) => ipOwedOutputsBy ev
  | .evolved (.configuredOut now frame) | .evolved (.groupOut now _ frame) => [(now, frame)]
  | _ => []

/-- The owed messages IP's log sends. -/
def ipOwedOutputs (log : List IpNativeRoutedEv) : List (Nat × StackBoundary.Frame) :=
  log.flatMap ipOwedOutputsOf

theorem ipOwedOutputs_append (a b : List IpNativeRoutedEv) :
    ipOwedOutputs (a ++ b) = ipOwedOutputs a ++ ipOwedOutputs b := List.flatMap_append

/-- The event is one that no transport's turn and no arrival has: it gives one of IP's owed messages or a report of a group to
the link, or it sets what a call of the program sets (the gateway, the loopback setting, the reassembly timeout). -/
def offTurn : IpNativeRoutedEv → Bool
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.taken ev _ _ _ _)
  | .evolved (.routedWrap4 ev _ _ _ _) | .evolved (.routedWrap6 ev _ _ _) =>
    match ev with
    | .out .. | .outUnsent .. | .setGateway4 .. | .setLoopback _ | .setReassemblyTimeout .. => true
    | _ => false
  | .evolved (.configuredOut ..) | .evolved (.configuredOutUnsent ..)
  | .evolved (.groupOut ..) | .evolved (.groupOutUnsent ..) => true
  | _ => false

/-- Those events of the log. -/
def ipOffTurn (log : List IpNativeRoutedEv) : List IpNativeRoutedEv := log.filter offTurn

theorem ipOffTurn_append (a b : List IpNativeRoutedEv) : ipOffTurn (a ++ b) = ipOffTurn a ++ ipOffTurn b := List.filter_append ..

private theorem ipOwedOutputs_of_offTurn (log : List IpNativeRoutedEv) : ipOwedOutputs log = ipOwedOutputs (ipOffTurn log) := by
  induction log with
  | nil => rfl
  | cons ev log ih =>
    change ipOwedOutputsOf ev ++ ipOwedOutputs log = _
    rw [ih]
    unfold ipOffTurn
    rw [List.filter_cons]
    split
    · rfl
    · rename_i no
      have none_ : ipOwedOutputsOf ev = [] := by
        cases ev with
        | evolved ev =>
          cases ev with
          | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev <;> first | rfl | exact absurd rfl no
          | configuredOut | groupOut => exact absurd rfl no
          | _ => rfl
        | _ => rfl
      rw [none_]; rfl

/-- Logs with the same such events send the same owed messages. -/
theorem ipOwedOutputs_congr {a b : List IpNativeRoutedEv} (same : ipOffTurn a = ipOffTurn b) : ipOwedOutputs a = ipOwedOutputs
    b := by
  rw [ipOwedOutputs_of_offTurn a, same, ← ipOwedOutputs_of_offTurn]

/-- A call of the program that sets the gateway, the loopback setting or the reassembly timeout. -/
def setsHost : Whole.FromTransport → Bool
  | .setGateway4 .. | .setLoopback _ | .setReassemblyTimeout _ => true
  | _ => false

/-- An event about a datagram from above is none of them. -/
theorem offTurn_of_asked {c₀ : fictionet_layer_ip.Config} {ev : IpNativeRoutedEv}
    (above : (∃ asked, .send asked ∈ ipNativeRoutedAbove c₀ ev) ∨ ∃ asked, .request asked ∈ ipNativeRoutedAbove c₀ ev) : offTurn ev
        = false := by
  cases ev with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev =>
      cases ev <;> first | rfl | (rcases above with ⟨_, above⟩ | ⟨_, above⟩ <;>
          (first | (cases above; done) | cases List.mem_singleton.mp above))
    | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent =>
      rcases above with ⟨_, above⟩ | ⟨_, above⟩ <;> cases above
    | _ => rfl
  | _ => rfl

/-- Nor is an event that hands nothing down and is no such call. -/
theorem offTurn_of_silent {c₀ : fictionet_layer_ip.Config} {ev : IpNativeRoutedEv} (none_ : ipNativeRoutedDown c₀ ev = [])
    (sets : ∀ asked ∈ ipNativeRoutedAbove c₀ ev, setsHost asked = false) : offTurn ev = false := by
  cases ev with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev =>
      cases ev <;> first | rfl | (cases none_; done) | exact Bool.noConfusion (sets _ (List.mem_singleton_self _))
    | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent => cases none_
    | _ => rfl
  | _ => rfl

theorem ipOffTurn_of_silent {c₀ : fictionet_layer_ip.Config} {es : List IpNativeRoutedEv}
    (none_ : es.flatMap (ipNativeRoutedDown c₀) = [])
    (sets : ∀ asked ∈ es.flatMap (ipNativeRoutedAbove c₀), setsHost asked = false) : ipOffTurn es = [] :=
  List.filter_eq_nil_iff.mpr fun ev listed => by
    rw [offTurn_of_silent (List.flatMap_eq_nil_iff.mp none_ ev listed) fun asked here =>
        sets asked (List.mem_flatMap.mpr ⟨ev, listed, here⟩)]
    exact Bool.false_ne_true

end StackGlue.Poll
