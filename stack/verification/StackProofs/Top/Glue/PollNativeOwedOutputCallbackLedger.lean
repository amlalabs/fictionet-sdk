import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import IpLayer.Lemmas.Revalidate

/-! The owed messages a log makes and the ones it sends. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The messages a host event adds to the owed queue. -/
def owedMadeBy : Whole.Ev → List StackBoundary.Frame
  | .icmp4 _ _ _ _ _ owe | .icmp6 _ _ _ _ _ owe | .handBack4 _ _ _ _ owe
  | .completeReasmIcmp4 _ _ _ _ _ _ owe | .completeReasmIcmp6 _ _ _ _ _ _ owe
  | .expireReasm4 _ _ owe => owe
  | .reject6 _ _ _ _ owe | .handBack6 _ _ _ _ owe | .completeReasmReject6 _ _ _ _ _ owe
  | .expireReasm6 _ _ owe => owe.toList
  | _ => []

/-- The owed messages a host event sends. -/
def owedSentBy : Whole.Ev → List StackBoundary.Frame
  | .out _ f => [f]
  | _ => []

/-- The messages a native event adds to the owed queue. -/
def owedMade : IpNativeRoutedEv → List StackBoundary.Frame
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.routedWrap4 ev _ _ _ _ _)
  | .evolved (.routedWrap6 ev _ _ _) | .evolved (.taken ev _ _ _ _) => owedMadeBy ev
  | .evolved (.setting (.group change)) => change.born.toList
  | .evolved (.configuredExpire4 _ _ owe) | .orderedExpire4 _ _ owe => owe
  | _ => []

/-- The owed messages a native event sends. -/
def owedSent : IpNativeRoutedEv → List StackBoundary.Frame
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.routedWrap4 ev _ _ _ _ _)
  | .evolved (.routedWrap6 ev _ _ _) | .evolved (.taken ev _ _ _ _) => owedSentBy ev
  | .evolved (.configuredOut _ f) => [f]
  | _ => []

/-- What a message keeps from when it is made until it leaves: its octets and
its Type of Service. A Redirect or a new IPv6 router can give it a new hop
while it waits. -/
def owedWire (f : StackBoundary.Frame) : List UInt8 × Nat := (f.bytes, f.tos)

theorem forall2_owedWire {P : StackBoundary.Frame → StackBoundary.Frame → Prop}
    {owed owed' : List StackBoundary.Frame}
    (same : List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ P f f') owed owed') :
    owed'.map owedWire = owed.map owedWire := by
  induction same with
  | nil => rfl
  | cons head _ ih => simp [owedWire, head.1, head.2.1, ih]

theorem revalidated6_owedWire {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg st owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) := by
  induction kept with
  | nil => exact .slnil
  | keep4 _ _ ih => exact ih.cons_cons _
  | keep6 _ _ _ _ _ ih => exact ih.cons_cons _
  | drop6 _ _ _ ih => exact ih.cons _

theorem revalidated4_owedWire {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated4 cfg st owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) := by
  induction kept with
  | nil => exact .slnil
  | keep6 _ _ ih => exact ih.cons_cons _
  | keep4 _ _ _ _ ih => exact ih.cons_cons _
  | drop4 _ _ _ ih => exact ih.cons _

theorem filterMap_owedWire {keep : StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ f f', keep f = some f' → owedWire f' = owedWire f) (owed : List StackBoundary.Frame) :
    ((owed.filterMap keep).map owedWire).Sublist (owed.map owedWire) := by
  induction owed with
  | nil => exact .slnil
  | cons f rest ih =>
    cases kept : keep f with
    | none => rw [List.filterMap_cons_none kept]; exact ih.cons _
    | some f' =>
      rw [List.filterMap_cons_some kept, List.map_cons, List.map_cons, same f f' kept]
      exact ih.cons_cons _

end StackGlue.Poll
