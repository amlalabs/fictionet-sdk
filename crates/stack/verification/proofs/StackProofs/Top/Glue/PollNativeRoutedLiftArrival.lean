import IpLayer.Top.Runs.Counted4
import RfcFormIpReading

/-! The record of a run of the routed host after one more call. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {i : Whole.Ids4} {l es : List IpNativeRoutedEv} {h xs : List IpEv} {st' : IpEvolvedState}

/-- The events of one call beside the history it adds. -/
theorem kept_native_routed_append (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ es) st')
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀))) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) where
  allowed := let ⟨_, allowed, _⟩ := run.allowed; ⟨_, allowed⟩
  below := by rw [List.flatMap_append, tookBelow_append, List.nil_append, kept.below]; exact congrArg _ below
  above := by rw [List.flatMap_append, tookAbove_append, List.nil_append, kept.above]; exact congrArg _ above
  up := by rw [Rfc.madeUp, List.flatMap_append, ups_append]; exact List.rel_append kept.up up
  down := by rw [Rfc.madeDown, List.flatMap_append, downs_append]; exact List.rel_append kept.down down

/-- Events that nothing around IP sees leave the history. -/
theorem kept_native_routed_silent (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ es) st')
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (silent : ∀ e ∈ es, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧ ipNativeRoutedUp c₀ e = [] ∧
      ipNativeRoutedDown c₀ e = []) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h := by
  have none_ {β : Type} {read : IpNativeRoutedEv → List β} (nothing : ∀ e ∈ es, read e = []) : es.flatMap read = [] :=
    List.flatMap_eq_nil_iff.mpr nothing
  simpa using kept_native_routed_append (xs := []) run kept (none_ fun e inside => (silent e inside).1)
    (none_ fun e inside => (silent e inside).2.1) (by rw [none_ fun e inside => (silent e inside).2.2.1]; exact .nil)
    (by rw [none_ fun e inside => (silent e inside).2.2.2]; exact .nil)

end StackGlue.Poll
