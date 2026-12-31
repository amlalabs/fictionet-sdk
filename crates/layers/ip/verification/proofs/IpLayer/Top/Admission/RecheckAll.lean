import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.PlacesTaken

/-! # The owed messages after a check of each (`recheckAll`) -/

open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {check other : Bool → StackBoundary.Frame → Option StackBoundary.Frame} {owed : List StackBoundary.Frame}

/-- A frame that is left is what the check made of one that was owed, a later fragment when its datagram had begun to leave. -/
theorem recheckAll_mem {f' : StackBoundary.Frame} (left : f' ∈ recheckAll check owed) :
    ∃ begun, ∃ f ∈ owed, (begun = true → laterFragment f = true) ∧ check begun f = some f' := by
  rcases List.mem_append.mp left with front | back
  · obtain ⟨f, there, made⟩ := List.mem_filterMap.mp front
    exact ⟨true, f, (List.takeWhile_sublist _).subset there, fun _ => List.all_eq_true.mp List.all_takeWhile _ there, made⟩
  · obtain ⟨f, there, made⟩ := List.mem_filterMap.mp back
    exact ⟨false, f, (List.dropWhile_sublist _).subset there, nofun, made⟩

/-- A check that keeps the octets of each frame it leaves only takes frames away. -/
theorem recheckAll_bytes (same : ∀ begun f f', check begun f = some f' → f'.bytes = f.bytes) :
    ((recheckAll check owed).map (·.bytes)).Sublist (owed.map (·.bytes)) := by
  have both := (IpLayerQueue.bytes_checked (same true) (owed.takeWhile laterFragment)).append
    (IpLayerQueue.bytes_checked (same false) (owed.dropWhile laterFragment))
  rwa [← List.map_append, ← List.map_append, List.takeWhile_append_dropWhile] at both

/-- Behind the later fragments at the front stands nothing but what was put behind them. -/
theorem behind_front {rest others : List StackBoundary.Frame} (front : ∀ f ∈ rest, laterFragment f = true) :
    (rest ++ others).dropWhile laterFragment ⊆ others := by
  rw [List.dropWhile_append_of_pos front]
  exact (List.dropWhile_sublist _).subset

/-- A frame left behind the rest of a begun datagram is what the check made of one that stood there. -/
theorem recheckAll_behind {f' : StackBoundary.Frame}
    (same : ∀ f f', check true f = some f' → laterFragment f' = laterFragment f)
    (left : f' ∈ (recheckAll check owed).dropWhile laterFragment) :
    ∃ f ∈ owed.dropWhile laterFragment, check false f = some f' := by
  refine List.mem_filterMap.mp (behind_front (fun g front => ?_) left)
  obtain ⟨f, there, made⟩ := List.mem_filterMap.mp front
  exact (same f g made).trans (List.all_eq_true.mp List.all_takeWhile _ there)

/-- Checks that agree on the frames owed leave the same. -/
theorem recheckAll_congr (same : ∀ begun, ∀ f ∈ owed, check begun f = other begun f) : recheckAll check owed = recheckAll other
    owed :=
  congrArg₂ (· ++ ·) (List.filterMap_congr fun f there => same true f ((List.takeWhile_sublist _).subset there))
    (List.filterMap_congr fun f there => same false f ((List.dropWhile_sublist _).subset there))

/-- A check that keeps each frame leaves what was owed. -/
theorem recheckAll_same (begun : ∀ f ∈ owed, check true f = some f) (others : ∀ f ∈ owed.dropWhile laterFragment, check false f =
    some f) :
    recheckAll check owed = owed := by
  unfold recheckAll
  rw [List.filterMap_congr fun f there => begun f ((List.takeWhile_sublist _).subset there), List.filterMap_congr others,
    List.filterMap_some, List.filterMap_some, List.takeWhile_append_dropWhile]

/-- Two checks one after the other leave what they leave together, when the first keeps each frame a later fragment or none, and no
later fragment comes to the front of what it leaves behind the rest of a begun datagram. -/
theorem recheckAll_then (same : ∀ begun, ∀ f ∈ owed, ∀ f', check begun f = some f' → laterFragment f' = laterFragment f)
    (starts : ((owed.dropWhile laterFragment).filterMap (check false)).takeWhile laterFragment = []) :
    recheckAll other (recheckAll check owed) = recheckAll (fun begun f => (check begun f).bind (other begun)) owed := by
  have front : ∀ f ∈ (owed.takeWhile laterFragment).filterMap (check true), laterFragment f = true := fun f' left => by
    obtain ⟨f, there, made⟩ := List.mem_filterMap.mp left
    exact (same true f ((List.takeWhile_sublist _).subset there) f' made).trans (List.all_eq_true.mp List.all_takeWhile _ there)
  have back := starts ▸ List.takeWhile_append_dropWhile (p := laterFragment) (l := (owed.dropWhile laterFragment).filterMap
      (check false))
  unfold recheckAll
  rw [List.takeWhile_append_of_pos front, List.dropWhile_append_of_pos front, starts, List.append_nil,
    show List.dropWhile laterFragment _ = _ from back, List.filterMap_filterMap, List.filterMap_filterMap]

end IpLayerTop
