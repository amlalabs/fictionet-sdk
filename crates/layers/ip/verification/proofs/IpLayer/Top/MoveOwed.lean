import IpLayer.Top.Admission.RecheckAll

/-! # Messages owed go another way, but for the rest of a datagram that has begun to leave

That stands in front of all others (`Whole.Rerouted`). -/

open FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerReroute

variable {move other : StackBoundary.Frame → StackBoundary.Frame} {owed : List StackBoundary.Frame}

/-- `move` for every frame owed but the rest of a datagram that has begun to leave. -/
def moveOwed (move : StackBoundary.Frame → StackBoundary.Frame) (owed : List StackBoundary.Frame) : List StackBoundary.Frame :=
  owed.takeWhile laterFragment ++ (owed.dropWhile laterFragment).map move

theorem moveOwed_eq_recheckAll :
    moveOwed move owed = IpLayerTop.recheckAll (fun begun f => some (if begun then f else move f)) owed := by
  simp [moveOwed, IpLayerTop.recheckAll, List.filterMap_eq_map']

theorem moveOwed_id : moveOwed id owed = owed := by simp [moveOwed]

theorem moveOwed_bytes (bytes : ∀ f, (move f).bytes = f.bytes) : (moveOwed move owed).map (·.bytes) = owed.map (·.bytes) := by
  rw [moveOwed, List.map_append, List.map_map, show StackBoundary.Frame.bytes ∘ move = (·.bytes) from funext bytes,
    ← List.map_append, List.takeWhile_append_dropWhile]

/-- One move after the other, when the first keeps the octets. -/
theorem moveOwed_then (bytes : ∀ f, (move f).bytes = f.bytes) : moveOwed other (moveOwed move owed) = moveOwed (other ∘ move)
    owed := by
  have same (f : StackBoundary.Frame) : laterFragment (move f) = laterFragment f := by unfold laterFragment frameKey; rw [bytes]
  have front : ∀ f ∈ owed.takeWhile laterFragment, laterFragment f = true := fun f there => List.all_eq_true.mp List.all_takeWhile _
      there
  have begun : (owed.dropWhile laterFragment).takeWhile laterFragment = [] := by
    cases is : owed.dropWhile laterFragment with
    | nil => rfl
    | cons f _ =>
      exact List.takeWhile_cons_of_neg (by simpa [is] using List.head_dropWhile_not (p := laterFragment) (l := owed) (by simp [is]))
  have rest : (owed.dropWhile laterFragment).dropWhile laterFragment = owed.dropWhile laterFragment := by
    simpa [begun] using List.takeWhile_append_dropWhile (p := laterFragment) (l := owed.dropWhile laterFragment)
  unfold moveOwed
  rw [List.takeWhile_append_of_pos front, List.dropWhile_append_of_pos front, List.takeWhile_map, List.dropWhile_map,
    show laterFragment ∘ move = laterFragment from funext same, rest, begun]
  simp

/-- What holds of each frame and of the one it becomes holds of all that is owed then. -/
theorem moveOwed_forall {P : StackBoundary.Frame → Prop} (stays : ∀ f ∈ owed, P f) (moves : ∀ f ∈ owed, P (move f)) :
    ∀ f ∈ moveOwed move owed, P f :=
  List.forall_mem_append.mpr ⟨fun f there => stays f ((List.takeWhile_sublist _).subset there),
    List.forall_mem_map.mpr fun f there => moves f ((List.dropWhile_sublist _).subset there)⟩

end IpLayerReroute
