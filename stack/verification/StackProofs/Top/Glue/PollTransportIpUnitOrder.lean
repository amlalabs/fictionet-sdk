import LayerJoin.Pair.Merge

/-! Written transport units at their joined IP crossing, in order. -/

open Aeneas Aeneas.Std fictionet_core

set_option autoImplicit false

namespace Machines.Calls

/-- Requests with their actual octets, as handed down by a layer. -/
def writtenUnitsDown {Bl Ab Rq Ur Rd Rf Q A N : Type}
    (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Rd × List U8) :=
  (downs events).filterMap fun
    | .unit request bytes => some (request, bytes)
    | _ => none

/-- Requests with their actual octets, as taken from a layer above. -/
def writtenUnitsAbove {Bl Ab Rq Ur Rd Rf Q A N : Type}
    (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Rq × List U8) :=
  (aboves events).filterMap fun
    | .unit request bytes => some (request, bytes)
    | _ => none

private theorem filtered_item_at_its_rank {A B : Type} (f : A → Option B)
    {events : List A} {index : Nat} {event : A} {item : B}
    (found : events[index]? = some event) (mapped : f event = some item) :
    (events.filterMap f)[((events.take index).filterMap f).length]? = some item := by
  induction events generalizing index with
  | nil => simp at found
  | cons head rest ih =>
    cases index with
    | zero =>
      cases Option.some.inj found
      simp [mapped]
    | succ index =>
      have read := ih (index := index) found
      simp only [List.take_succ_cons, List.filterMap_cons]
      cases f head <;> simp [read]

/-- Locate the exact unit of a full crossing at its rank among written
units. The rank counts preceding units and does not compare their bytes. -/
theorem writtenUnitsDown.at_crossing_index {Bl Ab Rq Ur Rd Rf Q A N : Type}
    {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {index : Nat} {request : Rd} {bytes : List U8}
    (found : events[index]? = some (.down (.unit request bytes))) :
    (writtenUnitsDown events)[(writtenUnitsDown (events.take index)).length]? =
      some (request, bytes) := by
  unfold writtenUnitsDown downs
  simp only [List.filterMap_filterMap]
  exact filtered_item_at_its_rank _ found rfl

private theorem writtenUnitsDown_append {Bl Ab Rq Ur Rd Rf Q A N : Type}
    (xs ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    writtenUnitsDown (xs ++ ys) = writtenUnitsDown xs ++ writtenUnitsDown ys := by
  simp only [writtenUnitsDown, downs_append, List.filterMap_append]

private theorem writtenUnitsDown_failed {Bl Ab Rq Ur Rd Rf Q A N : Type} (token : Nat) :
    writtenUnitsDown ([.failed token] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl

private theorem writtenUnitsDown_lift {Bl Ab Ab' Rq Rq' Ur Ur' Rd Rf Rf' Q Q' A A' N : Type}
    (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q')
    (fx : A → A') (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    writtenUnitsDown (events.map (Ev.lift fa fr fu ff fq fx)) = writtenUnitsDown events := by
  unfold writtenUnitsDown downs
  simp only [List.filterMap_filterMap, List.filterMap_map]
  apply List.filterMap_congr
  intro event _
  cases event with
  | down item => cases item <;> rfl
  | _ => rfl

variable {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type}
variable {n₁ n₂ : U8} {num : layer.Routed Bl}
variable {first : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)}
variable {second : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
variable {paired : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂)
  (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}

/-- The actual pair merge interleaves its branches' units, including their
requests and their octets, without reordering the units of either branch. -/
theorem Merge.written_units_interleave (merge : Merge num n₁ n₂ paired first second) :
    Interleave (writtenUnitsDown paired) (writtenUnitsDown first) (writtenUnitsDown second) := by
  induction merge with
  | nil => exact .nil
  | first events _ _ _ ih =>
    simpa only [writtenUnitsDown_append, writtenUnitsDown_lift, List.append_nil] using
      ih.append (Interleave.all_left (writtenUnitsDown events))
  | second events _ _ _ ih =>
    simpa only [writtenUnitsDown_append, writtenUnitsDown_lift, List.append_nil] using
      ih.append (Interleave.all_right (writtenUnitsDown events))
  | neither _ _ _ _ _ _ ih =>
    rwa [writtenUnitsDown_append, show writtenUnitsDown [_, _] = [] from rfl, List.append_nil]
  | failed _ _ ih =>
    simpa only [writtenUnitsDown_append, writtenUnitsDown_failed, List.append_nil] using ih

/-- A joined crossing carries the sequence of written units all the way
from the upper history to the lower history. -/
theorem LinkedRecords.written_units {Bl₀ Ab' Rq₀ Ur₀ Rd₀ Rf₀ Q₀ A₀ Rq' Ur' Q' A' : Type}
    {lower : List (Ev Bl₀ Bl Rq₀ Ur₀ Rd₀ Rf₀ Q₀ A₀ N)}
    {upper : List (Ev Bl Ab' Rq' Ur' Rq₀ Ur₀ Q' A' N)}
    (linked : LinkedRecords lower upper) :
    writtenUnitsAbove lower = writtenUnitsDown upper := by
  unfold writtenUnitsAbove writtenUnitsDown
  rw [linked.down, List.filterMap_map]
  apply List.filterMap_congr
  intro item _
  cases item <;> rfl

/-- For IP beneath a transport pair, its units from above are exactly the
interleaved TCP and UDP units of this same joined run. -/
theorem LinkedRecords.written_transport_units {Bl₀ Rd₀ Rf₀ Q₀ A₀ : Type}
    {ip : List (Ev Bl₀ Bl Rd (layer.PairRefusal Bl Rf) Rd₀ Rf₀ Q₀ A₀ N)}
    (linked : LinkedRecords ip paired) (merge : Merge num n₁ n₂ paired first second) :
    Interleave (writtenUnitsAbove ip) (writtenUnitsDown first) (writtenUnitsDown second) := by
  rw [linked.written_units]
  exact merge.written_units_interleave

/-- The second branch's successive positions in the merged unit list.
The indices follow the interleave's branches, even for equal units. -/
theorem Interleave.second_positions {α : Type} {merged first second : List α}
    (run : Interleave merged first second) :
    ∃ index : Nat → Nat, StrictMono index ∧
      ∀ k, k < second.length → merged[index k]? = second[k]? := by
  induction run with
  | nil =>
    exact ⟨id, fun _ _ h => h, fun k h => (Nat.not_lt_zero k h).elim⟩
  | left _ _ ih =>
    obtain ⟨index, ordered, read⟩ := ih
    refine ⟨fun k => index k + 1, fun _ _ lt => Nat.succ_lt_succ (ordered lt), ?_⟩
    intro k inside
    exact read k inside
  | right _ _ ih =>
    obtain ⟨index, ordered, read⟩ := ih
    let shifted : Nat → Nat
      | 0 => 0
      | k + 1 => index k + 1
    refine ⟨shifted, ?_, ?_⟩
    · intro i j lt
      cases i with
      | zero =>
        cases j with
        | zero => exact (Nat.lt_irrefl 0 lt).elim
        | succ j => exact Nat.zero_lt_succ (index j)
      | succ i =>
        cases j with
        | zero => exact (Nat.not_lt_zero _ lt).elim
        | succ j => exact Nat.succ_lt_succ (ordered (Nat.lt_of_succ_lt_succ lt))
    · intro k inside
      cases k with
      | zero => rfl
      | succ k => exact read k (Nat.lt_of_succ_lt_succ inside)

#print axioms Merge.written_units_interleave
#print axioms LinkedRecords.written_units
#print axioms LinkedRecords.written_transport_units
#print axioms Interleave.second_positions
#print axioms writtenUnitsDown.at_crossing_index

end Machines.Calls
