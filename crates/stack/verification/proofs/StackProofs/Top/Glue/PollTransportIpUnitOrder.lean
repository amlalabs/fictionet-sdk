import LayerJoin.Pair.Merge
import StackProofs.Lemmas.FilterMapRank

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

/-- Locate the exact unit of a full crossing at its rank among written
units. The rank counts preceding units and does not compare their bytes. -/
theorem writtenUnitsDown.at_crossing_index {Bl Ab Rq Ur Rd Rf Q A N : Type}
    {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {index : Nat} {request : Rd} {bytes : List U8}
    (found : events[index]? = some (.down (.unit request bytes))) :
    (writtenUnitsDown events)[(writtenUnitsDown (events.take index)).length]? =
      some (request, bytes) := by
  unfold writtenUnitsDown downs
  simp only [List.filterMap_filterMap]
  exact List.filterMap_at_rank found rfl

theorem writtenUnitsDown_append {Bl Ab Rq Ur Rd Rf Q A N : Type}
    (xs ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    writtenUnitsDown (xs ++ ys) = writtenUnitsDown xs ++ writtenUnitsDown ys := by
  simp only [writtenUnitsDown, downs_append, List.filterMap_append]

variable {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type}
variable {n₁ n₂ : U8} {num : layer.Routed Bl}
variable {first : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)}
variable {second : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
variable {paired : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂)
  (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}

/-- What a test picks out of the items that a pair handed down interleaves what it picks out of its layers' items, where it
picks none of the pair's own refusals. -/
theorem Merge.downs_interleave {α : Type} (merge : Merge num n₁ n₂ paired first second)
    {pick : Item Rd Rf → Option α} {pickPair : Item Rd (layer.PairRefusal Bl Rf) → Option α}
    (same : ∀ item, pickPair (item.lift .Refused) = pick item) (neither : ∀ b, pickPair (.refusal (.Neither b)) = none) :
    Interleave ((downs paired).filterMap pickPair) ((downs first).filterMap pick) ((downs second).filterMap pick) := by
  have lifted {Ab Ab' Rq Rq' Ur Ur' Q Q' A A' : Type} (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (fq : Q → Q')
      (fx : A → A') (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
      (downs (events.map (Ev.lift fa fr fu (.Refused (B := Bl)) fq fx))).filterMap pickPair =
        (downs events).filterMap pick := by
    simp only [downs, List.filterMap_filterMap, List.filterMap_map]
    refine List.filterMap_congr fun event _ => ?_
    cases event <;> first | exact same _ | rfl
  induction merge with
  | nil => exact .nil
  | first events _ _ _ ih =>
    simpa only [downs_append, List.filterMap_append, lifted, List.append_nil] using
      ih.append (Interleave.all_left ((downs events).filterMap pick))
  | second events _ _ _ ih =>
    simpa only [downs_append, List.filterMap_append, lifted, List.append_nil] using
      ih.append (Interleave.all_right ((downs events).filterMap pick))
  | neither b _ _ _ _ _ ih => simpa [downs, List.filterMap_cons, Ev.asDown, neither b] using ih
  | failed _ _ ih => simpa [downs, List.filterMap_cons, Ev.asDown] using ih

/-- The actual pair merge interleaves its branches' units, including their
requests and their octets, without reordering the units of either branch. -/
theorem Merge.written_units_interleave (merge : Merge num n₁ n₂ paired first second) :
    Interleave (writtenUnitsDown paired) (writtenUnitsDown first) (writtenUnitsDown second) :=
  merge.downs_interleave (fun item => by cases item <;> rfl) fun _ => rfl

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

#print axioms Merge.written_units_interleave
#print axioms LinkedRecords.written_units
#print axioms LinkedRecords.written_transport_units
#print axioms writtenUnitsDown.at_crossing_index

end Machines.Calls
