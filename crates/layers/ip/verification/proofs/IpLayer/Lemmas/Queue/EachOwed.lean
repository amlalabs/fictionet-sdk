import IpLayer.Top.Form.AdmissionView

/-! # A check of the frames owed, the rest of a begun datagram first (`Whole.EachOwed`) -/

open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {check : Bool → List StackBoundary.Frame → List StackBoundary.Frame → Prop} {owed owed' : List StackBoundary.Frame}

/-- What each part of the check says of what it leaves, the whole check says, when it holds of lists put together. -/
theorem eachOwed_elim {R : List StackBoundary.Frame → List StackBoundary.Frame → Prop} (kept : EachOwed check owed owed')
    (join : ∀ {a a' b b'}, R a a' → R b b' → R (a ++ b) (a' ++ b')) (one : ∀ {begun o o'}, o ⊆ owed → check begun o o' → R o o') :
    R owed owed' := by
  obtain ⟨-, rest, others, front, back, rfl⟩ := kept
  simpa only [List.takeWhile_append_dropWhile] using
    join (one (List.takeWhile_sublist _).subset front) (one (List.dropWhile_sublist _).subset back)

/-- What the check keeps of each frame, it keeps of all that are owed. -/
theorem eachOwed_all {P : StackBoundary.Frame → Prop} (kept : EachOwed check owed owed')
    (one : ∀ {begun o o'}, check begun o o' → (∀ f ∈ o, P f) → ∀ f ∈ o', P f) (all : ∀ f ∈ owed, P f) : ∀ f ∈ owed', P f :=
  eachOwed_elim (R := fun o o' => (∀ f ∈ o, P f) → ∀ f ∈ o', P f) kept
    (fun front back all =>
      have ⟨first, last⟩ := List.forall_mem_append.mp all
      List.forall_mem_append.mpr ⟨front first, back last⟩) (fun _ => one) all

/-- What each frame has to itself, and each one behind the rest of a begun datagram to the one in its place, all have. -/
theorem moved_all {R : StackBoundary.Frame → StackBoundary.Frame → Prop}
    (moved : ∃ others, owed' = owed.takeWhile laterFragment ++ others ∧ List.Forall₂ R (owed.dropWhile laterFragment) others)
    (itself : ∀ f, R f f) : List.Forall₂ R owed owed' := by
  obtain ⟨_, rfl, each⟩ := moved
  simpa only [List.takeWhile_append_dropWhile] using
    List.rel_append (a := owed.takeWhile laterFragment) (List.forall₂_same.mpr fun f _ => itself f) each

/-- A check of each frame is a check of all that is owed. -/
theorem recheckAll_each {pick : Bool → StackBoundary.Frame → Option StackBoundary.Frame} (way : SameWay owed)
    (one : ∀ begun, ∀ o ⊆ owed, check begun o (o.filterMap (pick begun))) : EachOwed check owed (recheckAll pick owed) :=
  ⟨way, _, _, one true _ (List.takeWhile_sublist _).subset, one false _ (List.dropWhile_sublist _).subset, rfl⟩

end IpLayerTop
