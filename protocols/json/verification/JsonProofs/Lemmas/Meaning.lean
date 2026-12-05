module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.Interface

public section

namespace JsonProtoSpec

mutual

/-- Object order has no semantic effect. Array positions and Unicode scalar
sequences are preserved, and decimals compare after exact normalization. -/
inductive Equivalent : Value → Value → Prop where
  | null : Equivalent .null .null
  | boolean : Equivalent (.boolean b) (.boolean b)
  | number : Equivalent (.number n) (.number n)
  | string : Equivalent (.string s) (.string s)
  | array : EquivalentItems left right → Equivalent (.array left) (.array right)
  | object : List.Perm left sorted → EquivalentMembers sorted right →
      Equivalent (.object left) (.object right)

inductive EquivalentItems : List Value → List Value → Prop where
  | nil : EquivalentItems [] []
  | cons : Equivalent a b → EquivalentItems rest others →
      EquivalentItems (a :: rest) (b :: others)

inductive EquivalentMembers : List (List Char × Value) → List (List Char × Value) → Prop where
  | nil : EquivalentMembers [] []
  | cons : Equivalent a b → EquivalentMembers rest others →
      EquivalentMembers ((name, a) :: rest) ((name, b) :: others)

end

theorem equivalent_ordered_arrays
    (equivalent : Equivalent (.array left) (.array right)) : EquivalentItems left right := by
  cases equivalent with
  | array items => exact items

private theorem matching_members_names
    (matching : EquivalentMembers left right) : left.map Prod.fst = right.map Prod.fst := by
  induction left generalizing right with
  | nil =>
    cases matching
    rfl
  | cons pair _ ih =>
    obtain ⟨_, _⟩ := pair
    cases matching with
    | cons _ matching =>
      simp only [List.map_cons]
      rw [ih matching]

theorem equivalent_object_names
    (equivalent : Equivalent (.object left) (.object right)) :
    (left.map Prod.fst).Perm (right.map Prod.fst) := by
  cases equivalent with
  | object permutation matching =>
    rw [← matching_members_names matching]
    exact permutation.map Prod.fst

theorem equivalent_canonical_object_order
    (left : Canonical limits wire (.object leftMembers))
    (right : Canonical limits otherWire (.object rightMembers))
    (equivalent : Equivalent (.object leftMembers) (.object rightMembers)) :
    leftMembers.map Prod.fst = rightMembers.map Prod.fst :=
  ordered_names_unique (canonical_object_names_ordered left)
    (canonical_object_names_ordered right) (equivalent_object_names equivalent)

/-- Successful canonical encoding preserves the meaning of the source and
produces a document accepted under the same limits. -/
def Canonicalizes (limits : Limits) (source encoded : ByteArray) : Prop :=
  ∃ before after, General limits source before ∧ Canonical limits encoded after ∧
    Equivalent before after

end JsonProtoSpec
