module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProtoSpec.Rfc
public import JsonProofs.Lemmas.InterfaceLexical

public section

namespace JsonProtoSpec

structure Limits where
  inputBytesMax : Nat
  depthMax : Nat
  objectMembersMax : Nat
  stringBytesMax : Nat
  valueNodesMax : Nat

def NameBefore (left right : List Char) : Prop :=
  List.Lex (fun a b : Char => a.toNat < b.toNat) left right

theorem ordered_names_distinct {names : List (List Char)} (ordered : names.Pairwise NameBefore) : names.Nodup := by
  apply ordered.imp
  intro left right before same
  subst right
  exact List.lex_irrefl (r := fun (a b : Char) => a.toNat < b.toNat)
    (fun c => Nat.lt_irrefl c.toNat) left before

theorem ordered_names_unique {left right : List (List Char)}
    (leftOrdered : left.Pairwise NameBefore) (rightOrdered : right.Pairwise NameBefore)
    (sameNames : left.Perm right) : left = right :=
  sameNames.eq_of_pairwise (le := NameBefore)
    (fun _ _ _ _ forward reverse =>
      (List.lex_asymm (r := fun (a b : Char) => a.toNat < b.toNat)
        (fun h opposite => Nat.lt_asymm h opposite) forward reverse).elim)
    leftOrdered rightOrdered

/-- With a strictly ordered prefix, comparing the last existing name suffices
to preserve the whole object's order when appending another name. -/
theorem append_ordered_name (ordered : (earlierNames ++ [last]).Pairwise NameBefore)
    (nextName : NameBefore last name) : (earlierNames ++ [last, name]).Pairwise NameBefore := by
  obtain ⟨prefixOrdered, _, precedesLast⟩ := List.pairwise_append.mp ordered
  apply List.pairwise_append.mpr
  refine ⟨prefixOrdered, by simpa using nextName, ?_⟩
  intro earlier inPrefix later inTail
  have toLast := precedesLast earlier inPrefix last (by simp)
  simp at inTail
  rcases inTail with rfl | rfl
  · exact toLast
  · exact List.lex_trans Nat.lt_trans toLast nextName

def stringBytes (value : List Char) : Nat :=
  (String.ofList value).utf8ByteSize

abbrev interoperableScalar := Rfc.InteroperableScalar

def FitsString (limits : Limits) (value : List Char) : Prop :=
  stringBytes value ≤ limits.stringBytesMax ∧ ∀ scalar ∈ value, interoperableScalar scalar

mutual

/-- The indices are the number of containing arrays and objects, the value,
and the number of value nodes it uses. Names are charged decoded bytes. -/
inductive Fits (limits : Limits) (canonical : Bool) : Nat → Value → Nat → Prop where
  | null : Fits limits canonical depth .null 1
  | boolean : Fits limits canonical depth (.boolean b) 1
  | number : Fits limits canonical depth (.number n) 1
  | string : FitsString limits s → Fits limits canonical depth (.string s) 1
  | array : depth < limits.depthMax → FitsItems limits canonical (depth + 1) items count →
      Fits limits canonical depth (.array items) (count + 1)
  | object : depth < limits.depthMax → members.length ≤ limits.objectMembersMax →
      (members.map Prod.fst).Nodup →
      (canonical = true → (members.map Prod.fst).Pairwise NameBefore) →
      FitsMembers limits canonical (depth + 1) members count →
      Fits limits canonical depth (.object members) (count + 1)

inductive FitsItems (limits : Limits) (canonical : Bool) :
    Nat → List Value → Nat → Prop where
  | nil : FitsItems limits canonical depth [] 0
  | cons : Fits limits canonical depth value count →
      FitsItems limits canonical depth items rest →
      FitsItems limits canonical depth (value :: items) (count + rest)

inductive FitsMembers (limits : Limits) (canonical : Bool) :
    Nat → List (List Char × Value) → Nat → Prop where
  | nil : FitsMembers limits canonical depth [] 0
  | cons : FitsString limits name → Fits limits canonical depth value count →
      FitsMembers limits canonical depth members rest →
      FitsMembers limits canonical depth ((name, value) :: members) (count + rest)

end

def Within (limits : Limits) (canonical : Bool) (value : Value) : Prop :=
  ∃ count, count ≤ limits.valueNodesMax ∧ Fits limits canonical 0 value count

theorem fits_positive_count (fits : Fits limits canonical depth value count) : 0 < count := by
  cases fits <;> omega

/-- Every direct array element occupies at least one of the value nodes. -/
theorem array_items_le_nodes (fits : FitsItems limits canonical depth items count) :
    items.length ≤ count := by
  induction items generalizing count with
  | nil => simp
  | cons _ _ ih =>
    cases fits with
    | cons child tail =>
      have positive := fits_positive_count child
      have remaining := ih tail
      simp only [List.length_cons]
      omega

/-- Every object entry occupies at least one value node, and its name is
stored with that node. -/
theorem object_members_le_nodes (fits : FitsMembers limits canonical depth members count) :
    members.length ≤ count := by
  induction members generalizing count with
  | nil => simp
  | cons member _ ih =>
    obtain ⟨_, _⟩ := member
    cases fits with
    | cons _ child tail =>
      have positive := fits_positive_count child
      have remaining := ih tail
      simp only [List.length_cons]
      omega

theorem within_array_bound (within : Within limits canonical (.array items)) :
    items.length < limits.valueNodesMax := by
  obtain ⟨count, bound, fits⟩ := within
  cases fits with
  | array _ fits =>
    have children := array_items_le_nodes fits
    omega

theorem within_object_bounds (within : Within limits canonical (.object members)) :
    members.length ≤ limits.objectMembersMax ∧ members.length < limits.valueNodesMax := by
  obtain ⟨count, bound, fits⟩ := within
  cases fits with
  | object _ localBound _ _ fits =>
    have children := object_members_le_nodes fits
    exact ⟨localBound, by omega⟩

structure DecodedWire (canonical : Bool) (wire : ByteArray) (text : String)
    (tokens : List Token) (value : Value) : Prop where
  utf8 : String.fromUTF8? wire = some text
  lexed : (if canonical then canonicalTokens else generalTokens) text.toList = some tokens
  document : Document tokens value

structure Accepts (limits : Limits) (canonical : Bool) (wire : ByteArray) (value : Value) : Prop where
  size_le : wire.size ≤ limits.inputBytesMax
  decoded : ∃ text tokens, DecodedWire canonical wire text tokens value
  within : Within limits canonical value

abbrev General (limits : Limits) := Accepts limits false

abbrev Canonical (limits : Limits) := Accepts limits true

/-- An accepted byte sequence has one source-order value. In particular,
the structural grammar determines the value and the dispatch boundary together. -/
theorem accepts_unique (left : Accepts limits canonical wire value)
    (right : Accepts limits canonical wire other) : value = other := by
  obtain ⟨text, tokens, hLeft⟩ := left.decoded
  obtain ⟨text', tokens', hRight⟩ := right.decoded
  have sameText : text = text' := Option.some.inj (hLeft.utf8.symm.trans hRight.utf8)
  subst text'
  have sameTokens : tokens = tokens' := Option.some.inj (hLeft.lexed.symm.trans hRight.lexed)
  subst tokens'
  exact document_unique hLeft.document hRight.document

/-- An accepted canonical byte sequence has one semantic value. -/
theorem canonical_unique (left : Canonical limits wire value)
    (right : Canonical limits wire other) : value = other :=
  accepts_unique left right

theorem canonical_object_names_distinct
    (accepted : Canonical limits wire (.object members)) : (members.map Prod.fst).Nodup := by
  obtain ⟨_, _, fits⟩ := accepted.within
  cases fits with
  | object _ _ distinct _ _ => exact distinct

theorem canonical_object_names_ordered
    (accepted : Canonical limits wire (.object members)) :
    (members.map Prod.fst).Pairwise NameBefore := by
  obtain ⟨_, _, fits⟩ := accepted.within
  cases fits with
  | object _ _ _ ordered _ => exact ordered rfl

end JsonProtoSpec
