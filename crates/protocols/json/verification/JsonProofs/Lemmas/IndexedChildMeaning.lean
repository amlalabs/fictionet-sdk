module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.ChildLists
public import JsonProofs.Lemmas.Meaning
import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The source and indexed values agree recursively, with exact equality
when the parser requires the canonical spelling. -/
structure ValueAgreement (mode : Spelling) (wire indexed : Value) : Prop where
  equivalent : Equivalent wire indexed
  canonical : mode = .Canonical → wire = indexed

theorem ScalarMeaning.transport {input : Slice U8} {before next : Node}
    (meaning : ScalarMeaning input before value) (same : SameOpening before next) :
    ScalarMeaning input next value := by
  have ⟨noObject, noArray⟩ := meaning.noncontainer
  have ending := same.ending noObject noArray
  cases meaning with
  | null kind => exact .null (same.kind.trans kind)
  | false kind => exact .false (same.kind.trans kind)
  | true kind => exact .true (same.kind.trans kind)
  | number kind read =>
    exact .number (same.kind.trans kind) (by rw [same.start, ending]; exact read)
  | string kind advance read =>
    exact .string (same.kind.trans kind) (by rw [same.start]; exact advance) read

theorem ScalarMeaning.agreement {input : Slice U8} {node : Node}
    (meaning : ScalarMeaning input node value) (mode : Spelling) : ValueAgreement mode value value := by
  refine ⟨?_, fun _ => rfl⟩
  cases meaning with
  | null => exact .null
  | false | true => exact .boolean
  | number => exact .number
  | string => exact .string

abbrev NamedValue := List Char × Value

def containerValue (kind : ContainerKind) (values : List NamedValue) : Value :=
  match kind with
  | .array => .array (values.map Prod.snd)
  | .object => .object values

def ChildAgreement {capacity : Usize} (input : Slice U8) (final : parse.Index capacity)
    (mode : Spelling) (slot : ChildEntry) (wire : NamedValue) : Prop :=
  slot.2 = wire.1 ∧ ∃ value, IndexedValue input final slot.1 value ∧ ValueAgreement mode wire.2 value

private structure OrderedChildMeanings {capacity : Usize} (input : Slice U8)
    (final : parse.Index capacity) (mode : Spelling) (children : List ChildEntry)
    (wire : List NamedValue) where
  indexed : List NamedValue
  names : indexed.map Prod.fst = children.map Prod.snd
  decoded : List.Forall₂ (IndexedValue input final) (children.map Prod.fst) (indexed.map Prod.snd)
  equivalent : EquivalentMembers wire indexed
  canonical : mode = .Canonical → wire = indexed

private theorem ordered_child_meanings {capacity : Usize} {input : Slice U8} {final : parse.Index capacity}
    {mode : Spelling} {children : List ChildEntry} {wire : List NamedValue}
    (matched : List.Forall₂ (ChildAgreement input final mode) children wire) :
    Nonempty (OrderedChildMeanings input final mode children wire) := by
  induction matched with
  | nil =>
    exact ⟨{ indexed := [], names := rfl, decoded := .nil, equivalent := .nil, canonical := fun _ => rfl }⟩
  | @cons child wire children rest first _ ih =>
    obtain ⟨label, value, indexed, agreement⟩ := first
    obtain ⟨later⟩ := ih
    exact ⟨{
      indexed := (wire.1, value) :: later.indexed
      names := by simp [label, later.names]
      decoded := .cons indexed later.decoded
      equivalent := by
        cases wire
        exact .cons agreement.equivalent later.equivalent
      canonical := fun modeIsCanonical => by
        obtain ⟨_, wireValue⟩ := wire
        have sameValue : wireValue = value := agreement.canonical modeIsCanonical
        exact congrArg₂ List.cons (congrArg (Prod.mk _) sameValue) (later.canonical modeIsCanonical)
    }⟩

private theorem member_values_equivalent {wire indexed : List NamedValue}
    (agreement : EquivalentMembers wire indexed) :
    EquivalentItems (wire.map Prod.snd) (indexed.map Prod.snd) := by
  induction wire generalizing indexed with
  | nil => cases agreement; exact .nil
  | cons entry rest ih =>
    obtain ⟨_, _⟩ := entry
    cases agreement with
    | cons same tail => exact .cons same (ih tail)

/-- Make a complete indexed container from its wire-ordered children. Any
permutation performed by the decoder is confined to object entries. -/
theorem ChildList.agrees {capacity : Usize} {input : Slice U8} {final : parse.Index capacity}
    {mode : Spelling} {owner : Usize} {kind : ContainerKind} {slots stored : List ChildEntry}
    {wire : List NamedValue}
    (children : ChildList input final owner kind stored) (order : ChildOrder mode kind slots stored)
    (matched : List.Forall₂ (ChildAgreement input final mode) slots wire) :
    ∃ indexed, IndexedValue input final owner indexed ∧ ValueAgreement mode (containerValue kind wire) indexed := by
  cases children with
  | @array row children read kind chain owned =>
    have exactOrder := order.exactOrder (.inr rfl)
    subst slots
    obtain ⟨om⟩ := ordered_child_meanings matched
    have decoded := om.decoded
    have sameSlots : (children.map (fun slot => (slot, ([] : List Char)))).map Prod.fst = children := by
      rw [List.map_map]
      change children.map id = children
      simp
    rw [sameSlots] at decoded
    have indexed := IndexedValue.array read kind chain owned decoded
    exact ⟨_, indexed, ⟨.array (member_values_equivalent om.equivalent),
      fun mode => congrArg (containerValue .array) (om.canonical mode)⟩⟩
  | object read kind chain owned =>
    cases mode with
    | Canonical =>
      have exactOrder := order.exactOrder (.inl rfl)
      subst slots
      obtain ⟨om⟩ := ordered_child_meanings matched
      exact ⟨_, .object read kind chain owned om.names om.decoded,
        ⟨.object (List.Perm.refl _) om.equivalent, fun _ => congrArg ValueOf.object (om.canonical rfl)⟩⟩
    | Alternate =>
      obtain ⟨ordered, related, permuted⟩ := List.perm_comp_forall₂ order.perm.symm matched
      obtain ⟨om⟩ := ordered_child_meanings related
      exact ⟨_, .object read kind chain owned om.names om.decoded,
        ⟨.object permuted.symm om.equivalent, fun impossible => by cases impossible⟩⟩

end JsonProtoSpec.Runtime
