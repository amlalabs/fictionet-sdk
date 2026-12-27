module

public import JsonProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.ParserGrammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

abbrev ChildEntry := Usize × List Char

/-- The list order is wire order for arrays and decoded-name order for
objects. Array entries carry an empty label. -/
inductive ChildList {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (owner : Usize) : ContainerKind → List ChildEntry → Prop where
  | array (read : readNode index owner = ok row) (kind : row.kind = .Array)
      (chain : SiblingChain index row.first children) (owned : ∀ slot ∈ children, OwnedChild index owner slot) :
      ChildList input index owner .array (children.map fun slot => (slot, []))
  | object (read : readNode index owner = ok row) (kind : row.kind = .Object)
      (chain : MemberChain input index row.first children)
      (owned : ∀ entry ∈ children, OwnedChild index owner entry.1) :
      ChildList input index owner .object children

theorem ChildList.unique {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {kind : ContainerKind} {left right : List ChildEntry}
    (first : ChildList input index owner kind left) (second : ChildList input index owner kind right) :
    left = right := by
  cases first with
  | array found _ chain _ =>
    cases second with
    | array read _ other _ =>
      have same := ok_injective (found.symm.trans read)
      cases same
      rw [chain.unique other]
  | object found _ chain _ =>
    cases second with
    | object read _ other _ =>
      have same := ok_injective (found.symm.trans read)
      cases same
      exact chain.unique other

theorem ChildList.empty_at_opening {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {row : Node} {kind : ContainerKind} (read : readNode index owner = ok row)
    (container : row.kind = kind.parserKind) (empty : row.first = NO_NODE) :
    ChildList input index owner kind [] := by
  cases kind
  · exact .array (children := []) read container (empty ▸ .empty) (by simp)
  · exact .object read container (empty ▸ .empty) (by simp)

theorem ChildList.transport {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {owner edited : Usize} {kind : ContainerKind} {children : List ChildEntry}
    (list : ChildList input index owner kind children) (occupied : owner.val < index.len.val)
    (frame : MemberFrame index next edited) (outside : owner ≠ edited) :
    ChildList input next owner kind children := by
  cases list with
  | array read kind chain owned =>
    obtain ⟨fr⟩ := frame.read owner _ occupied read
    have metadata := fr.same_container outside
    refine .array fr.read (metadata.kind.trans kind) (metadata.first ▸ chain.transport ?_) ?_
    · intro slot present child childRead
      obtain ⟨oi⟩ := (owned slot present).info
      have same := ok_injective (oi.read.symm.trans childRead)
      subst child
      obtain ⟨cfr⟩ := frame.read slot oi.node oi.occupied childRead
      exact ⟨cfr.changed, cfr.read, cfr.same_next (.inl fun same => outside (oi.parent.symm.trans same))⟩
    · intro slot present
      exact (owned slot present).transport frame
  | object read kind chain owned =>
    obtain ⟨fr⟩ := frame.read owner _ occupied read
    have metadata := fr.same_container outside
    refine .object fr.read (metadata.kind.trans kind) (metadata.first ▸ chain.transport ?_) ?_
    · intro slot key present child childRead
      obtain ⟨oi⟩ := (owned (slot, key) present).info
      have same := ok_injective (oi.read.symm.trans childRead)
      subst child
      obtain ⟨cfr⟩ := frame.read slot oi.node oi.occupied childRead
      exact ⟨cfr.changed, cfr.read, cfr.same_name, cfr.same_next (.inl fun same => outside (oi.parent.symm.trans same))⟩
    · intro entry present
      exact (owned entry present).transport frame

/-- Appending in wire order gives a permutation of the stored list. For
arrays and for canonical input, the orders agree exactly. -/
structure ChildOrder (mode : Spelling) (kind : ContainerKind) (wire stored : List ChildEntry) : Prop where
  perm : wire.Perm stored
  exactOrder : mode = .Canonical ∨ kind = .array → wire = stored

theorem ChildOrder.refl (mode : Spelling) (kind : ContainerKind) (children : List ChildEntry) :
    ChildOrder mode kind children children := ⟨List.Perm.refl _, fun _ => rfl⟩

theorem ChildOrder.trans {mode : Spelling} {kind : ContainerKind} {left middle right : List ChildEntry}
    (before : ChildOrder mode kind left middle) (after : ChildOrder mode kind middle right) :
    ChildOrder mode kind left right :=
  ⟨before.perm.trans after.perm, fun order => (before.exactOrder order).trans (after.exactOrder order)⟩

theorem ChildOrder.append {mode : Spelling} {kind : ContainerKind} {left right : List ChildEntry}
    (ordered : ChildOrder mode kind left right) (tail : List ChildEntry) :
    ChildOrder mode kind (left ++ tail) (right ++ tail) :=
  ⟨ordered.perm.append_right tail, fun order => congrArg (· ++ tail) (ordered.exactOrder order)⟩

structure ChildInsertionLists {capacity : Usize} (input : Slice U8) (index next : parse.Index capacity)
    (mode : Spelling) (owner slot : Usize) (nameSpan : Span) where
  kind : ContainerKind
  label : List Char
  previous : List ChildEntry
  children : List ChildEntry
  old_list : ChildList input index owner kind previous
  new_list : ChildList input next owner kind children
  order : ChildOrder mode kind (previous ++ [(slot, label)]) children
  array_label : kind = .array → label = []
  object_name : kind = .object → ∃ first, nameSpan.start + 1#usize = ok first ∧ NameScalars input first label

theorem ChildInsertion.lists {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {mode : Spelling} {owner slot : Usize} {nameSpan : Span}
    (inserted : ChildInsertion input index next mode owner slot nameSpan)
    (old : IndexMembers input index membersMax) (updated : IndexMembers input next membersMax)
    (inside : owner.val < index.len.val) (insideNext : owner.val < next.len.val) :
    Nonempty (ChildInsertionLists input index next mode owner slot nameSpan) := by
  cases inserted with
  | array oldRead newRead kind newKind before after =>
    obtain ⟨oldArray⟩ := (nonobject_members (by simp [kind])).mp (old.2 owner _ inside oldRead).2.2
    obtain ⟨newArray⟩ := (nonobject_members (by simp [newKind])).mp (updated.2 owner _ insideNext newRead).2.2
    have oldSame := oldArray.chain.unique before
    have newSame := newArray.chain.unique after
    have oldOwned := oldSame ▸ oldArray.owned
    have newOwned := newSame ▸ newArray.owned
    exact ⟨{
      kind := .array
      label := []
      previous := _
      children := _
      old_list := .array oldRead kind before oldOwned
      new_list := .array newRead newKind after newOwned
      order := by rw [List.map_append]; exact .refl _ _ _
      array_label := fun _ => rfl
      object_name := fun different => by cases different
    }⟩
  | @object oldRow newRow front back key first oldRead newRead kind newKind before after advance decoded canonical =>
    have oldObject := (old.2 owner _ inside oldRead).2.2
    have newObject := (updated.2 owner _ insideNext newRead).2.2
    simp only [ContainerMembers, kind] at oldObject
    simp only [ContainerMembers, newKind] at newObject
    obtain ⟨oldEntries, oldMembers, _⟩ := oldObject
    obtain ⟨newEntries, newMembers, _⟩ := newObject
    have oldSame := oldMembers.chain.unique before
    have newSame := newMembers.chain.unique after
    subst oldEntries
    subst newEntries
    exact ⟨{
      kind := .object
      label := key
      previous := _
      children := _
      old_list := .object oldRead kind before oldMembers.owned
      new_list := .object newRead newKind after newMembers.owned
      order := {
        perm := by rw [List.append_assoc]; exact (List.perm_append_singleton (slot, key) back).append_left front
        exactOrder := by
          rintro (canonicalMode | different)
          · simp [canonical canonicalMode]
          · cases different
      }
      array_label := fun different => by cases different
      object_name := fun _ => ⟨first, advance, decoded⟩
    }⟩

end JsonProtoSpec.Runtime
