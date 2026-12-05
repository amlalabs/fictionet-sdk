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
    obtain ⟨row, found, _, _, _, unchanged, _⟩ := frame.read owner _ occupied read
    have metadata := unchanged outside
    refine .array found (metadata.kind.trans kind) (metadata.first ▸ chain.transport ?_) ?_
    · intro slot present child childRead
      obtain ⟨_, used, old, oldRead, parent⟩ := owned slot present
      have same := ok_injective (oldRead.symm.trans childRead)
      subst old
      obtain ⟨updated, found, _, _, next, _⟩ := frame.read slot child used childRead
      exact ⟨updated, found, next (.inl fun same => outside (parent.symm.trans same))⟩
    · intro slot present
      exact (owned slot present).transport frame
  | object read kind chain owned =>
    obtain ⟨row, found, _, _, _, unchanged, _⟩ := frame.read owner _ occupied read
    have metadata := unchanged outside
    refine .object found (metadata.kind.trans kind) (metadata.first ▸ chain.transport ?_) ?_
    · intro slot key present child childRead
      obtain ⟨_, used, old, oldRead, parent⟩ := owned (slot, key) present
      have same := ok_injective (oldRead.symm.trans childRead)
      subst old
      obtain ⟨updated, found, sameName, _, next, _⟩ := frame.read slot child used childRead
      exact ⟨updated, found, sameName, next (.inl fun same => outside (parent.symm.trans same))⟩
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

theorem ChildInsertion.lists {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {mode : Spelling} {owner slot : Usize} {nameSpan : Span}
    (inserted : ChildInsertion input index next mode owner slot nameSpan)
    (old : IndexMembers input index membersMax) (updated : IndexMembers input next membersMax)
    (inside : owner.val < index.len.val) (insideNext : owner.val < next.len.val) :
    ∃ kind label previous children, ChildList input index owner kind previous ∧
      ChildList input next owner kind children ∧ ChildOrder mode kind (previous ++ [(slot, label)]) children ∧
      (kind = .array → label = []) ∧
      (kind = .object → ∃ first, nameSpan.start + 1#usize = ok first ∧ NameScalars input first label) := by
  cases inserted with
  | array oldRead newRead kind newKind before after =>
    have oldArray := (nonobject_members (by simp [kind])).mp (old.2 owner _ inside oldRead).2.2
    obtain ⟨_, oldSlots, oldChain, _, _, _, oldOwned⟩ := oldArray
    have newArray := (nonobject_members (by simp [newKind])).mp (updated.2 owner _ insideNext newRead).2.2
    obtain ⟨_, newSlots, newChain, _, _, _, newOwned⟩ := newArray
    have oldSame := oldChain.unique before
    have newSame := newChain.unique after
    subst oldSlots
    subst newSlots
    refine ⟨.array, [], _, _, .array oldRead kind before oldOwned, .array newRead newKind after newOwned, ?_, ?_, ?_⟩
    · rw [List.map_append]
      exact .refl _ _ _
    · intro; rfl
    · intro different; cases different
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
    refine ⟨.object, key, _, _, .object oldRead kind before oldMembers.owned,
      .object newRead newKind after newMembers.owned, ⟨?_, ?_⟩, ?_, fun _ => ⟨first, advance, decoded⟩⟩
    · rw [List.append_assoc]
      exact (List.perm_append_singleton (slot, key) back).append_left front
    · rintro (canonicalMode | different)
      · simp [canonical canonicalMode]
      · cases different
    · intro different
      cases different

end JsonProtoSpec.Runtime
