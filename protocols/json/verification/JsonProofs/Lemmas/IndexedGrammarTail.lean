module

public import JsonProofs.Lemmas.IndexedChildMeaning
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Read the wire children still to come at a container cursor, including
the closing delimiter. The caller has consumed the comma in phase Next. -/
def ReadsChildren (kind : ContainerKind) (phase : parse.Phase) (tokens rest : List Token)
    (children : List NamedValue) : Prop :=
  match kind, phase with
  | .array, .First => ∃ work, Reads .items tokens (children.map Prod.snd) rest work
  | .array, .After => ∃ work, Reads .afterItem tokens (children.map Prod.snd) rest work
  | .array, .Next => ∃ work, Reads .afterItem (.comma :: tokens) (children.map Prod.snd) rest work
  | .object, .First => ∃ work, Reads .members tokens children rest work
  | .object, .After => ∃ work, Reads .afterMember tokens children rest work
  | .object, .Next => ∃ work, Reads .afterMember (.comma :: tokens) children rest work

theorem ReadsChildren.close (kind : ContainerKind) {phase : parse.Phase} (allowed : phase ≠ .Next)
    (rest : List Token) : ReadsChildren kind phase (kind.closer :: rest) rest [] := by
  cases kind <;> cases phase
  · exact ⟨1, .emptyItems⟩
  · exact (allowed rfl).elim
  · exact ⟨1, .closeItems⟩
  · exact ⟨1, .emptyMembers⟩
  · exact (allowed rfl).elim
  · exact ⟨1, .closeMembers⟩

theorem ReadsChildren.comma {kind : ContainerKind} {tokens rest : List Token} {children : List NamedValue}
    (reads : ReadsChildren kind .Next tokens rest children) :
    ReadsChildren kind .After (.comma :: tokens) rest children := by
  cases kind <;> exact reads

def childHeader (kind : ContainerKind) (label : List Char) : List Token :=
  match kind with
  | .array => []
  | .object => [.string label, .colon]

theorem ReadsChildren.child {kind : ContainerKind} {phase : parse.Phase} {input next rest : List Token}
    {label : List Char} {value : Value} {children : List NamedValue} {work : Nat}
    (before : phase ≠ .After) (read : Reads .value input value next work)
    (later : ReadsChildren kind .After next rest children) :
    ReadsChildren kind phase (childHeader kind label ++ input) rest ((label, value) :: children) := by
  cases kind <;> obtain ⟨extra, later⟩ := later <;> cases phase
  · exact ⟨_, .firstItem read later⟩
  · exact ⟨_, .moreItems read later⟩
  · exact (before rfl).elim
  · exact ⟨_, .firstMember read later⟩
  · exact ⟨_, .moreMembers read later⟩
  · exact (before rfl).elim

theorem ReadsChildren.value {kind : ContainerKind} {tokens rest : List Token} {children : List NamedValue}
    (reads : ReadsChildren kind .First tokens rest children) :
    ∃ work, Reads .value (kind.opener :: tokens) (containerValue kind children) rest work := by
  cases kind <;> obtain ⟨work, read⟩ := reads
  · exact ⟨work + 1, .array read⟩
  · exact ⟨work + 1, .object read⟩

abbrev OpenContainer := Usize × ContainerKind

/-- The remaining grammar productions along the open ancestry, together
with the occupied slots that realize each newly read value in the final
index. Each container accounts for its previously linked children too. -/
def IndexedGrammarTail {capacity : Usize} (input : Slice U8) (current final : parse.Index capacity)
    (mode : Spelling) (phase : parse.Phase) : List OpenContainer → List Token → Prop
  | [], tokens => tokens = []
  | (owner, kind) :: ancestors, tokens =>
    ∃ rest pending values, ReadsChildren kind phase tokens rest values ∧
      List.Forall₂ (ChildAgreement input final mode) pending values ∧
      (∀ previous, ChildList input current owner kind previous →
        ∃ stored, ChildList input final owner kind stored ∧ ChildOrder mode kind (previous ++ pending) stored) ∧
      IndexedGrammarTail input current final mode .After ancestors rest

theorem IndexedGrammarTail.rebase {capacity : Usize} {input : Slice U8}
    {before current final : parse.Index capacity} {mode : Spelling} {phase : parse.Phase}
    {path : List OpenContainer} {tokens : List Token}
    (tail : IndexedGrammarTail input current final mode phase path tokens)
    (preserved : ∀ entry ∈ path, ∀ previous, ChildList input before entry.1 entry.2 previous →
      ChildList input current entry.1 entry.2 previous) :
    IndexedGrammarTail input before final mode phase path tokens := by
  induction path generalizing phase tokens with
  | nil => exact tail
  | cons entry ancestors ih =>
    obtain ⟨owner, kind⟩ := entry
    obtain ⟨rest, pending, values, read, matched, grows, outer⟩ := tail
    exact ⟨rest, pending, values, read, matched, fun children chain =>
      grows children (preserved (owner, kind) (by simp) children chain),
      ih outer (fun entry listed => preserved entry (List.mem_cons_of_mem _ listed))⟩

theorem IndexedGrammarTail.comma {capacity : Usize} {input : Slice U8} {current final : parse.Index capacity}
    {mode : Spelling} {owner : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
    {tokens : List Token}
    (tail : IndexedGrammarTail input current final mode .Next ((owner, kind) :: ancestors) tokens) :
    IndexedGrammarTail input current final mode .After ((owner, kind) :: ancestors) (.comma :: tokens) := by
  obtain ⟨rest, pending, values, reads, matched, grows, outer⟩ := tail
  exact ⟨rest, pending, values, reads.comma, matched, grows, outer⟩

theorem IndexedGrammarTail.child {capacity : Usize} {input : Slice U8}
    {before current final : parse.Index capacity} {mode : Spelling} {phase : parse.Phase}
    {owner slot : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
    {tokens next : List Token} {label : List Char} {value : Value} {work : Nat}
    {oldChildren newChildren : List ChildEntry}
    (allowed : phase ≠ .After) (read : Reads .value tokens value next work)
    (child : ChildAgreement input final mode (slot, label) (label, value))
    (oldList : ChildList input before owner kind oldChildren)
    (newList : ChildList input current owner kind newChildren)
    (order : ChildOrder mode kind (oldChildren ++ [(slot, label)]) newChildren)
    (tail : IndexedGrammarTail input current final mode .After ((owner, kind) :: ancestors) next)
    (preserved : ∀ entry ∈ ancestors, ∀ previous, ChildList input before entry.1 entry.2 previous →
      ChildList input current entry.1 entry.2 previous) :
    IndexedGrammarTail input before final mode phase ((owner, kind) :: ancestors) (childHeader kind label ++ tokens) := by
  obtain ⟨rest, pending, values, later, matched, grows, outer⟩ := tail
  refine ⟨rest, (slot, label) :: pending, (label, value) :: values, later.child allowed read, .cons child matched,
    ?_, outer.rebase preserved⟩
  intro earlier children
  have same := children.unique oldList
  subst earlier
  obtain ⟨stored, finalList, growth⟩ := grows _ newList
  exact ⟨stored, finalList, by simpa only [List.append_assoc, List.singleton_append] using
    (order.append pending).trans growth⟩

theorem IndexedGrammarTail.entered {capacity : Usize} {input : Slice U8} {current final : parse.Index capacity}
    {mode : Spelling} {owner : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
    {tokens : List Token}
    (tail : IndexedGrammarTail input current final mode .First ((owner, kind) :: ancestors) tokens)
    (empty : ChildList input current owner kind []) :
    ∃ rest value indexed work, Reads .value (kind.opener :: tokens) value rest work ∧
      IndexedValue input final owner indexed ∧ ValueAgreement mode value indexed ∧
      IndexedGrammarTail input current final mode .After ancestors rest := by
  obtain ⟨rest, pending, values, read, matched, grows, outer⟩ := tail
  obtain ⟨stored, finalList, order⟩ := grows [] empty
  obtain ⟨indexed, value, agreement⟩ := finalList.agrees order matched
  obtain ⟨work, grammar⟩ := read.value
  exact ⟨rest, containerValue kind values, indexed, work, grammar, value, agreement, outer⟩

end JsonProtoSpec.Runtime
