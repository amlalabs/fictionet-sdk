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
inductive IndexedGrammarTail {capacity : Usize} (input : Slice U8) (current final : parse.Index capacity)
    (mode : Spelling) : parse.Phase → List OpenContainer → List Token → Prop where
  | nil {phase : parse.Phase} : IndexedGrammarTail input current final mode phase [] []
  | cons {phase : parse.Phase} {owner : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
      {tokens rest : List Token} {pending : List ChildEntry} {values : List NamedValue}
      (reads : ReadsChildren kind phase tokens rest values)
      (matched : List.Forall₂ (ChildAgreement input final mode) pending values)
      (grows : ∀ previous, ChildList input current owner kind previous →
        ∃ stored, ChildList input final owner kind stored ∧ ChildOrder mode kind (previous ++ pending) stored)
      (outer : IndexedGrammarTail input current final mode .After ancestors rest) :
      IndexedGrammarTail input current final mode phase ((owner, kind) :: ancestors) tokens

theorem IndexedGrammarTail.rebase {capacity : Usize} {input : Slice U8}
    {before current final : parse.Index capacity} {mode : Spelling} {phase : parse.Phase}
    {path : List OpenContainer} {tokens : List Token}
    (tail : IndexedGrammarTail input current final mode phase path tokens)
    (preserved : ∀ entry ∈ path, ∀ previous, ChildList input before entry.1 entry.2 previous →
      ChildList input current entry.1 entry.2 previous) :
    IndexedGrammarTail input before final mode phase path tokens := by
  induction tail with
  | nil => exact .nil
  | cons read matched grows _ ih =>
    exact .cons read matched
      (fun children chain => grows children (preserved (_, _) (by simp) children chain))
      (ih (fun entry listed => preserved entry (List.mem_cons_of_mem _ listed)))

theorem IndexedGrammarTail.comma {capacity : Usize} {input : Slice U8} {current final : parse.Index capacity}
    {mode : Spelling} {owner : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
    {tokens : List Token}
    (tail : IndexedGrammarTail input current final mode .Next ((owner, kind) :: ancestors) tokens) :
    IndexedGrammarTail input current final mode .After ((owner, kind) :: ancestors) (.comma :: tokens) := by
  cases tail with
  | cons reads matched grows outer =>
    exact .cons reads.comma matched grows outer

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
  cases tail with
  | @cons _ _ _ _ _ rest pending values later matched grows outer =>
    refine .cons (later.child allowed read) (.cons child matched) ?_ (outer.rebase preserved)
    intro earlier children
    have same := children.unique oldList
    subst earlier
    obtain ⟨stored, finalList, growth⟩ := grows _ newList
    exact ⟨stored, finalList, by simpa only [List.append_assoc, List.singleton_append] using
      (order.append pending).trans growth⟩

structure EnteredGrammarTail {capacity : Usize} (input : Slice U8) (current final : parse.Index capacity)
    (mode : Spelling) (owner : Usize) (kind : ContainerKind) (ancestors : List OpenContainer)
    (tokens : List Token) where
  rest : List Token
  value : Value
  indexed : Value
  work : Nat
  read : Reads .value (kind.opener :: tokens) value rest work
  indexed_value : IndexedValue input final owner indexed
  agreement : ValueAgreement mode value indexed
  outer : IndexedGrammarTail input current final mode .After ancestors rest

theorem IndexedGrammarTail.entered {capacity : Usize} {input : Slice U8} {current final : parse.Index capacity}
    {mode : Spelling} {owner : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
    {tokens : List Token}
    (tail : IndexedGrammarTail input current final mode .First ((owner, kind) :: ancestors) tokens)
    (empty : ChildList input current owner kind []) :
    Nonempty (EnteredGrammarTail input current final mode owner kind ancestors tokens) := by
  cases tail with
  | @cons _ _ _ _ _ rest pending values read matched grows outer =>
    obtain ⟨stored, finalList, order⟩ := grows [] empty
    obtain ⟨indexed, value, agreement⟩ := finalList.agrees order matched
    obtain ⟨work, grammar⟩ := read.value
    exact ⟨{
      rest := rest
      value := containerValue kind values
      indexed := indexed
      work := work
      read := grammar
      indexed_value := value
      agreement := agreement
      outer := outer
    }⟩

end JsonProtoSpec.Runtime
