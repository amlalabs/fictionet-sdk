module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProtoSpec.Grammar
public import FictionetProtoJson.Groups.Kind
public import FictionetProtoJson.Groups.parse_Phase
public import FictionetProtoJson.Groups.parse_Index_child
public import FictionetProtoJson.Groups.parse_Index_close

@[expose] public section

namespace JsonProtoSpec.Runtime

open fictionet_proto_json

inductive ContainerKind where
  | array | object

def ContainerKind.parserKind : ContainerKind → Kind
  | .array => .Array
  | .object => .Object

def ContainerKind.opener : ContainerKind → Token
  | .array => .leftBracket
  | .object => .leftBrace

def ContainerKind.closer : ContainerKind → Token
  | .array => .rightBracket
  | .object => .rightBrace

/-- The RFC productions still to be read at a container cursor. In `Next`,
the comma has already been consumed, so the production sees it prepended. -/
def ContainerTail (kind : ContainerKind) (phase : parse.Phase) : List Token → List Token → Prop :=
  match kind, phase with
  | .array, .First => fun input rest => ∃ items work, Reads .items input items rest work
  | .array, .After => fun input rest => ∃ items work, Reads .afterItem input items rest work
  | .array, .Next => fun input rest => ∃ items work, Reads .afterItem (.comma :: input) items rest work
  | .object, .First => fun input rest => ∃ members work, Reads .members input members rest work
  | .object, .After => fun input rest => ∃ members work, Reads .afterMember input members rest work
  | .object, .Next => fun input rest => ∃ members work, Reads .afterMember (.comma :: input) members rest work

/-- At most the innermost container can be expecting its first child or a
child after a comma. Each ancestor resumes after a completed child. -/
def GrammarTail (phase : parse.Phase) : List ContainerKind → List Token → Prop
  | [], tokens => tokens = []
  | kind :: ancestors, tokens => ∃ rest, ContainerTail kind phase tokens rest ∧
      GrammarTail .After ancestors rest

inductive MemberPrefix : ContainerKind → List Token → Prop where
  | array : MemberPrefix .array []
  | object (label : List Char) : MemberPrefix .object [.string label, .colon]

/-- Completing a newly entered container completes a value at the opener. -/
theorem ContainerTail.open_value {kind : ContainerKind} {tokens rest : List Token}
    (tail : ContainerTail kind .First tokens rest) :
    ∃ value work, Reads .value (kind.opener :: tokens) value rest work := by
  cases kind with
  | array =>
    obtain ⟨items, work, read⟩ := tail
    exact ⟨.array items, work + 1, .array read⟩
  | object =>
    obtain ⟨members, work, read⟩ := tail
    exact ⟨.object members, work + 1, .object read⟩

theorem GrammarTail.comma {kind : ContainerKind} {ancestors : List ContainerKind}
    {tokens : List Token} (tail : GrammarTail .Next (kind :: ancestors) tokens) :
    GrammarTail .After (kind :: ancestors) (.comma :: tokens) := by
  obtain ⟨rest, inner, outer⟩ := tail
  refine ⟨rest, ?_, outer⟩
  cases kind <;> exact inner

theorem GrammarTail.close {kind : ContainerKind} {phase : parse.Phase}
    {ancestors : List ContainerKind} {tokens : List Token} (before : phase ≠ .Next)
    (tail : GrammarTail .After ancestors tokens) :
    GrammarTail phase (kind :: ancestors) (kind.closer :: tokens) := by
  refine ⟨tokens, ?_, tail⟩
  cases kind <;> cases phase
  · exact ⟨[], 1, .emptyItems⟩
  · exact (before rfl).elim
  · exact ⟨[], 1, .closeItems⟩
  · exact ⟨[], 1, .emptyMembers⟩
  · exact (before rfl).elim
  · exact ⟨[], 1, .closeMembers⟩

/-- Attach a complete child to the remaining productions of its parent. -/
theorem GrammarTail.child {kind : ContainerKind} {phase : parse.Phase}
    {ancestors : List ContainerKind} {header input next : List Token} {value : Value} {work : Nat}
    (before : phase ≠ .After) (named : MemberPrefix kind header)
    (read : Reads .value input value next work) (tail : GrammarTail .After (kind :: ancestors) next) :
    GrammarTail phase (kind :: ancestors) (header ++ input) := by
  obtain ⟨rest, complete, outer⟩ := tail
  refine ⟨rest, ?_, outer⟩
  cases named with
  | array =>
    obtain ⟨items, extra, complete⟩ := complete
    cases phase with
    | First => exact ⟨value :: items, work + extra + 1, .firstItem read complete⟩
    | Next => exact ⟨value :: items, work + extra + 1, .moreItems read complete⟩
    | After => exact (before rfl).elim
  | object label =>
    obtain ⟨members, extra, complete⟩ := complete
    cases phase with
    | First => exact ⟨(label, value) :: members, work + extra + 1, .firstMember read complete⟩
    | Next => exact ⟨(label, value) :: members, work + extra + 1, .moreMembers read complete⟩
    | After => exact (before rfl).elim

end JsonProtoSpec.Runtime
