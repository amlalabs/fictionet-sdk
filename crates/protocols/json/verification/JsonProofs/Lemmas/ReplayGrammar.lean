module

public import JsonProofs.Lemmas.IndexedFits
public import JsonProofs.Lemmas.IndexedGrammarTail
public import JsonProofs.Lemmas.ParserValueReadiness
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.IndexedFits
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.IndexedGrammarTail
import all JsonProofs.Lemmas.ParserGrammar
import all JsonProofs.Lemmas.ParserValueReadiness

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std fictionet_proto_json

/-- The next grammar production at a container cursor. -/
inductive ReadsChildrenStep (kind : ContainerKind) (phase : parse.Phase)
    (tokens rest : List Token) (children : List NamedValue) : Prop where
  | close (notNext : phase ≠ .Next) (tokens_eq : tokens = kind.closer :: rest)
      (empty : children = []) :
      ReadsChildrenStep kind phase tokens rest children
  | comma (next : List Token) (after : phase = .After) (tokens_eq : tokens = .comma :: next)
      (reads : ReadsChildren kind .Next next rest children) :
      ReadsChildrenStep kind phase tokens rest children
  | child (label : List Char) (value : Value) (input next : List Token)
      (later : List NamedValue) (work : Nat) (notAfter : phase ≠ .After)
      (tokens_eq : tokens = childHeader kind label ++ input)
      (children_eq : children = (label, value) :: later)
      (readValue : Reads .value input value next work)
      (readsLater : ReadsChildren kind .After next rest later) :
      ReadsChildrenStep kind phase tokens rest children

/-- Identify the next grammar production at a container cursor. -/
theorem ReadsChildren.decompose {kind : ContainerKind} {phase : parse.Phase}
    {tokens rest : List Token} {children : List NamedValue}
    (reads : ReadsChildren kind phase tokens rest children) :
    ReadsChildrenStep kind phase tokens rest children := by
  cases kind with
  | array =>
    cases phase with
    | First =>
      obtain ⟨_, read⟩ := reads
      cases children with
      | nil =>
        cases read
        exact .close parse.Phase.noConfusion rfl rfl
      | cons entry later =>
        obtain ⟨label, value⟩ := entry
        simp only [List.map_cons] at read
        cases read with
        | firstItem first remaining =>
          exact .child label value _ _ later _ parse.Phase.noConfusion rfl rfl first ⟨_, remaining⟩
    | Next =>
      obtain ⟨_, read⟩ := reads
      cases children with
      | nil => cases read
      | cons entry later =>
        obtain ⟨label, value⟩ := entry
        simp only [List.map_cons] at read
        cases read with
        | moreItems first remaining =>
          exact .child label value _ _ later _ parse.Phase.noConfusion rfl rfl first ⟨_, remaining⟩
    | After =>
      obtain ⟨work, read⟩ := reads
      cases children with
      | nil =>
        cases read
        exact .close parse.Phase.noConfusion rfl rfl
      | cons entry later =>
        simp only [List.map_cons] at read
        cases read with
        | moreItems first remaining =>
          exact .comma _ rfl rfl ⟨_, .moreItems first remaining⟩
  | object =>
    cases phase <;> obtain ⟨work, read⟩ := reads
    case First =>
      cases read with
      | emptyMembers => exact .close parse.Phase.noConfusion rfl rfl
      | firstMember first remaining =>
        exact .child _ _ _ _ _ _ parse.Phase.noConfusion rfl rfl first ⟨_, remaining⟩
    case Next =>
      cases read with
      | moreMembers first remaining =>
        exact .child _ _ _ _ _ _ parse.Phase.noConfusion rfl rfl first ⟨_, remaining⟩
    case After =>
      cases read with
      | closeMembers => exact .close parse.Phase.noConfusion rfl rfl
      | moreMembers first remaining =>
        exact .comma _ rfl rfl ⟨_, .moreMembers first remaining⟩

/-- Whether a value starts with a scalar token or a container opener. -/
inductive ReadsValueStep (tokens rest : List Token) (value : Value) (work : Nat) : Prop where
  | scalar (token : Token) (kind : Kind) (tokens_eq : tokens = token :: rest)
      (hasKind : tokenValueKind token = some kind) (notObject : kind ≠ .Object) (notArray : kind ≠ .Array) :
      ReadsValueStep tokens rest value work
  | container (kind : ContainerKind) (inner : List Token) (children : List NamedValue)
      (tokens_eq : tokens = kind.opener :: inner) (value_eq : value = containerValue kind children)
      (reads : ReadsChildren kind .First inner rest children) :
      ReadsValueStep tokens rest value work

/-- A value starts with a scalar token or a container opener. -/
theorem reads_value_decompose {tokens rest : List Token} {value : Value} {work : Nat}
    (read : Reads .value tokens value rest work) :
    ReadsValueStep tokens rest value work := by
  cases read with
  | null => exact .scalar .null .Null rfl rfl Kind.noConfusion Kind.noConfusion
  | boolean =>
    rename_i b
    cases b
    · exact .scalar (.boolean false) .False rfl rfl Kind.noConfusion Kind.noConfusion
    · exact .scalar (.boolean true) .True rfl rfl Kind.noConfusion Kind.noConfusion
  | number => exact .scalar _ .Number rfl rfl Kind.noConfusion Kind.noConfusion
  | string => exact .scalar _ .String rfl rfl Kind.noConfusion Kind.noConfusion
  | @array input items _ work reading =>
    let children : List NamedValue := items.map (fun item => ([], item))
    have projected : children.map Prod.snd = items := by simp [children, List.map_map, Function.comp_def]
    exact .container .array input children rfl (congrArg ValueOf.array projected.symm)
      ⟨work, by rwa [projected]⟩
  | object reading => exact .container .object _ _ rfl rfl ⟨_, reading⟩

theorem read_value_token_fits {capacity : Usize} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {depth : Usize} {token : Token} {tokens rest : List Token}
    {value : Value} {work count : Nat} (read : Reads .value (token :: tokens) value rest work)
    (fits : Fits (profileLimits limits capacity) canonical depth.val value count) :
    tokenValueFits limits depth token := by
  cases read <;> cases fits <;> trivial

theorem value_token_ne_closer {kind : ContainerKind} {token : Token} {valueKind : Kind}
    (hasKind : tokenValueKind token = some valueKind) : token ≠ kind.closer := by
  intro same
  subst token
  cases kind <;> contradiction

end JsonProtoSpec.Runtime
