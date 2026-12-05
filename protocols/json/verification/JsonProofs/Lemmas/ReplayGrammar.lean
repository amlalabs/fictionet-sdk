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

/-- Identify the next grammar production at a container cursor. -/
theorem ReadsChildren.decompose {kind : ContainerKind} {phase : parse.Phase}
    {tokens rest : List Token} {children : List NamedValue}
    (reads : ReadsChildren kind phase tokens rest children) :
    (phase ≠ .Next ∧ tokens = kind.closer :: rest ∧ children = []) ∨
    (∃ next, phase = .After ∧ tokens = .comma :: next ∧
      ReadsChildren kind .Next next rest children) ∨
    (∃ label value input next later work, phase ≠ .After ∧
      tokens = childHeader kind label ++ input ∧ children = (label, value) :: later ∧
      Reads .value input value next work ∧ ReadsChildren kind .After next rest later) := by
  cases kind with
  | array =>
    cases phase with
    | First =>
      obtain ⟨_, read⟩ := reads
      cases children with
      | nil =>
        cases read
        exact .inl ⟨parse.Phase.noConfusion, rfl, rfl⟩
      | cons entry later =>
        obtain ⟨label, value⟩ := entry
        simp only [List.map_cons] at read
        cases read with
        | firstItem first remaining =>
          exact .inr (.inr ⟨label, value, _, _, later, _, parse.Phase.noConfusion,
            rfl, rfl, first, ⟨_, remaining⟩⟩)
    | Next =>
      obtain ⟨_, read⟩ := reads
      cases children with
      | nil => cases read
      | cons entry later =>
        obtain ⟨label, value⟩ := entry
        simp only [List.map_cons] at read
        cases read with
        | moreItems first remaining =>
          exact .inr (.inr ⟨label, value, _, _, later, _, parse.Phase.noConfusion,
            rfl, rfl, first, ⟨_, remaining⟩⟩)
    | After =>
      obtain ⟨work, read⟩ := reads
      cases children with
      | nil =>
        cases read
        exact .inl ⟨parse.Phase.noConfusion, rfl, rfl⟩
      | cons entry later =>
        simp only [List.map_cons] at read
        cases read with
        | moreItems first remaining =>
          exact .inr (.inl ⟨_, rfl, rfl, ⟨_, .moreItems first remaining⟩⟩)
  | object =>
    cases phase <;> obtain ⟨work, read⟩ := reads
    case First =>
      cases read with
      | emptyMembers => exact .inl ⟨parse.Phase.noConfusion, rfl, rfl⟩
      | firstMember first remaining =>
        exact .inr (.inr ⟨_, _, _, _, _, _, parse.Phase.noConfusion, rfl, rfl,
          first, ⟨_, remaining⟩⟩)
    case Next =>
      cases read with
      | moreMembers first remaining =>
        exact .inr (.inr ⟨_, _, _, _, _, _, parse.Phase.noConfusion, rfl, rfl,
          first, ⟨_, remaining⟩⟩)
    case After =>
      cases read with
      | closeMembers => exact .inl ⟨parse.Phase.noConfusion, rfl, rfl⟩
      | moreMembers first remaining =>
        exact .inr (.inl ⟨_, rfl, rfl, ⟨_, .moreMembers first remaining⟩⟩)

/-- A value starts with a scalar token or a container opener. -/
theorem reads_value_decompose {tokens rest : List Token} {value : Value} {work : Nat}
    (read : Reads .value tokens value rest work) :
    (∃ token kind, tokens = token :: rest ∧ tokenValueKind token = some kind ∧
      kind ≠ .Object ∧ kind ≠ .Array) ∨
    (∃ kind inner children, tokens = kind.opener :: inner ∧ value = containerValue kind children ∧
      ReadsChildren kind .First inner rest children) := by
  cases read with
  | null => exact .inl ⟨.null, .Null, rfl, rfl, Kind.noConfusion, Kind.noConfusion⟩
  | boolean =>
    rename_i b
    cases b
    · exact .inl ⟨.boolean false, .False, rfl, rfl, Kind.noConfusion, Kind.noConfusion⟩
    · exact .inl ⟨.boolean true, .True, rfl, rfl, Kind.noConfusion, Kind.noConfusion⟩
  | number => exact .inl ⟨_, .Number, rfl, rfl, Kind.noConfusion, Kind.noConfusion⟩
  | string => exact .inl ⟨_, .String, rfl, rfl, Kind.noConfusion, Kind.noConfusion⟩
  | @array input items _ work reading =>
    let children : List NamedValue := items.map (fun item => ([], item))
    have projected : children.map Prod.snd = items := by simp [children, List.map_map, Function.comp_def]
    exact .inr ⟨.array, input, children, rfl, congrArg ValueOf.array projected.symm,
      ⟨work, by rwa [projected]⟩⟩
  | object reading => exact .inr ⟨.object, _, _, rfl, rfl, ⟨_, reading⟩⟩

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
