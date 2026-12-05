module

public import JsonProofs.Lemmas.ParserGrammarTrace
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

def IsScalarValue : Value → Prop
  | .array _ | .object _ => False
  | _ => True

private def ScalarTokenMeaning (input : Slice U8) (node : Node) : Token → Prop
  | .null => ScalarMeaning input node .null
  | .boolean value => ScalarMeaning input node (.boolean value)
  | .number value => ScalarMeaning input node (.number value)
  | .string value => ScalarMeaning input node (.string value)
  | _ => True

private theorem OpeningToken.agrees_scalar_document {input : Slice U8} {node : Node}
    {token : Token} {tail : List Token} {value : Value}
    (opened : OpeningToken input node token)
    (grammar : JsonProtoSpec.Document (token :: tail) value) (scalar : IsScalarValue value) :
    ScalarMeaning input node value := by
  have meaning : ScalarTokenMeaning input node token := by
    cases opened with
    | @container kind _ => cases kind <;> trivial
    | _ => assumption
  obtain ⟨work, read⟩ := grammar
  cases read <;> try exact scalar.elim
  all_goals exact meaning

private theorem TokensFrom.finished_index {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {initial final : parse.Index capacity}
    {cursor finishing : parse.Cursor} {tokens : List Token}
    (observed : TokensFrom input limits mode initial cursor final finishing tokens)
    (finished : cursor.parent = NO_NODE) : final = initial := by
  cases observed with
  | stopped => rfl
  | continued openContainer _ _ _ => exact (openContainer finished).elim

/-- For either decoder, a scalar derived from the actual wire-token trace
is precisely the same scalar at slot zero of the returned index. -/
theorem DocumentTokens.scalar_value {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {final : parse.Index capacity}
    {tokens : List Token} {value : Value}
    (observed : DocumentTokens input limits mode final tokens)
    (grammar : JsonProtoSpec.Document tokens value) (scalar : IsScalarValue value) :
    IndexedValue input final 0#usize value := by
  have meaning := observed.opened.agrees_scalar_document (observed.tokens_eq ▸ grammar) scalar
  have ⟨noObject, noArray⟩ := meaning.noncontainer
  have parent := (value_empty_member_links observed.parsed).parent
  have exited : observed.cursor.parent = NO_NODE := by
    have entered := observed.entered
    rw [enter_eq_enter_parts, enter_parts_scalar_eq noObject noArray] at entered
    exact (congrArg parse.Cursor.parent (ok_injective entered)).symm.trans parent
  have pr := push_reads observed.pushed
  have slotEq : observed.slot = 0#usize := pr.slot_eq
  have atRoot : IndexedValue input observed.index 0#usize value := slotEq ▸ .scalar pr.read_new meaning
  exact (observed.observed.finished_index exited).symm ▸ atRoot

end JsonProtoSpec.Runtime
