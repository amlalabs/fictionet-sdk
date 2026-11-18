module

public import JoseSnapshotCodec
public import JsonProtoSpec.GeneralWireTrace
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec.Runtime

private def RootKind {capacity : Usize} (index : parse.Index capacity) (kind : Kind) : Prop :=
  (0#usize).val < index.len.val ∧ ∃ node, readNode index 0#usize = ok node ∧ node.kind = kind

private theorem RootKind.transport {capacity : Usize} {index next : parse.Index capacity}
    {kind : Kind} {edited : Usize} (root : RootKind index kind)
    (frame : MemberFrame index next edited) : RootKind next kind := by
  obtain ⟨occupied, node, read, same⟩ := root
  obtain ⟨changed, found, _, _, _, _, opening⟩ := frame.read _ _ occupied read
  exact ⟨occupied.trans_le frame.length, changed, found, opening.kind.trans same⟩

private theorem root_kind_step {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {cursor following : parse.Cursor}
    {limits : Limits} {mode : Spelling} {kind : Kind}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (running : cursor.parent ≠ NO_NODE)
    (root : RootKind index kind)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    RootKind next kind := by
  have inside := valid.1.occupied running
  unfold parse.Index.step at step
  obtain ⟨skipped, _, step⟩ := (bind_returns _ _ _).mp step
  cases skipped with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    obtain ⟨node, read, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨delimiter, _, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨token, _, step⟩ := (bind_returns _ _ _).mp step
    split at step
    · obtain ⟨_, _, _, frame, _, _, _⟩ := close_refines before valid running read step
      exact root.transport frame
    · have inserted
          (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
          RootKind next kind := by
        obtain ⟨_, _, _, frame, _⟩ := child_refines before inside valid added
        exact root.transport frame
      cases phase : cursor.phase <;> rw [phase] at step
      · exact inserted step
      · exact inserted step
      · dsimp only at step
        split at step
        · cases congrArg Prod.fst (ok_injective step)
        · obtain ⟨_, _, returned⟩ := (bind_returns _ _ _).mp step
          have same : index = next := congrArg Prod.snd (ok_injective returned)
          exact same ▸ root

private theorem root_kind_trace {capacity : Usize} {input : Slice U8}
    {index final : parse.Index capacity} {cursor finishing : parse.Cursor}
    {limits : Limits} {mode : Spelling} {kind : Kind} {tokens : List JsonProtoSpec.Token}
    (trace : TokensFrom input limits mode index cursor final finishing tokens)
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (root : RootKind index kind) :
    RootKind final kind := by
  induction trace with
  | stopped => exact root
  | continued running stepped _ _ ih =>
    obtain ⟨maintained, following⟩ := step_members before valid running stepped
    exact ih maintained following (root_kind_step before valid running root stepped)

private theorem object_opening {input : Slice U8} {node : Node} {token : JsonProtoSpec.Token}
    (opened : OpeningToken input node token) (object : node.kind = .Object) : token = .leftBrace := by
  cases opened with
  | @container kind matched =>
    cases kind <;> simp_all [ContainerKind.parserKind, ContainerKind.opener]
  | null meaning | boolean meaning | number meaning | string meaning =>
    exact (meaning.noncontainer.1 object).elim

/-- A token trace whose final index has an object at slot zero opens with
the object delimiter and therefore has a source-order object meaning. -/
theorem document_tokens_object {capacity : Usize} {input : Slice U8}
    {limits : Limits} {mode : Spelling} {final : parse.Index capacity}
    {tokens : List JsonProtoSpec.Token} {value : JsonProtoSpec.Value}
    (trace : DocumentTokens input limits mode final tokens)
    (grammar : JsonProtoSpec.Document tokens value)
    {root : Node} (found : readNode final 0#usize = ok root) (object : root.kind = .Object) :
    ∃ members, value = .object members := by
  obtain ⟨_, initialRoot, slot, initial, cursor, finishing, token, rest, _, read, pushed,
    entered, opened, traced, _, _, rfl⟩ := trace
  obtain ⟨before, valid, _⟩ := initialized_parser read pushed entered
  obtain ⟨slotEq, length, _, stored, _⟩ := push_reads pushed
  change slot = 0#usize at slotEq
  subst slot
  have occupied : (0#usize).val < initial.len.val := by
    change initial.len.val = 0 + 1 at length
    change 0 < initial.len.val
    omega
  have initialKind : RootKind initial initialRoot.kind := ⟨occupied, initialRoot, stored, rfl⟩
  obtain ⟨_, finalRoot, finalRead, kind⟩ := root_kind_trace traced before valid initialKind
  have same : finalRoot = root := ok_injective (finalRead.symm.trans found)
  have opener := object_opening opened (kind.symm.trans (same ▸ object))
  subst token
  obtain ⟨_, parsed⟩ := grammar
  cases parsed with
  | object read => exact ⟨_, rfl⟩

/-- The original general JSON bytes have one source-order object meaning
whenever the returned index has an object at slot zero. -/
theorem general_wire_object {capacity : Usize} {input : Slice U8} {limits : Limits}
    {document : fictionet_proto_json.Document capacity}
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document))
    {root : Node} (found : readNode document.index 0#usize = ok root) (object : root.kind = .Object) :
    ∃ text tokens members,
      String.fromUTF8? (inputByteArray input) = some text ∧
      JsonProtoSpec.generalTokens text.toList = some tokens ∧
      JsonProtoSpec.Document tokens (.object members) ∧
      (∀ value, JsonProtoSpec.Document tokens value → value = .object members) := by
  obtain ⟨text, tokens, value, utf8, lexed, grammar, trace⟩ := general_decode_wire_grammar decoded
  obtain ⟨members, rfl⟩ := document_tokens_object trace grammar found object
  exact ⟨text, tokens, members, utf8, lexed, grammar,
    fun _ other => JsonProtoSpec.document_unique other grammar⟩

/-- A successful JOSE snapshot has a unique object derivation in the
independent lexer and grammar on the original bytes. -/
theorem snapshot_wire_object {capacity : Usize} {input : Slice U8} {limits : Limits}
    {snapshot : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity input limits = ok (.Ok snapshot)) :
    ∃ text tokens members,
      String.fromUTF8? (inputByteArray input) = some text ∧
      JsonProtoSpec.generalTokens text.toList = some tokens ∧
      JsonProtoSpec.Document tokens (.object members) ∧
      (∀ value, JsonProtoSpec.Document tokens value → value = .object members) := by
  obtain ⟨document, root, decoded, rootRead, object⟩ :=
    (translated_object_acceptance capacity input limits).mp ⟨snapshot, parsed⟩
  obtain ⟨_, _, actual, actualRead, stored⟩ := translated_json_root decoded
  have same := Option.some.inj (ok_injective (actualRead.symm.trans rootRead))
  subst actual
  have found : readNode document.index 0#usize = ok root := by
    change Array.index_usize document.index.nodes 0#usize = ok root
    simp [Array.index_usize, Array.getElem?_Usize_eq, stored]
  exact general_wire_object decoded found object

end JoseCodec
