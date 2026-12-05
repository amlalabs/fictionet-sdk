module

public import JsonProofs.Lemmas.EncoderTraversal

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- Opening a value writes a delimiter, a normalized scalar payload, or a
literal from its input span. The name, when present, precedes the value. -/
def openingBytes (input : Slice U8) (strings numbers : Span → List U8) (node : Node) : List U8 :=
  (if node.name.end = node.name.start then [] else strings node.name ++ [58#u8]) ++
    match node.kind with
    | .Object => [123#u8]
    | .Array => [91#u8]
    | .String => strings node.span
    | .Number => numbers node.span
    | _ => spanBytes input node.span

theorem open_emission (input : Slice U8) (strings numbers : Span → List U8) (node : Node)
    (emitName : node.name.end ≠ node.name.start → Emits (encode.string input node.name) (strings node.name))
    (emitString : node.kind = .String → Emits (encode.string input node.span) (strings node.span))
    (emitNumber : node.kind = .Number → ∃ number,
      lex.scan_number input node.span.start = ok (.Ok number) ∧
      Emits (lex.emit_number number input) (numbers node.span))
    (literal : node.kind = .Null ∨ node.kind = .False ∨ node.kind = .True →
      node.span.start.val ≤ node.span.end.val ∧ node.span.end.val ≤ input.length) :
    OpensWith input node (openingBytes input strings numbers node) := by
  intro writer limit room
  by_cases nameless : node.name.end = node.name.start
  · simp only [openingBytes, nameless, ite_true, List.nil_append] at limit room ⊢
    cases kind : node.kind
    case Object | Array =>
      obtain ⟨next, wrote, emitted⟩ :=
        put_emission writer _ (by simpa [kind] using limit) (by simpa [kind] using room)
      exact ⟨next, by simp [encode.open, nameless, kind, wrote, writerRestore]; rfl, emitted⟩
    case String =>
      obtain ⟨next, wrote, emitted⟩ := emitString kind writer (by simpa [kind] using limit)
        (by simpa [kind] using room)
      exact ⟨next, by simp [encode.open, nameless, kind, wrote, writerRestore]; rfl, emitted⟩
    case Number =>
      obtain ⟨value, read, emit⟩ := emitNumber kind
      obtain ⟨next, wrote, emitted⟩ := emit writer (by simpa [kind] using limit)
        (by simpa [kind] using room)
      refine ⟨next, ?_, emitted⟩
      simp [encode.open, nameless, kind, read, core.result.Result.Insts.CoreOpsTry.branch,
        wrote, writerRestore]
      rfl
    case Null | False | True =>
      have ⟨ordered, readable⟩ := literal (by simp [kind])
      obtain ⟨next, copied, emitted⟩ := copy_emission writer input node.span ordered readable
        (by simpa [kind] using limit) (by simpa [kind] using room)
      exact ⟨next, by simp [encode.open, nameless, kind, copied, writerRestore]; rfl, emitted⟩
  · simp only [openingBytes, nameless, ite_false, List.length_append,
      List.length_cons, List.length_nil] at limit room ⊢
    obtain ⟨named, wroteName, emittedName⟩ := emitName nameless writer (by omega) (by omega)
    have ⟨namePosition, nameLength, nameMax, _⟩ := emittedName
    obtain ⟨colon, wroteColon, emittedColon⟩ :=
      put_emission named 58#u8 (by rw [nameMax]; omega) (by omega)
    have ⟨colonPosition, colonLength, colonMax, _⟩ := emittedColon
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at colonPosition
    cases kind : node.kind
    case Object | Array =>
      simp only [kind, List.length_cons, List.length_nil] at limit room
      obtain ⟨next, wrote, emitted⟩ := put_emission colon _ (by rw [colonMax, nameMax]; omega) (by omega)
      refine ⟨next, ?_, (emittedName.append emittedColon).append emitted⟩
      simp [encode.open, nameless, kind, wroteName, wroteColon, wrote,
        core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
      rfl
    case String =>
      simp only [kind] at limit room
      obtain ⟨next, wrote, emitted⟩ := emitString kind colon (by rw [colonMax, nameMax]; omega) (by omega)
      refine ⟨next, ?_, (emittedName.append emittedColon).append emitted⟩
      simp [encode.open, nameless, kind, wroteName, wroteColon, wrote,
        core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
      rfl
    case Number =>
      simp only [kind] at limit room
      obtain ⟨value, read, emit⟩ := emitNumber kind
      obtain ⟨next, wrote, emitted⟩ := emit colon (by rw [colonMax, nameMax]; omega) (by omega)
      refine ⟨next, ?_, (emittedName.append emittedColon).append emitted⟩
      simp [encode.open, nameless, kind, wroteName, wroteColon, read, wrote,
        core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
      rfl
    case Null | False | True =>
      simp only [kind] at limit room
      have ⟨ordered, readable⟩ := literal (by simp [kind])
      obtain ⟨next, wrote, emitted⟩ := copy_emission colon input node.span ordered readable
        (by rw [colonMax, nameMax]; omega) (by omega)
      refine ⟨next, ?_, (emittedName.append emittedColon).append emitted⟩
      simp [encode.open, nameless, kind, wroteName, wroteColon, wrote,
        core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
      rfl

end JsonProtoSpec.Runtime
