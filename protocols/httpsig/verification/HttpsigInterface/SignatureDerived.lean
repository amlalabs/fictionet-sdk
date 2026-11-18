module

public import HttpsigInterface.SignatureWrite

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def VisibleDerivedValue (value : List U8) : Prop :=
  (∀ byte ∈ value, 32 ≤ byte.val ∧ byte.val ≤ 126) ∧
  value.head? ≠ some 32#u8 ∧ value.getLast? ≠ some 32#u8

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem validate_bytes (value : Slice U8) (visible : VisibleDerivedValue value.val)
    (work : Nat) (pos : Usize) (remaining : value.val.length - pos.val = work) :
    signature.value.validate_derived_loop value pos = .ok (.Ok ()) := by
  induction work generalizing pos with
  | zero =>
    have ended : ¬ pos < Slice.len value := by
      simp
      omega
    rw [signature.value.validate_derived_loop.eq_1]
    simp [ended]
  | succ work ih =>
    have bound : pos.val < value.val.length := by omega
    have within : pos < Slice.len value := by simpa using bound
    obtain ⟨byte, read, same⟩ := returns (Slice.index_usize_spec value pos bound)
    have good : 32 ≤ byte.val ∧ byte.val ≤ 126 := visible.1 byte (same ▸ List.getElem_mem bound)
    have max := Slice.length_ineq value
    obtain ⟨next, advance, step⟩ := returns (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have nextPos : next.val = pos.val + 1 := step
    rw [signature.value.validate_derived_loop.eq_1]
    simp [within, read, good.1, good.2, advance, ih next (by omega)]

/-- Visible ASCII with no edge whitespace passes the translated derived-value
    validator, including the empty value permitted for a query parameter. -/
theorem validate_derived_visible (value : Slice U8) (visible : VisibleDerivedValue value.val) :
    signature.value.validate_derived value = .ok (.Ok ()) := by
  have scan := validate_bytes value visible value.val.length 0#usize (by simp)
  by_cases empty : value.val = []
  · simp [signature.value.validate_derived, empty]
  · have size : 0 < value.val.length := by
      cases h : value.val <;> simp_all
    obtain ⟨first, readFirst, firstEq⟩ := returns
      (Slice.index_usize_spec value 0#usize (by simpa using size))
    change first = value.val[0] at firstEq
    have allowedFirst : first ≠ 32#u8 := by
      intro space
      apply visible.2.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem size, ← firstEq, space]
    obtain ⟨lastIndex, subtract, past⟩ := returns
      (Usize.sub_spec (x := Slice.len value) (y := 1#usize) (by simp; omega))
    have lastPos : lastIndex.val = value.val.length - 1 := by simpa using past.1
    have lastBound : lastIndex.val < value.val.length := by omega
    obtain ⟨last, readLast, lastEq⟩ := returns (Slice.index_usize_spec value lastIndex lastBound)
    have allowedLast : last ≠ 32#u8 := by
      intro space
      exact visible.2.2 (by rw [List.getLast?_eq_getElem?, ← lastPos, List.getElem?_eq_getElem lastBound,
        ← lastEq, space])
    simp [signature.value.validate_derived, empty, readFirst, allowedFirst, subtract, readLast, allowedLast, scan]

/-- These request-derived components copy their span verbatim after RFC
    validity checks. HTTP parsing supplies the span and its meaning. -/
inductive DirectRequestValue (request : signature.Request) : signature.Derived → sf.Span → Prop where
  | method : DirectRequestValue request .Method request.method
  | uri : DirectRequestValue request .Uri request.target_uri
  | target : DirectRequestValue request .Target request.request_target

/-- Exact translated output for direct request-derived values, with no scratch
    space consumed. The span's octets are the RFC method, URI, or request target
    supplied by the HTTP adapter. -/
theorem direct_request_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (message : context.message = .Request request)
    (identifier argument value : Slice U8) (derived : signature.Derived) (span : sf.Span)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (noRelated : component.flags &&& signature.REQ = 0#u8)
    (classified : signature.derived identifier = .ok derived)
    (direct : DirectRequestValue request derived span)
    (readValue : sf.Span.of span context.bytes = .ok (.Ok value))
    (nonempty : value.val ≠ []) (visible : VisibleDerivedValue value.val)
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity value.val := by
  intro scratch out supplied room
  obtain ⟨encoded, written, append, count, layout⟩ :=
    signature_append_refines out value 0#usize (by simpa)
  have emit : signature.value.write_derived value out = .ok (.Ok written, encoded) := by
    simp [signature.value.write_derived, validate_derived_visible _ visible, try_ok, append]
  have requestWrite : signature.value.write_request identifier argument component.flags request context scratch out =
      .ok (.Ok written, scratch, (fun s => s), encoded) := by
    cases direct <;>
      simp [signature.value.write_request, classified, readValue, try_ok, nonempty, emit]
  refine ⟨written, scratch, (fun s => s), encoded, ?_, by simpa using count, by simpa using layout, supplied⟩
  simp [signature.value.write_component, readId, readArgument, message, lift, noRelated, requestWrite]

end HttpsigInterface
