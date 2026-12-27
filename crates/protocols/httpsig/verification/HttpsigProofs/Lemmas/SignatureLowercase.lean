module

public import HttpsigProofs.Lemmas.SignatureDerived
public import HttpsigProofs.Lemmas.Lexical
import all FictionetProtoHttpsig.Groups.signature_value_lower
import all FictionetProtoHttpsig.Groups.signature_value_write_lowercase_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def lowercaseOctet (byte : U8) : U8 :=
  if inRange : 65 ≤ byte.val ∧ byte.val ≤ 90 then
    U8.ofNatCore (byte.val + 32) (by change byte.val + 32 < 256; omega)
  else byte

theorem lower_octet_refines (byte : U8) : signature.value.lower byte = .ok (lowercaseOctet byte) := by
  by_cases low : 65 ≤ byte.val
  · by_cases high : byte.val ≤ 90
    · have valid : 65 ≤ byte.val ∧ byte.val ≤ 90 := ⟨low, high⟩
      obtain ⟨lowered, run, value⟩ :=
        returns (U8.add_spec (x := byte) (y := 32#u8) (by scalar_tac))
      have same : lowered = U8.ofNatCore (byte.val + 32) (by change byte.val + 32 < 256; omega) := by
        apply UScalar.eq_imp
        simpa using value
      simp [signature.value.lower, lowercaseOctet, valid, run, same]
    · simp [signature.value.lower, lowercaseOctet, low, high]
  · simp [signature.value.lower, lowercaseOctet, low]

theorem lower_octet_chars (byte : U8) :
    charOf (lowercaseOctet byte) = StructuredFields.lowerASCII (charOf byte) := by
  let octet (i : Fin 256) := U8.ofNatCore i.val i.isLt
  let check (i : Fin 256) :=
    charOf (lowercaseOctet (octet i)) = StructuredFields.lowerASCII (charOf (octet i))
  have tested : ∀ i, check i := by decide +kernel
  have same : octet ⟨byte.val, by scalar_tac⟩ = byte := by
    apply UScalar.eq_imp
    rfl
  simpa only [check, same] using tested ⟨byte.val, by scalar_tac⟩

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem lowercase_loop_refines (value : Slice U8) (work : Nat) :
    ∀ (out : Slice U8) (pos : Usize), value.val.length ≤ out.val.length →
      pos.val ≤ value.val.length → value.val.length - pos.val = work →
      ∃ encoded stop, signature.value.write_lowercase_loop value out pos = .ok (encoded, stop) ∧
        stop.val = value.val.length ∧
        OutputAt out encoded pos.val ((value.val.drop pos.val).map lowercaseOctet) := by
  induction work with
  | zero =>
    intro out pos _ valid remaining
    have ended : pos.val = value.val.length := by omega
    have stop : ¬ pos < Slice.len value := by simp [ended]
    refine ⟨out, pos, by rw [signature.value.write_lowercase_loop.eq_1]; simp [stop], ended, ?_⟩
    simpa [ended] using outputAt_empty out pos.val
  | succ work ih =>
    intro out pos room valid remaining
    have bound : pos.val < value.val.length := by omega
    have within : pos < Slice.len value := by simpa using bound
    obtain ⟨byte, read, valueEq⟩ := returns (Slice.index_usize_spec value pos bound)
    have outBound : pos.val < out.val.length := by omega
    let lowered := lowercaseOctet byte
    obtain ⟨written, update, stored⟩ := returns (Slice.update_spec out pos lowered outBound)
    have changed : written.val = out.val.set pos.val lowered := by simp [stored]
    have sameLength : written.val.length = out.val.length := by simp [changed]
    have max := Slice.length_ineq value
    obtain ⟨next, advance, nextEq⟩ := returns
      (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have step : next.val = pos.val + 1 := nextEq
    obtain ⟨encoded, stop, run, count, write⟩ :=
      ih written next (by rwa [sameLength]) (by omega) (by omega)
    have first : OutputAt out written pos.val [lowered] := by
      refine ⟨sameLength, ?_⟩
      intro j
      rw [changed]
      by_cases here : j = pos.val
      · subst j
        simp [List.getElem?_set_self outBound]
      · have outside : ¬ (pos.val ≤ j ∧ j < pos.val + [lowered].length) := by simp; omega
        rw [ite_eq_right outside, List.getElem?_set_ne (Ne.symm here)]
    have split : value.val.drop pos.val = byte :: value.val.drop next.val := by
      rw [step, List.drop_eq_getElem_cons bound, valueEq]
    refine ⟨encoded, stop, ?_, count, ?_⟩
    · rw [signature.value.write_lowercase_loop.eq_1]
      dsimp only [lowered] at update
      simp [within, read, lower_octet_refines, update, advance, run]
    · rw [split, List.map_cons]
      simpa only [lowered] using outputAt_prepend out written encoded pos.val lowered _ first (step ▸ write)

/-- The translated lowercase writer emits the ASCII-lowercased value and
    preserves the caller's output after it. -/
theorem write_lowercase_refines (value out : Slice U8) (nonempty : value.val ≠ [])
    (visible : VisibleDerivedValue value.val) (room : value.val.length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_lowercase value out = .ok (.Ok written, encoded) ∧
      written.val = value.val.length ∧ OutputAt out encoded 0 (value.val.map lowercaseOctet) := by
  obtain ⟨encoded, stop, run, count, write⟩ :=
    lowercase_loop_refines value value.val.length out 0#usize room (by simp) (by simp)
  refine ⟨stop, encoded, ?_, count, by simpa using write⟩
  simp [signature.value.write_lowercase, nonempty, validate_derived_visible _ visible, try_ok,
    show ¬ out.val.length < value.val.length by omega, run]

/-- The scheme component uses the lowercase form of the HTTP-parsed span. -/
theorem request_scheme_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument scheme : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .Scheme)
    (readScheme : sf.Span.of request.scheme context.bytes = .ok (.Ok scheme))
    (nonempty : scheme.val ≠ []) (visible : VisibleDerivedValue scheme.val)
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity (scheme.val.map lowercaseOctet) := by
  intro scratch out supplied room
  obtain ⟨written, encoded, run, count, write⟩ :=
    write_lowercase_refines scheme out nonempty visible (by simpa using room)
  refine ⟨written, scratch, (fun s => s), encoded, ?_, by simpa using count, write, supplied⟩
  rw [component_writes_from_request input component context request target identifier argument readId readArgument scratch out]
  exact write_request_scheme identifier argument scheme component.flags request context scratch out encoded
    written classified readScheme run

private theorem branch_error (error : signature.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := Unit) (.Err error) =
      .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Unit) error)
  exact run

private theorem residual_error (error : signature.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Std.Usize (core.convert.FromSame signature.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Std.Usize (core.convert.FromSame signature.Error) error error rfl)
  exact run

theorem write_lowercase_empty (value out : Slice U8) (empty : value.val = []) :
    signature.value.write_lowercase value out = .ok (.Err .Missing, out) := by
  simp [signature.value.write_lowercase, empty]

theorem write_lowercase_invalid (value out : Slice U8) (nonempty : value.val ≠ [])
    (invalid : ¬ VisibleDerivedValue value.val) :
    signature.value.write_lowercase value out = .ok (.Err .Invalid, out) := by
  simp [signature.value.write_lowercase, nonempty, validate_derived_exact, invalid,
    branch_error, residual_error]

theorem write_lowercase_short (value out : Slice U8) (nonempty : value.val ≠ [])
    (visible : VisibleDerivedValue value.val) (short : out.val.length < value.val.length) :
    signature.value.write_lowercase value out = .ok (.Err .Capacity, out) := by
  simp [signature.value.write_lowercase, nonempty, validate_derived_visible value visible, try_ok, short]

end HttpsigInterface
