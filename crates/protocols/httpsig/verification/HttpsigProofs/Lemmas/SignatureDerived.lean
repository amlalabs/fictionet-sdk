module

public import HttpsigProofs.Lemmas.SignatureWrite
import all FictionetProtoHttpsig.Groups.signature_value_validate_derived_loop
import all FictionetProtoHttpsig.Groups.signature_value_write_component
import all FictionetProtoHttpsig.Groups.signature_value_write_derived
import all FictionetProtoHttpsig.Groups.signature_value_write_path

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

private theorem write_visible_octets (value out : Slice U8) (visible : VisibleDerivedValue value.val)
    (room : value.val.length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_derived value out = .ok (.Ok written, encoded) ∧
      written.val = value.val.length ∧ OutputAt out encoded 0 value.val := by
  obtain ⟨encoded, written, append, count, layout⟩ :=
    signature_append_refines out value 0#usize (by simpa)
  refine ⟨written, encoded, ?_, by simpa using count, by simpa using layout⟩
  simp [signature.value.write_derived, validate_derived_visible _ visible, try_ok, append]

/-- A request-derived component selects either the target request or the
    originating request of a response carrying the `req` parameter. -/
inductive RequestComponentTarget (context : signature.Context) (flags : U8)
    (request : signature.Request) : Prop where
  | target (message : context.message = .Request request) (unqualified : flags &&& signature.REQ = 0#u8)
  | originating (response : signature.Response) (message : context.message = .Response response)
      (qualified : flags &&& signature.REQ ≠ 0#u8) (stored : response.request = some request)

/-- The public component operation uses the selected request in either case. -/
theorem component_writes_from_request (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (scratch : signature.Scratch) (out : Slice U8) :
    signature.value.write_component input component context scratch out =
      signature.value.write_request identifier argument component.flags request context scratch out := by
  cases target with
  | target message unqualified =>
    simp [signature.value.write_component, readId, readArgument, message, lift, unqualified]
  | originating response message qualified stored =>
    have active : component.flags.val &&& signature.REQ.val ≠ 0 := by
      intro zero
      apply qualified
      apply UScalar.eq_imp
      simpa using zero
    simp [signature.value.write_component, readId, readArgument, message, lift, active, stored]


/-- The fields of the target message or the originating request. Response
    field names have a first byte other than the derived-component marker. -/
inductive FieldComponentTarget (context : signature.Context) (flags : U8)
    (identifier : Slice U8) : signature.Fields → Prop where
  | request (request : signature.Request)
      (target : RequestComponentTarget context flags request)
      (classified : signature.derived identifier = .ok .Field) :
      FieldComponentTarget context flags identifier request.fields
  | response (response : signature.Response)
      (message : context.message = .Response response)
      (unqualified : flags &&& signature.REQ = 0#u8)
      (first : U8) (readFirst : Slice.index_usize identifier 0#usize = .ok first)
      (ordinary : first ≠ 64#u8) :
      FieldComponentTarget context flags identifier response.fields

theorem component_writes_from_fields (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (fields : signature.Fields) (identifier argument : Slice U8)
    (target : FieldComponentTarget context component.flags identifier fields)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (scratch : signature.Scratch) (out : Slice U8) :
    signature.value.write_component input component context scratch out =
      signature.value.write_field identifier argument component.flags fields context scratch out := by
  cases target with
  | request request target classified =>
    rw [component_writes_from_request input component context request target identifier argument
      readId readArgument scratch out]
    exact write_request_field identifier argument component.flags request context scratch out classified
  | response response message unqualified first readFirst ordinary =>
    have ordinaryByte : first.val ≠ 64 := by
      intro atSign
      apply ordinary
      apply UScalar.eq_imp
      simpa using atSign
    simp [signature.value.write_component, readId, readArgument, message, lift, unqualified,
      readFirst, ordinaryByte]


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
    (target : RequestComponentTarget context component.flags request)
    (identifier argument value : Slice U8) (derived : signature.Derived) (span : sf.Span)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok derived)
    (direct : DirectRequestValue request derived span)
    (readValue : sf.Span.of span context.bytes = .ok (.Ok value))
    (nonempty : value.val ≠ []) (visible : VisibleDerivedValue value.val)
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity value.val := by
  intro scratch out supplied room
  obtain ⟨written, encoded, emit, count, layout⟩ := write_visible_octets value out visible room
  have requestWrite : signature.value.write_request identifier argument component.flags request context scratch out =
      .ok (.Ok written, scratch, (fun s => s), encoded) :=
    write_request_direct identifier argument value component.flags request context scratch out encoded written
      derived span (by cases direct with | method => exact .inl ⟨rfl, rfl⟩ | uri => exact .inr (.inl ⟨rfl, rfl⟩) | target => exact .inr (.inr ⟨rfl, rfl⟩))
      classified readValue nonempty emit
  refine ⟨written, scratch, (fun s => s), encoded, ?_, count, layout, supplied⟩
  rw [component_writes_from_request input component context request target identifier argument
    readId readArgument scratch out, requestWrite]

/-- An empty target path contributes one slash. An encoded path contributes its
    original octets, including any percent escapes. -/
theorem request_path_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument path : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .Path)
    (readPath : sf.Span.of request.path context.bytes = .ok (.Ok path))
    (visible : VisibleDerivedValue path.val) (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity (if path.val = [] then [47#u8] else path.val) := by
  let slash := Array.to_slice (Array.make 1#usize [47#u8])
  have slashByte : slash.val = [47#u8] := by decide
  have slashVisible : VisibleDerivedValue slash.val := by
    simp [slashByte, VisibleDerivedValue]
  intro scratch out supplied room
  have liftRequest (written : Usize) (encoded : Slice U8)
      (emit : signature.value.write_path path out = .ok (.Ok written, encoded)) :
      signature.value.write_component input component context scratch out =
        .ok (.Ok written, scratch, (fun s => s), encoded) := by
    rw [component_writes_from_request input component context request target identifier argument
      readId readArgument scratch out]
    exact write_request_path identifier argument path component.flags request context scratch out encoded written
      classified readPath emit
  by_cases empty : path.val = []
  · rw [ite_eq_left empty] at room ⊢
    obtain ⟨written, encoded, run, count, layout⟩ :=
      write_visible_octets slash out slashVisible (by rwa [slashByte])
    rw [slashByte] at count layout
    refine ⟨written, scratch, (fun s => s), encoded, liftRequest _ _ ?_, count, layout, supplied⟩
    dsimp only [slash] at run
    simp [signature.value.write_path, empty, lift, run]
  · rw [ite_eq_right empty] at room ⊢
    obtain ⟨written, encoded, run, count, layout⟩ := write_visible_octets path out visible room
    refine ⟨written, scratch, (fun s => s), encoded, liftRequest _ _ ?_, count, layout, supplied⟩
    simp [signature.value.write_path, empty, run]

/-- A present query keeps its encoded octets after the question mark. An
    absent query contributes just the question mark. -/
theorem request_query_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument query : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .Query)
    (readQuery : sf.Span.of request.query context.bytes = .ok (.Ok query))
    (visible : VisibleDerivedValue query.val) (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity (63#u8 :: query.val) := by
  let mark := Array.to_slice (Array.make 1#usize [63#u8])
  have markByte : mark.val = [63#u8] := by decide
  intro scratch out supplied room
  simp only [List.length_cons] at room
  have initialRoom : (0#usize).val + mark.val.length ≤ out.val.length := by
    rw [markByte, List.length_singleton]
    simp
    omega
  obtain ⟨mid, pos, prefixRun, prefixPos, prefixLayout⟩ :=
    signature_append_refines out mark 0#usize initialRoom
  rw [markByte] at prefixPos prefixLayout
  have posVal : pos.val = 1 := by simpa using prefixPos
  have midRoom : pos.val + query.val.length ≤ mid.val.length := by
    rw [posVal, prefixLayout.1]
    simpa [Nat.add_comm] using room
  obtain ⟨⟨suffix, back⟩, opened, contents, _, restore⟩ := returns
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨pos⟩ mid (by simp; omega))
  change suffix.val = mid.val.drop pos.val at contents
  obtain ⟨written, encoded, run, count, layout⟩ :=
    write_visible_octets query suffix visible (by rw [contents, List.length_drop]; omega)
  obtain ⟨stop, add, stopVal⟩ :=
    returns (Usize.add_spec (x := pos) (y := written) (by
      have max := Slice.length_ineq mid
      omega))
  have emit := signature_suffix_output mid suffix encoded pos back query.val contents restore midRoom layout
  have output : OutputAt out (back encoded) 0 (63#u8 :: query.val) := by
    have left : OutputAt out mid 0 [63#u8] := by simpa using prefixLayout
    exact outputAt_prepend out mid (back encoded) 0 63#u8 query.val left (by simpa [posVal] using emit)
  have requestWrite : signature.value.write_request identifier argument component.flags request context scratch out =
      .ok (.Ok stop, scratch, (fun s => s), back encoded) :=
    write_request_query identifier argument query component.flags request context scratch out mid suffix encoded
      back pos written stop classified prefixRun readQuery opened run add
  refine ⟨stop, scratch, (fun s => s), back encoded, ?_, ?_, output, supplied⟩
  · rw [component_writes_from_request input component context request target identifier argument
      readId readArgument scratch out, requestWrite]
  · simp only [List.length_cons]
    omega

/-- The derived-value loop accepts exactly the octets in 0x20-0x7E. -/
private theorem validate_loop_exact (value : Slice U8) (work : Nat) :
    ∀ pos : Usize, value.val.length - pos.val = work → pos.val ≤ value.val.length →
      signature.value.validate_derived_loop value pos =
        .ok (if ∀ b ∈ value.val.drop pos.val, 32 ≤ b.val ∧ b.val ≤ 126 then .Ok () else .Err .Invalid) := by
  induction work with
  | zero =>
    intro pos remaining _
    have ended : ¬ pos < Slice.len value := by simp; omega
    have empty : value.val.drop pos.val = [] := by simp; omega
    rw [signature.value.validate_derived_loop.eq_1]
    simp [ended, empty]
  | succ work ih =>
    intro pos remaining _
    have bound : pos.val < value.val.length := by omega
    have within : pos < Slice.len value := by simpa using bound
    obtain ⟨byte, read, same⟩ := returns (Slice.index_usize_spec value pos bound)
    have split : value.val.drop pos.val = byte :: value.val.drop (pos.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, same]
    by_cases good : 32 ≤ byte.val ∧ byte.val ≤ 126
    · have max := Slice.length_ineq value
      obtain ⟨next, advance, step⟩ :=
        returns (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have nextPos : next.val = pos.val + 1 := step
      rw [signature.value.validate_derived_loop.eq_1, split]
      simp [within, read, good.1, good.2, advance, ih next (by omega) (by omega), nextPos]
    · have bad : ¬ ∀ b ∈ value.val.drop pos.val, 32 ≤ b.val ∧ b.val ≤ 126 :=
        fun all => good (all byte (by simp [split]))
      rw [signature.value.validate_derived_loop.eq_1]
      simp only [bad, ↓reduceIte]
      rcases not_and_or.mp good with low | high
      · simp [within, read, low]
      · simp [within, read, high]

open Classical in
/-- The translated derived-value validator accepts exactly visible ASCII
    with no leading or trailing space, and refuses everything else with
    `Invalid`. -/
theorem validate_derived_exact (value : Slice U8) :
    signature.value.validate_derived value =
      .ok (if VisibleDerivedValue value.val then .Ok () else .Err .Invalid) := by
  by_cases visible : VisibleDerivedValue value.val
  · simp only [visible, ↓reduceIte]
    exact validate_derived_visible value visible
  · simp only [visible, ↓reduceIte]
    have empty : value.val ≠ [] := by
      intro none
      apply visible
      simp [VisibleDerivedValue, none]
    have size : 0 < value.val.length := by
      cases h : value.val <;> simp_all
    obtain ⟨first, readFirst, firstEq⟩ := returns
      (Slice.index_usize_spec value 0#usize (by simpa using size))
    change first = value.val[0] at firstEq
    have head : value.val.head? = some first := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem size, ← firstEq]
    by_cases firstSpace : first = 32#u8
    · simp [signature.value.validate_derived, empty, readFirst, firstSpace]
    · obtain ⟨lastIndex, subtract, past⟩ := returns
        (Usize.sub_spec (x := Slice.len value) (y := 1#usize) (by simp; omega))
      have lastPos : lastIndex.val = value.val.length - 1 := by simpa using past.1
      have lastBound : lastIndex.val < value.val.length := by omega
      obtain ⟨last, readLast, lastEq⟩ := returns (Slice.index_usize_spec value lastIndex lastBound)
      have tail : value.val.getLast? = some last := by
        rw [List.getLast?_eq_getElem?, ← lastPos, List.getElem?_eq_getElem lastBound, ← lastEq]
      by_cases lastSpace : last = 32#u8
      · simp [signature.value.validate_derived, empty, readFirst, subtract, readLast, lastSpace]
      · have bad : ¬ ∀ b ∈ value.val, 32 ≤ b.val ∧ b.val ≤ 126 := by
          intro all
          apply visible
          refine ⟨all, ?_, ?_⟩
          · rw [head]; simpa using firstSpace
          · rw [tail]; simpa using lastSpace
        have scan : signature.value.validate_derived_loop value 0#usize = .ok (.Err .Invalid) := by
          rw [validate_loop_exact value value.val.length 0#usize (by simp) (by simp)]
          simp [bad]
        simp [signature.value.validate_derived, empty, readFirst, subtract, readLast, scan]

theorem component_writes_response_status (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (response : signature.Response) (message : context.message = .Response response)
    (identifier argument : Slice U8) (scratch : signature.Scratch) (out encoded : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (noRelated : component.flags &&& signature.REQ = 0#u8)
    (atSign : Slice.index_usize identifier 0#usize = .ok 64#u8)
    (isStatus : signature.equal identifier (Array.to_slice (Array.make 7#usize
      [64#u8, 115#u8, 116#u8, 97#u8, 116#u8, 117#u8, 115#u8])) = .ok true)
    (run : signature.value.write_status response.status out = .ok (.Ok 3#usize, encoded)) :
    signature.value.write_component input component context scratch out =
      .ok (.Ok 3#usize, scratch, (fun s => s), encoded) := by
  simp [signature.value.write_component, readId, readArgument, message, lift, noRelated, atSign,
    isStatus, run]

end HttpsigInterface
