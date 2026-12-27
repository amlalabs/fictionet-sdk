module

public import HttpsigProofs.Lemmas.BareWrite
public import HttpsigProofs.Lemmas.ParameterArena
public import FictionetProtoHttpsig.Groups.sf_serialize_node_at
public import FictionetProtoHttpsig.Groups.sf_serialize_emit_params_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_param_value
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_params_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_node_at

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

abbrev EmitResult := Result (core.result.Result Unit sf.Error × sf.payload.Writer × Slice U8)

def emitThen (first : EmitResult) (next : sf.payload.Writer → Slice U8 → EmitResult) : EmitResult := do
  let (result, writer, out) ← first
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | .Continue _ => next writer out
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame sf.Error) residual
    .ok (error, writer, out)

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

theorem emits_append (writer : sf.payload.Writer) (out : Slice U8) (first rest : List Char)
    (run : EmitResult) (next : sf.payload.Writer → Slice U8 → EmitResult)
    (room : writer.at.val + (first ++ rest).length ≤ out.val.length)
    (emitted : Emits writer out first run)
    (takesRest : ∀ (start : sf.payload.Writer) (middle : Slice U8),
      start.at.val + rest.length ≤ middle.val.length → Emits start middle rest (next start middle)) :
    Emits writer out (first ++ rest) (emitThen run next) := by
  obtain ⟨start, middle, bytes, firstRun, cursor, chars, layout⟩ := emitted
  have firstLength := congrArg List.length chars
  simp only [List.length_map] at firstLength
  have roomRest : start.at.val + rest.length ≤ middle.val.length := by
    rw [cursor, layout.1, firstLength]
    simpa only [List.length_append, Nat.add_assoc] using room
  obtain ⟨stop, encoded, suffix, nextRun, stopAt, restChars, restLayout⟩ :=
    takesRest start middle roomRest
  refine ⟨stop, encoded, bytes ++ suffix, ?_, ?_, ?_, outputAt_append layout (cursor ▸ restLayout)⟩
  · simp [emitThen, firstRun, branch_ok, nextRun]
  · simp only [List.length_append]
    omega
  · simp only [List.map_append, chars, restChars]

theorem emits_octet (writer : sf.payload.Writer) (out : Slice U8) (byte : U8)
    (room : writer.at.val < out.val.length) :
    Emits writer out [charOf byte] (writer.push out byte) := by
  obtain ⟨stop, encoded, run, cursor, layout⟩ := push_output writer out byte room
  exact ⟨stop, encoded, [byte], run, cursor, rfl, layout⟩

theorem emits_empty (writer : sf.payload.Writer) (out : Slice U8) :
    Emits writer out [] (.ok (.Ok (), writer, out)) :=
  ⟨writer, out, [], rfl, by simp, rfl, outputAt_empty _ _⟩

theorem serialize_node_at (nodes : Slice sf.Node) (index : Usize) (node : sf.Node)
    (read : nodes.val[index.val]? = some node) :
    sf.serialize.node_at nodes index = .ok (.Ok node) := by
  have beforeEnd : index.val < nodes.val.length := (List.getElem?_eq_some_iff.mp read).choose
  have inside : ¬ index ≥ Slice.len nodes := by
    simpa using (not_le_of_gt beforeEnd)
  simp [sf.serialize.node_at, inside, Slice.index_usize, read]

/-- Select and validate a key span once. A successful canonical Key write
    subsequently copies those exact octets at the caller's output cursor. -/
theorem key_span_write (input : Slice U8) (span : sf.Span) (key wire : List Char)
    (valid : KeySpanValid input span) (chars : parameterKeyChars input span = key)
    (serialized : StructuredFields.serializeKey key = some wire) :
    ∃ source, sf.Span.of span input = .ok (.Ok source) ∧
      ∀ (writer : sf.payload.Writer) (out : Slice U8), writer.at.val + wire.length ≤ out.val.length →
        Emits writer out wire (sf.serialize.emit_key writer out source) := by
  have bounds := span_bounds span input
  unfold KeySpanValid at valid
  rw [ite_eq_left valid] at bounds
  obtain ⟨source, sliced, body, _⟩ := bounds
  have selected : source.val.map charOf = key := by
    rw [body]
    exact chars
  have same : key = wire := by
    cases key with
    | nil => simp [StructuredFields.serializeKey] at serialized
    | cons c rest =>
      simp only [StructuredFields.serializeKey] at serialized
      split at serialized
      · exact Option.some.inj serialized
      · contradiction
  have canonical := selected.trans same
  have length := congrArg List.length canonical
  simp only [List.length_map] at length
  refine ⟨source, sliced, ?_⟩
  intro writer out room
  have emit := key_writer_refines writer out source
  rw [selected, serialized] at emit
  have copy := copy_capacity writer out source (by omega)
  rw [ite_eq_left (by omega)] at copy
  obtain ⟨stop, encoded, run, cursor, _, len, layout⟩ := copy
  exact ⟨stop, encoded, source.val, emit.trans run, cursor, canonical, len, layout⟩

private def parameterValueWire (value : StructuredFields.Bare) : Option (List Char) :=
  if value = .boolean true then some [] else (StructuredFields.serializeBare value).map ('=' :: ·)

private theorem serialize_parameter_parts (entry : StructuredFields.Key × StructuredFields.Bare)
    (wire : List Char) (serialized : StructuredFields.serializeParameter entry = some wire) :
    ∃ key value, StructuredFields.serializeKey entry.1 = some key ∧
      parameterValueWire entry.2 = some value ∧ wire = ';' :: key ++ value := by
  unfold StructuredFields.serializeParameter at serialized
  obtain ⟨key, keyRun, body⟩ := Option.bind_eq_some_iff.mp serialized
  by_cases implicitTrue : entry.2 = .boolean true
  · rw [implicitTrue] at body
    refine ⟨key, [], keyRun, by simp [parameterValueWire, implicitTrue], ?_⟩
    simpa only [List.append_nil] using (Option.some.inj body).symm
  · have read : (do
        let value ← StructuredFields.serializeBare entry.2
        some (';' :: key ++ '=' :: value)) = some wire := by
      cases valueEq : entry.2 <;> try exact (by simpa only [valueEq] using body)
      case boolean value =>
        cases value
        · simpa only [valueEq] using body
        · exact (implicitTrue valueEq).elim
    obtain ⟨value, valueRun, shape⟩ := Option.bind_eq_some_iff.mp read
    exact ⟨key, '=' :: value, keyRun, by simp [parameterValueWire, implicitTrue, valueRun],
      (Option.some.inj shape).symm⟩

private theorem bare_true_iff (input : Slice U8) (bare : sf.Bare) (value : StructuredFields.Bare)
    (represented : BareRepresents input bare value) :
    bare = .Boolean .True ↔ value = .boolean true := by
  constructor
  · rintro rfl
    cases value <;> try exact False.elim represented
    case boolean value =>
      cases value
      · exact False.elim represented
      · rfl
  · rintro rfl
    cases bare <;> try exact False.elim represented
    case Boolean truth =>
      cases truth
      · exact False.elim represented
      · rfl

private theorem emit_parameter_value (input out : Slice U8) (writer : sf.payload.Writer) (bare : sf.Bare)
    (value : StructuredFields.Bare) (wire : List Char) (represented : BareRepresents input bare value)
    (serialized : parameterValueWire value = some wire) (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_param_value input writer out bare) := by
  have agree := bare_true_iff input bare value represented
  by_cases implicitTrue : value = .boolean true
  · have actual := agree.mpr implicitTrue
    subst bare
    have empty : wire = [] := by simpa [parameterValueWire, implicitTrue] using serialized.symm
    subst wire
    exact emits_empty writer out
  · have wroteValue : (StructuredFields.serializeBare value).map ('=' :: ·) = some wire := by
      simpa only [parameterValueWire, ite_eq_right implicitTrue] using serialized
    obtain ⟨bareWire, bareEncoded, rfl⟩ := Option.map_eq_some_iff.mp wroteValue
    have explicit : bare ≠ .Boolean .True := fun h => implicitTrue (agree.mp h)
    have run : sf.serialize.emit_param_value input writer out bare =
      emitThen (writer.push out 61#u8) (fun after encoded => sf.serialize.emit_bare input after encoded bare) := by
      cases bare <;> try rfl
      case Boolean truth =>
        cases truth
        · rfl
        · exact (explicit rfl).elim
    rw [run]
    have first : Emits writer out ['='] (writer.push out 61#u8) :=
      emits_octet writer out 61#u8 (by simp only [List.length_cons] at room; omega)
    exact emits_append writer out ['='] bareWire _ _ room first fun start middle fits =>
      emit_bare_refines input middle start bare value bareWire represented bareEncoded fits

private theorem emit_parameters_loop (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (walk : ParameterArenaChain (BareRepresents input) input used nodes first last indices entries)
    (left : Usize) (enough : indices.length ≤ left.val)
    (writer : sf.payload.Writer) (out : Slice U8) (parts : List (List Char))
    (serialized : entries.mapM StructuredFields.serializeParameter = some parts)
    (room : writer.at.val + parts.flatten.length ≤ out.val.length) :
    Emits writer out parts.flatten (sf.serialize.emit_params_loop input nodes writer out first left) := by
  induction walk generalizing left writer out parts with
  | empty =>
    have empty : parts = [] := by simpa using serialized.symm
    subst parts
    rw [sf.serialize.emit_params_loop]
    simpa using emits_empty writer out
  | entry index node last indices entry entries live bound distinct read represents more ih =>
    simp only [List.mapM_cons] at serialized
    obtain ⟨head, serialHead, body⟩ := Option.bind_eq_some_iff.mp serialized
    obtain ⟨tail, serialTail, shape⟩ := Option.bind_eq_some_iff.mp body
    have partEq : head :: tail = parts := Option.some.inj shape
    subst parts
    obtain ⟨key, value, serialKey, serialValue, headEq⟩ := serialize_parameter_parts entry head serialHead
    obtain ⟨valid, keyEq, bare, item, wireValue⟩ := represents
    obtain ⟨source, spanRun, writesKey⟩ := key_span_write input node.key entry.1 key valid keyEq serialKey
    have nodeRun := serialize_node_at nodes index node read
    have positive : 1 ≤ left.val := by simp at enough; omega
    have nonzero : left ≠ 0#usize := by
      intro zero
      simp [zero] at positive
    obtain ⟨remaining, decremented, leftVal⟩ :=
      returns (Usize.sub_spec (x := left) (y := 1#usize) (by simpa))
    have count : remaining.val = left.val - 1 := leftVal.1
    have fewer : indices.length ≤ remaining.val := by simp only [List.length_cons] at enough; omega
    have liveValue : index.val ≠ sf.NONE.val := fun equal => live (UScalar.eq_imp _ _ equal)
    have run : sf.serialize.emit_params_loop input nodes writer out index left =
      emitThen (writer.push out 59#u8) (fun next withSemi =>
        emitThen (sf.serialize.emit_key next withSemi source) (fun afterKey keyed =>
          emitThen (sf.serialize.emit_param_value input afterKey keyed bare) (fun afterValue valued =>
            sf.serialize.emit_params_loop input nodes afterValue valued node.next remaining))) := by
      rw [sf.serialize.emit_params_loop]
      simp [liveValue, nonzero, decremented, nodeRun, branch_ok, item, spanRun, emitThen]
      rfl
    have shape : (head :: tail).flatten = [';'] ++ (key ++ (value ++ tail.flatten)) := by
      simp [headEq, List.append_assoc]
    rw [run, shape]
    rw [shape] at room
    apply emits_append _ _ _ _ _ _ room
    · exact emits_octet writer out 59#u8 (by simp only [List.length_append, List.length_singleton] at room; omega)
    · intro next withSemi fits
      apply emits_append _ _ _ _ _ _ fits
      · apply writesKey
        simp only [List.length_append] at fits
        omega
      · intro afterKey keyed enough
        apply emits_append _ _ _ _ _ _ enough
        · apply emit_parameter_value input keyed afterKey bare entry.2 value wireValue serialValue
          simp only [List.length_append] at enough
          omega
        · intro afterValue valued capacity
          exact ih remaining fewer afterValue valued tail serialTail capacity

/-- The translated Parameter writer follows the finite arena chain and the
    RFC serialization order. True values omit the equals sign and value. -/
theorem emit_parameters_refines (input : Slice U8) (writer : sf.payload.Writer) (out : Slice U8)
    (used : Usize) (nodes : Slice sf.Node) (floor : Nat) (saved : List sf.Node)
    (chain : sf.Chain) (entries : StructuredFields.Parameters) (wire : List Char)
    (model : ConcreteParameterArena (BareRepresents input) input floor saved used nodes chain entries)
    (encoded : StructuredFields.serializeParameters entries = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_params input nodes writer out chain.first) := by
  obtain ⟨_, _, indices, walk, _⟩ := model
  obtain ⟨componentChain, _⟩ := ordered_components walk (fun _ _ rep => rep.1)
  have fits := component_chain_bound componentChain
  unfold StructuredFields.serializeParameters at encoded
  split at encoded
  · obtain ⟨parts, encodedParts, rfl⟩ := Option.map_eq_some_iff.mp encoded
    exact emit_parameters_loop input used nodes walk (Slice.len nodes) (by simpa using fits)
      writer out parts encodedParts room
  · contradiction

theorem emit_params_eq (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) :
    sf.serialize.emit_params input nodes w o index =
      sf.serialize.emit_params_loop input nodes w o index (Slice.len nodes) := by
  rw [sf.serialize.emit_params]

theorem emit_params_loop_none (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (left : Usize) :
    sf.serialize.emit_params_loop input nodes w o sf.NONE left = .ok (.Ok (), w, o) := by
  rw [sf.serialize.emit_params_loop]
  simp

theorem emit_params_loop_zero (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) (live : index ≠ sf.NONE) :
    sf.serialize.emit_params_loop input nodes w o index 0#usize = .ok (.Err .Syntax, w, o) := by
  have ne : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
  rw [sf.serialize.emit_params_loop]
  simp [ne]

theorem emit_params_loop_step (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index left rest : Usize)
    (live : index ≠ sf.NONE) (nz : left ≠ 0#usize) (dec : left - 1#usize = Result.ok rest) :
    sf.serialize.emit_params_loop input nodes w o index left = (do
      let found ← sf.serialize.node_at nodes index
      let branch ← core.result.Result.Insts.CoreOpsTry.branch found
      match branch with
      | .Continue node =>
        match node.value with
        | .Item bare =>
          emitThen (w.push o 59#u8) (fun w o =>
            do
              let read ← sf.Span.of node.key input
              let branch ← core.result.Result.Insts.CoreOpsTry.branch read
              match branch with
              | .Continue source =>
                emitThen (sf.serialize.emit_key w o source) (fun w o =>
                  emitThen (sf.serialize.emit_param_value input w o bare) (fun w o =>
                    sf.serialize.emit_params_loop input nodes w o node.next rest))
              | .Break residual =>
                let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame sf.Error) residual
                .ok (error, w, o))
        | _ => .ok (.Err .Syntax, w, o)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame sf.Error) residual
        .ok (error, w, o)) := by
  have test : (index != sf.NONE) = true := by simpa using live
  rw [sf.serialize.emit_params_loop]
  simp only [test, ↓reduceIte, nz, dec, bind_ok]
  congr 1; funext found; congr 1; funext branch
  cases branch with
  | Break => rfl
  | Continue node =>
    dsimp only
    rcases node with ⟨value, key, children, params, next⟩
    dsimp only
    cases value with
    | Item bare => simp only [emitThen]; rfl
    | _ => rfl

end HttpsigInterface
