module

public import HttpsigProofs.Lemmas.SignatureWrite
public import HttpsigProofs.Lemmas.MemberWrite
import all HttpsigProofs.Lemmas.ParameterWrite

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

/-- The Structured Fields member serializer supplies the translated writer
    contracts for component identifiers and the signature-parameters value. -/
theorem signature_node_serializes_member (input : Slice U8) (nodes : Slice sf.Node)
    (used index origin : Usize) (node : sf.Node) (member : StructuredFields.Member) (wire : List U8)
    (read : nodes.val[index.val]? = some node)
    (model : MemberNodeRepresents input used nodes origin node member)
    (encoded : StructuredFields.serializeMember member = some (wire.map charOf)) :
    SignatureNodeWrites input nodes index wire := by
  intro out room
  have nodeRead := serialize_node_at nodes index node read
  obtain ⟨stop, after, octets, run, cursor, chars, layout⟩ :=
    emit_member_refines input used nodes origin node member (wire.map charOf) model encoded
      ⟨0#usize⟩ out (by simpa)
  have byteEq : octets = wire := (List.map_inj_right (fun _ _ eq => byte_char_injective eq)).mp chars
  subst octets
  have write : sf.serialize.write_node input nodes index out = .ok (.Ok stop.at, after) := by
    cases member with
    | item item =>
      obtain ⟨bare, _, _, kind, _, _, _⟩ := model
      exact write_node_ok_member input nodes index out after node stop nodeRead (.inl ⟨bare, kind⟩) run
    | inner items params =>
      obtain ⟨_, _, _, kind, _⟩ := model
      exact write_node_ok_member input nodes index out after node stop nodeRead (.inr kind) run
  exact ⟨stop.at, after, write, by simpa using cursor, layout⟩

private def lineChars (line : List U8 × List U8) : List Char :=
  line.1.map charOf ++ [':', ' '] ++ line.2.map charOf

private theorem wire_intercalates (parameters : List U8) (lines : List (List U8 × List U8)) :
    (signatureWire parameters lines).map charOf =
      ['\n'].intercalate (lines.map lineChars ++
        ["\"@signature-params\": ".toList ++ parameters.map charOf]) := by
  have paramPrefix : signatureParamsPrefix.val.map charOf = "\"@signature-params\": ".toList := by decide
  have separator : signatureLineSeparator.val.map charOf = [':', ' '] := by decide
  have lf : signatureLineFeed.val.map charOf = ['\n'] := by decide
  induction lines with
  | nil => simp [signatureWire, paramPrefix]
  | cons line lines ih =>
    obtain ⟨identifier, value⟩ := line
    have nonempty : lines.map lineChars ++ ["\"@signature-params\": ".toList ++ parameters.map charOf] ≠ [] := by simp
    rw [signatureWire, List.map_cons, List.cons_append, List.intercalate_cons_of_ne_nil nonempty]
    simp only [List.map_append, separator, lf, ih, lineChars, List.append_assoc]

private theorem rendered_lines (components : List SignatureBase.Component) (values : List String)
    (lines : List (List U8 × List U8))
    (models : lines.map (fun (id, value) => (id.map charOf, value.map charOf)) =
      components.zipWith (fun c v => ((SignatureBase.renderComponent c).toList, v.toList)) values) :
    lines.map lineChars = components.zipWith (fun c v => (SignatureBase.renderComponent c ++ ": " ++ v).toList) values := by
  induction components generalizing values lines with
  | nil => simp at models; simp [models]
  | cons c components ih =>
    cases values with
    | nil => simp at models; simp [models]
    | cons v values =>
      cases lines with
      | nil => simp at models
      | cons line lines =>
        obtain ⟨id, value⟩ := line
        simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq, Prod.mk.injEq] at models
        obtain ⟨⟨idEq, valueEq⟩, tail⟩ := models
        simp [lineChars, idEq, valueEq, ih values lines tail, String.toList_append]

private theorem base_chars (fields : SignatureBase.StructuredFields) (context : SignatureBase.Context)
    (input : SignatureBase.Input) (values : List String) (base : String)
    (projected : SignatureBase.project fields context input = .ok values)
    (resolved : SignatureBase.signatureBase fields context input = .ok base) :
    base.toList = ['\n'].intercalate (SignatureBase.lines input values) := by
  unfold SignatureBase.signatureBase at resolved
  rw [projected] at resolved
  cases validation : SignatureBase.validateInput input with
  | error e => rw [validation] at resolved; contradiction
  | ok _ =>
    rw [validation] at resolved
    change (if (SignatureBase.lines input values).all (fun line =>
        line.all (fun c => c.toNat < 128 && c != '\n')) then
      Except.ok (String.ofList (['\n'].intercalate (SignatureBase.lines input values)))
      else Except.error SignatureBase.Error.invalidValue) = .ok base at resolved
    split at resolved
    · rw [← Except.ok.inj resolved, String.toList_ofList]
    · contradiction

/-- The serialized metadata and covered identifier/value operations agree with
    a successful RFC projection. The scratch capacity for those operations is
    part of their own contracts. -/
structure CanonicalSignatureWrites (input : signature.SignatureInput) (root : sf.Node)
    (context : signature.Context) (specInput : SignatureBase.Input) (values : List String) where
  capacity : SignatureScratchCapacity
  parameters : List U8
  lines : List (List U8 × List U8)
  metadata : SignatureNodeWrites input.input input.nodes input.index parameters
  covered : SignatureLineWrites input.input input.nodes context capacity root.children lines
  parametersMatch : parameters.map charOf = (SignatureBase.parameterLineValue specInput).toList
  linesMatch : lines.map (fun (id, value) => (id.map charOf, value.map charOf)) =
    specInput.components.zipWith (fun c v => ((SignatureBase.renderComponent c).toList, v.toList)) values

/-- The translated writer agrees on the complete base once its ordered
    component operations agree with the RFC resolution. -/
theorem signature_input_canonical_write (input : signature.SignatureInput) (root : sf.Node)
    (read : Slice.index_usize input.nodes input.index = .ok root)
    (context : signature.Context) (specFields : SignatureBase.StructuredFields)
    (specContext : SignatureBase.Context) (specInput : SignatureBase.Input)
    (values : List String) (base : String)
    (projected : SignatureBase.project specFields specContext specInput = .ok values)
    (resolved : SignatureBase.signatureBase specFields specContext specInput = .ok base)
    (writes : CanonicalSignatureWrites input root context specInput values)
    (scratch : Slice U8) (scratchNodes : Slice sf.Node) (out : Slice U8)
    (supplied : writes.capacity.fits ⟨scratch, scratchNodes⟩)
    (room : base.toList.length ≤ out.val.length) :
    ∃ written bytes nodes final,
      signature.SignatureInput.write_base input context scratch scratchNodes out =
        .ok (.Ok written, bytes, nodes, final) ∧
      ((final.val.take written.val).map charOf) = base.toList := by
  have chars : (signatureWire writes.parameters writes.lines).map charOf = base.toList := by
    rw [wire_intercalates, base_chars specFields specContext specInput values base projected resolved]
    rw [rendered_lines _ _ _ writes.linesMatch, writes.parametersMatch]
    simp [SignatureBase.lines, String.toList_append]
  have byteLength := congrArg List.length chars
  simp only [List.length_map] at byteLength
  obtain ⟨written, bytes, nodes, final, run, n, layout⟩ :=
    signature_input_write_refines input root read context writes.capacity writes.parameters writes.lines writes.metadata writes.covered
      scratch scratchNodes out supplied (by omega)
  refine ⟨written, bytes, nodes, final, run, ?_⟩
  rwa [outputAt_zero _ _ _ layout, n, List.take_left]

/-- Different canonical values at a covered position give different written
    byte prefixes through the translated public entry point. -/
theorem translated_covered_value_changes_base (input : signature.SignatureInput) (root : sf.Node)
    (read : Slice.index_usize input.nodes input.index = .ok root)
    (left right : signature.Context) (specFields : SignatureBase.StructuredFields)
    (specLeft specRight : SignatureBase.Context) (specInput : SignatureBase.Input)
    (leftValues rightValues : List String) (leftBase rightBase : String) (index : Nat)
    (leftProjected : SignatureBase.project specFields specLeft specInput = .ok leftValues)
    (rightProjected : SignatureBase.project specFields specRight specInput = .ok rightValues)
    (leftResolved : SignatureBase.signatureBase specFields specLeft specInput = .ok leftBase)
    (rightResolved : SignatureBase.signatureBase specFields specRight specInput = .ok rightBase)
    (leftWrites : CanonicalSignatureWrites input root left specInput leftValues)
    (rightWrites : CanonicalSignatureWrites input root right specInput rightValues)
    (changed : leftValues[index]? ≠ rightValues[index]?)
    (scratch : Slice U8) (scratchNodes : Slice sf.Node) (out : Slice U8)
    (leftScratch : leftWrites.capacity.fits ⟨scratch, scratchNodes⟩)
    (rightScratch : rightWrites.capacity.fits ⟨scratch, scratchNodes⟩)
    (leftRoom : leftBase.toList.length ≤ out.val.length) (rightRoom : rightBase.toList.length ≤ out.val.length) :
    ∃ lsize lbytes lnodes lout rsize rbytes rnodes rout,
      signature.SignatureInput.write_base input left scratch scratchNodes out = .ok (.Ok lsize, lbytes, lnodes, lout) ∧
      signature.SignatureInput.write_base input right scratch scratchNodes out = .ok (.Ok rsize, rbytes, rnodes, rout) ∧
      lout.val.take lsize.val ≠ rout.val.take rsize.val := by
  have distinct := SignatureBase.covered_value_changes_base specFields specLeft specRight specInput
    leftValues rightValues leftBase rightBase index leftProjected rightProjected leftResolved rightResolved changed
  obtain ⟨lSize, lBytes, lNodes, lOut, leftRun, leftChars⟩ :=
    signature_input_canonical_write input root read left specFields specLeft specInput leftValues leftBase
      leftProjected leftResolved leftWrites scratch scratchNodes out leftScratch leftRoom
  obtain ⟨rSize, rBytes, rNodes, rOut, rightRun, rightChars⟩ :=
    signature_input_canonical_write input root read right specFields specRight specInput rightValues rightBase
      rightProjected rightResolved rightWrites scratch scratchNodes out rightScratch rightRoom
  refine ⟨lSize, lBytes, lNodes, lOut, rSize, rBytes, rNodes, rOut, leftRun, rightRun, ?_⟩
  intro equal
  apply distinct
  apply String.toList_injective
  rw [← leftChars, ← rightChars, equal]

end HttpsigInterface
