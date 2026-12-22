module

public import HttpsigProofs.Lemmas.SignatureDerived
public import HttpsigProofs.Lemmas.QueryParameter
import all HttpsigProofs.Lemmas.QueryParameter
import all SignatureBase.QueryUtf8
import all SignatureBase
import all FictionetProtoHttpsig.Groups.signature_value_write_request

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem formBytes_injective : Function.Injective queryFormBytes := by
  intro left right same
  have byteLists := congrArg (List.map queryByte) same
  simp only [queryFormBytes, List.map_map, Function.comp_def, query_byte_octet,
    List.map_id', SignatureBase.byte_array_to_list] at byteLists
  apply String.toByteArray_inj.mp
  exact ByteArray.ext (Array.toList_inj.mp byteLists)

private theorem model_query_values (wire : List U8) (query encodedName : String)
    (queryBytes : wire = queryFormBytes query) :
    queryParamValues wire (queryFormBytes encodedName) =
      ((SignatureBase.encodedFormPairs query.toUTF8.toList).filter fun pair => pair.1 == encodedName).map Prod.snd := by
  have bytes : wire.map queryByte = query.toUTF8.toList := by
    rw [queryBytes, queryFormBytes, List.map_map]
    simp only [Function.comp_def, query_byte_octet, List.map_id']
  rw [queryParamValues, bytes]
  induction SignatureBase.encodedFormPairs query.toUTF8.toList with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨n, value⟩ := pair
    by_cases same : n = encodedName
    · simp [same, ih]
    · have different : queryFormBytes n ≠ queryFormBytes encodedName := fun h => same (formBytes_injective h)
      simp [same, different, ih]

private theorem singleton_query_value (specRequest : SignatureBase.Request) (specComponent : SignatureBase.Component)
    (query encodedName value : String) (wire : List U8)
    (form : specRequest.queryFormat = .form)
    (queryPresent : specRequest.query = some query)
    (nameParam : specComponent.params.findSome? (fun p => match p with | .name n => some n | _ => none) =
      some encodedName)
    (queryBytes : wire = queryFormBytes query)
    (resolved : SignatureBase.queryValue specRequest specComponent = some value) :
    queryParamValues wire (queryFormBytes encodedName) = [value] := by
  rw [model_query_values wire query encodedName queryBytes]
  simp [SignatureBase.queryValue, form, queryPresent] at resolved
  erw [nameParam] at resolved
  simp only [Option.bind_some] at resolved
  split at resolved
  · rename_i encoded selected matched
    rw [String.toUTF8_eq_toByteArray, matched]
    exact congrArg (fun text => [text]) (Option.some.inj resolved)
  · contradiction

private theorem form_text_chars (text : List Char) :
    (SignatureBase.encodeFormText text).toList = (queryFormBytes (SignatureBase.encodeFormText text)).map charOf := by
  have stringBytes :
      (String.ofList text).toUTF8.toList = text.flatMap String.utf8EncodeChar := by
    simp [String.toByteArray_ofList, List.utf8Encode, SignatureBase.byte_array_to_list]
  rw [queryFormBytes, SignatureBase.encode_form_text_utf8, ← stringBytes]
  simp only [SignatureBase.encodeFormText, String.toList_ofList, List.map_map]
  rfl

private theorem selected_form_chars (wire encodedName : List U8) (value : String)
    (found : value ∈ queryParamValues wire encodedName) :
    value.toList = (queryFormBytes value).map charOf := by
  rw [queryParamValues, List.mem_filterMap] at found
  obtain ⟨⟨n, selected⟩, pairMem, same⟩ := found
  by_cases eqName : queryFormBytes n = encodedName
  · have eqValue : selected = value := by simpa [eqName] using same
    subst value
    rw [SignatureBase.encodedFormPairs, List.mem_filterMap] at pairMem
    obtain ⟨chunk, _, eq⟩ := pairMem
    split at eq
    · contradiction
    · have rendered := (Prod.mk.inj (Option.some.inj eq)).2
      rw [← rendered]
      exact form_text_chars _
  · simp [eqName] at same

/-- The component dispatcher writes the query parameter from the selected
    request and returns the same selection result as the form query scan. -/
theorem request_query_parameter_selection_refines (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument query : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .QueryParam)
    (readQuery : sf.Span.of request.query context.bytes = .ok (.Ok query))
    (scratch : signature.Scratch) (out : Slice U8)
    (scratchRoom : QueryParamScratchFits query.val scratch.bytes.val.length)
    (outRoom : QueryParamOutputFits (queryParamValues query.val argument.val) out.val.length) :
    ∃ result work after, signature.value.write_component input component context scratch out =
        .ok (result, { scratch with bytes := work }, (fun s => s), after) ∧
      QueryParamResult (queryParamValues query.val argument.val) out after result ∧
      work.val.length = scratch.bytes.val.length := by
  obtain ⟨result, work, after, run, selected, workSize⟩ :=
    query_write_param_refines query argument scratch.bytes out scratchRoom outRoom
  obtain ⟨_, branch, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) query)
  refine ⟨result, work, after, ?_, selected, workSize⟩
  rw [component_writes_from_request input component context request target identifier argument
    readId readArgument scratch out]
  simp [signature.value.write_request, classified, readQuery, branch, run]

/-- A uniquely selected query parameter writes the canonical value and
    preserves both scratch capacities for later components. -/
theorem request_query_parameter_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument query : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .QueryParam)
    (readQuery : sf.Span.of request.query context.bytes = .ok (.Ok query))
    (value : String) (selected : queryParamValues query.val argument.val = [value])
    (capacity : SignatureScratchCapacity) (scratchRoom : QueryParamScratchFits query.val capacity.bytes) :
    SignatureValueWrites input component context capacity (queryFormBytes value) := by
  intro scratch out supplied room
  have scratchFits : QueryParamScratchFits query.val scratch.bytes.val.length :=
    fun start stop => (scratchRoom start stop).trans supplied.1
  have outFits : QueryParamOutputFits (queryParamValues query.val argument.val) out.val.length := by
    intro actual equal
    rw [selected] at equal
    simpa only [← List.singleton_inj.mp equal] using room
  obtain ⟨result, work, after, run, status, workSize⟩ :=
    request_query_parameter_selection_refines input component context request target identifier argument query
      readId readArgument classified readQuery scratch out scratchFits outFits
  rw [selected] at status
  obtain ⟨written, rfl, size, layout⟩ := status
  refine ⟨written, _, (fun s => s), after, run, size, layout, ?_⟩
  exact ⟨workSize ▸ supplied.1, supplied.2⟩

/-- The represented form query and encoded name select the same canonical
    RFC 9421 value for either the target or the originating request. -/
theorem request_query_parameter_canonical_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument query : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .QueryParam)
    (readQuery : sf.Span.of request.query context.bytes = .ok (.Ok query))
    (specRequest : SignatureBase.Request) (specComponent : SignatureBase.Component)
    (queryText encodedName value : String)
    (form : specRequest.queryFormat = .form)
    (queryPresent : specRequest.query = some queryText)
    (nameParam : specComponent.params.findSome? (fun p => match p with | .name n => some n | _ => none) =
      some encodedName)
    (queryBytes : query.val = queryFormBytes queryText) (argumentBytes : argument.val = queryFormBytes encodedName)
    (resolved : SignatureBase.queryValue specRequest specComponent = some value)
    (capacity : SignatureScratchCapacity) (scratchRoom : QueryParamScratchFits query.val capacity.bytes) :
    value.toList = (queryFormBytes value).map charOf ∧
      SignatureValueWrites input component context capacity (queryFormBytes value) := by
  have selected : queryParamValues query.val argument.val = [value] := by
    rw [argumentBytes]
    exact singleton_query_value specRequest specComponent queryText encodedName value query.val form queryPresent
      nameParam queryBytes resolved
  refine ⟨selected_form_chars query.val argument.val value (by simp [selected]), ?_⟩
  exact request_query_parameter_value_writes input component context request target identifier argument query
    readId readArgument classified readQuery value selected capacity scratchRoom

end HttpsigInterface
