module

public import HttpsigProofs.Lemmas.Interface
public import FictionetProtoHttpsig.Groups.signature_write_base_loop
public import FictionetProtoHttpsig.Groups.signature_SignatureInput_write_base
import all FictionetProtoHttpsig.Groups.signature_SignatureInput_write_base
import all FictionetProtoHttpsig.Groups.signature_value_write_request
import all FictionetProtoHttpsig.Groups.signature_write_base_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The finite covered-component chain of a parsed Signature-Input. -/
inductive ComponentChain (nodes : Slice sf.Node) : Usize → List Usize → Prop where
  | endOfChain : ComponentChain nodes sf.NONE []
  | component (index : Usize) (node : sf.Node) (indices : List Usize)
      (notEnd : index ≠ sf.NONE) (read : Slice.index_usize nodes index = .ok node)
      (rest : ComponentChain nodes node.next indices) :
      ComponentChain nodes index (index :: indices)

private theorem component_chain_length_eq {nodes : Slice sf.Node} {index : Usize}
    {a b : List Usize} (left : ComponentChain nodes index a) (right : ComponentChain nodes index b) :
    a.length = b.length := by
  induction left generalizing b with
  | endOfChain =>
    cases right with
    | endOfChain => rfl
    | component _ _ _ live _ _ => exact (live rfl).elim
  | component index node indices live read rest ih =>
    cases right with
    | endOfChain => exact (live rfl).elim
    | component _ other more _ otherRead otherRest =>
      have eq : node = other := Result.ok_injective (read.symm.trans otherRead)
      subst other
      simp only [List.length_cons, ih otherRest]

private theorem component_chain_suffix {nodes : Slice sf.Node} {index wanted : Usize}
    {indices : List Usize} (chain : ComponentChain nodes index indices) (member : wanted ∈ indices) :
    ∃ tail, ComponentChain nodes wanted tail ∧ tail.length ≤ indices.length := by
  induction chain with
  | endOfChain => contradiction
  | component index node indices live read rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, .component _ _ _ live read rest, Nat.le_refl _⟩
    · obtain ⟨suffix, selected, bound⟩ := ih later
      exact ⟨suffix, selected, by simp only [List.length_cons]; omega⟩

private theorem component_chain_nodup {nodes : Slice sf.Node} {index : Usize}
    {indices : List Usize} (chain : ComponentChain nodes index indices) :
    (indices.map (fun i => i.val)).Nodup := by
  induction chain with
  | endOfChain => simp
  | component index node indices live read rest ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro duplicate
    obtain ⟨other, occurs, h⟩ := List.mem_map.mp duplicate
    have same : other = index := by
      apply UScalar.eq_imp
      exact h
    subst other
    obtain ⟨suffix, selected, shorter⟩ := component_chain_suffix rest occurs
    have equalLength := component_chain_length_eq (.component index node indices live read rest) selected
    simp only [List.length_cons] at equalLength
    omega

private theorem component_chain_index_bound {nodes : Slice sf.Node} {index actual : Usize}
    {indices : List Usize} (chain : ComponentChain nodes index indices) (member : actual ∈ indices) :
    actual.val < nodes.val.length := by
  induction chain with
  | endOfChain => contradiction
  | component index node indices live read rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · unfold Slice.index_usize at read
      split at read
      · exact (fail_not_ok read).elim
      · rename_i value found
        change nodes.val[actual.val]? = some value at found
        exact (List.getElem?_eq_some_iff.mp found).choose
    · exact ih later

/-- A finite component chain visits at most one component per arena slot. -/
theorem component_chain_bound {nodes : Slice sf.Node} {index : Usize}
    {indices : List Usize} (chain : ComponentChain nodes index indices) :
    indices.length ≤ nodes.val.length := by
  have inside : indices.map (fun i => i.val) ⊆ List.range nodes.val.length := by
    intro i member
    obtain ⟨actual, occurs, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (component_chain_index_bound chain occurs)
  simpa only [List.length_map, List.length_range] using
    (component_chain_nodup chain).length_le_of_subset inside

/-- Two HTTP contexts agree for the component operations used by this chain.
    This includes the applicable Structured Fields and derived-value rules
    and the effects on caller-provided scratch and output storage. -/
def CoveredWritesAgree (input : Slice U8) (nodes : Slice sf.Node) (indices : List Usize)
    (a b : signature.Context) : Prop :=
  ∀ index ∈ indices, ∀ component scratch out,
    signature.parse_component input nodes index = .ok (.Ok component) →
    signature.value.write_component input component a scratch out =
      signature.value.write_component input component b scratch out

private theorem bind_agrees {α β : Type} (result : Result α) {f g : α → Result β}
    (next : ∀ x, result = .ok x → f x = g x) :
    (result >>= f) = (result >>= g) := by
  cases result with
  | ret value =>
    change Aeneas.Std.bind (.ok value) f = Aeneas.Std.bind (.ok value) g
    simpa only [bind_ok] using next value rfl
  | vis effect k =>
    cases effect with
    | fail error =>
      change Aeneas.Std.bind (.vis (.fail error) k) f = Aeneas.Std.bind (.vis (.fail error) k) g
      simp only [bind_vis]
      congr 1
      funext x
      exact x.elim
  | div =>
    change Aeneas.Std.bind .div f = Aeneas.Std.bind .div g
    simp only [bind_div]

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem try_err {α ε : Type} (error : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err error) = .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) error)
  exact run

private theorem base_loop_covered_writes (input : Slice U8) (nodes : Slice sf.Node)
    (selected : Usize) (a b : signature.Context) (index : Usize) (indices : List Usize)
    (chain : ComponentChain nodes index indices) (agree : CoveredWritesAgree input nodes indices a b)
    (back : signature.Scratch → Slice U8 × Slice sf.Node) (scratch : signature.Scratch)
    (out : Slice U8) (pos : Usize) :
    signature.write_base_loop back input nodes selected a.bytes a.fields a.message scratch out pos index =
      signature.write_base_loop back input nodes selected b.bytes b.fields b.message scratch out pos index := by
  induction chain generalizing back scratch out pos with
  | endOfChain =>
    conv_lhs => rw [signature.write_base_loop.eq_1]
    conv_rhs => rw [signature.write_base_loop.eq_1]
    simp only [ite_true]
  | component index node indices live nodeRead rest ih =>
    conv_lhs => rw [signature.write_base_loop.eq_1]
    conv_rhs => rw [signature.write_base_loop.eq_1]
    simp only [ite_eq_right live]
    apply bind_agrees
    intro parsed parseRun
    cases parsed with
    | Err error => simp only [try_err, bind_ok]
    | Ok component =>
      simp only [try_ok, bind_ok]
      apply bind_agrees
      rintro ⟨idBuffer, idBack⟩ _
      apply bind_agrees
      rintro ⟨idResult, idWritten⟩ _
      apply bind_agrees
      intro idControl _
      cases idControl with
      | Break _ => rfl
      | Continue idLength =>
        apply bind_agrees
        intro idStop _
        try simp only [lift, bind_ok]
        apply bind_agrees
        rintro ⟨separatorResult, separatorWritten, valueStart⟩ _
        apply bind_agrees
        intro separatorControl _
        cases separatorControl with
        | Break _ => rfl
        | Continue _ =>
          apply bind_agrees
          rintro ⟨valueBuffer, valueBack⟩ _
          have valueAgree := agree index (by simp) component scratch valueBuffer parseRun
          change (signature.value.write_component input component a scratch valueBuffer >>= _) =
            (signature.value.write_component input component b scratch valueBuffer >>= _)
          rw [valueAgree]
          apply bind_agrees
          rintro ⟨valueResult, scratchAfter, scratchBack, valueWritten⟩ _
          apply bind_agrees
          intro valueControl _
          cases valueControl with
          | Break _ => rfl
          | Continue valueLength =>
            apply bind_agrees
            intro valueStop _
            apply bind_agrees
            rintro ⟨lineResult, lineWritten, lineStop⟩ _
            apply bind_agrees
            intro lineControl _
            cases lineControl with
            | Break _ => rfl
            | Continue _ =>
              simp only [nodeRead, bind_ok]
              exact ih (fun idx member => agree idx (by simp [member])) _ _ _ _

/-- The translated signature-base writer depends on the message only through
    the covered component operations, for a finite Signature-Input chain. -/
theorem write_base_covered_writes (input : Slice U8) (nodes : Slice sf.Node) (selected : Usize)
    (selectedNode : sf.Node) (nodeRead : Slice.index_usize nodes selected = .ok selectedNode)
    (indices : List Usize) (chain : ComponentChain nodes selectedNode.children indices)
    (a b : signature.Context) (agree : CoveredWritesAgree input nodes indices a b)
    (scratch : signature.Scratch) (out : Slice U8) :
    signature.write_base input nodes selected a scratch out =
      signature.write_base input nodes selected b scratch out := by
  simp only [signature.write_base, nodeRead, bind_ok]
  rw [base_loop_covered_writes input nodes selected a b _ indices chain agree]

/-- The public Rust entry point has the same coverage property as the loop. -/
theorem signature_input_covered_writes (input : signature.SignatureInput)
    (selected : sf.Node) (nodeRead : Slice.index_usize input.nodes input.index = .ok selected)
    (indices : List Usize) (chain : ComponentChain input.nodes selected.children indices)
    (a b : signature.Context) (agree : CoveredWritesAgree input.input input.nodes indices a b)
    (scratchBytes : Slice U8) (scratchNodes : Slice sf.Node) (out : Slice U8) :
    signature.SignatureInput.write_base input a scratchBytes scratchNodes out =
      signature.SignatureInput.write_base input b scratchBytes scratchNodes out := by
  unfold signature.SignatureInput.write_base
  rw [write_base_covered_writes input.input input.nodes input.index selected nodeRead indices chain a b agree]

/-- Equality of the request octets read by a derived component.
    Authority uses both its own span and the scheme for default-port handling. -/
def DerivedRequestReadsAgree (derived : signature.Derived) (a b : signature.Request)
    (aBytes bBytes : Slice U8) : Prop :=
  let reads (left right : sf.Span) := sf.Span.of left aBytes = sf.Span.of right bBytes
  match derived with
  | .Method => reads a.method b.method
  | .Uri => reads a.target_uri b.target_uri
  | .Authority => reads a.authority b.authority ∧ reads a.scheme b.scheme
  | .Scheme => reads a.scheme b.scheme
  | .Target => reads a.request_target b.request_target
  | .Path => reads a.path b.path
  | .Query | .QueryParam => reads a.query b.query
  | .Unknown | .Status => True
  | .Field => False

/-- Each translated request-derived component reads only the corresponding
    request spans. The component identifier and its parameters are fixed. -/
theorem derived_request_write_agrees (identifier argument : Slice U8) (flags : U8)
    (derived : signature.Derived) (classified : signature.derived identifier = .ok derived)
    (a b : signature.Request) (left right : signature.Context)
    (reads : DerivedRequestReadsAgree derived a b left.bytes right.bytes)
    (scratch : signature.Scratch) (out : Slice U8) :
    signature.value.write_request identifier argument flags a left scratch out =
      signature.value.write_request identifier argument flags b right scratch out := by
  simp only [signature.value.write_request, classified, bind_ok]
  cases derived with
  | Field => exact reads.elim
  | Unknown => rfl
  | Status => rfl
  | Authority =>
    change sf.Span.of a.authority left.bytes = sf.Span.of b.authority right.bytes ∧
      sf.Span.of a.scheme left.bytes = sf.Span.of b.scheme right.bytes at reads
    rw [reads.1, reads.2]
  | Method | Uri | Scheme | Target | Path | Query | QueryParam =>
    simp only [DerivedRequestReadsAgree] at reads
    rw [reads]

theorem signature_input_write_base_of_loop (input : signature.SignatureInput)
    (selected : sf.Node) (context : signature.Context)
    (scratchBytes : Slice U8) (scratchNodes : Slice sf.Node) (out final : Slice U8)
    (written : Usize) (scratch : signature.Scratch)
    (back : signature.Scratch → Slice U8 × Slice sf.Node)
    (read : Slice.index_usize input.nodes input.index = .ok selected)
    (run : signature.write_base_loop (fun s => (s.bytes, s.nodes)) input.input input.nodes input.index
      context.bytes context.fields context.message ⟨scratchBytes, scratchNodes⟩ out 0#usize selected.children =
      .ok (.Ok written, scratch, final, back)) :
    signature.SignatureInput.write_base input context scratchBytes scratchNodes out =
      .ok (.Ok written, (back scratch).1, (back scratch).2, final) := by
  simp [signature.SignatureInput.write_base, signature.write_base, read, run]

theorem write_base_loop_done (back : signature.Scratch → Slice U8 × Slice sf.Node)
    (input : Slice U8) (nodes : Slice sf.Node) (selected : Usize)
    (bytes : Slice U8) (fields : Slice signature.Field) (message : signature.Message)
    (scratch : signature.Scratch) (out mid suffix data : Slice U8)
    (put : Slice U8 → Slice U8) (pos paramsStart written stop : Usize)
    (prefixRun : signature.append out pos (Array.to_slice (Array.make 21#usize
      [34#u8, 64#u8, 115#u8, 105#u8, 103#u8, 110#u8, 97#u8, 116#u8, 117#u8, 114#u8,
        101#u8, 45#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 115#u8, 34#u8, 58#u8, 32#u8])) =
      .ok (.Ok (), mid, paramsStart))
    (openParams : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨paramsStart⟩ mid = .ok (suffix, put))
    (writeParams : sf.serialize.write_node input nodes selected suffix = .ok (.Ok written, data))
    (next : (paramsStart + written) = Result.ok stop) :
    signature.write_base_loop back input nodes selected bytes fields message scratch out pos sf.NONE =
      .ok (.Ok stop, scratch, put data, back) := by
  rw [signature.write_base_loop.eq_1]
  simp [lift, prefixRun, try_ok, openParams, writeParams, next]

theorem write_base_loop_step (back : signature.Scratch → Slice U8 × Slice sf.Node)
    (input : Slice U8) (nodes : Slice sf.Node) (selected : Usize)
    (context : signature.Context)
    (scratch scratchAfter : signature.Scratch) (scratchBack : signature.Scratch → signature.Scratch)
    (out idSuffix writtenId separated valueSuffix writtenValue lineOut : Slice U8)
    (putId putValue : Slice U8 → Slice U8)
    (pos index afterId afterSep afterValue afterLine idLen valLen : Usize)
    (node : sf.Node) (component : signature.Component)
    (live : index ≠ sf.NONE)
    (decode : signature.parse_component input nodes index = .ok (.Ok component))
    (openId : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ out = .ok (idSuffix, putId))
    (writeId : sf.serialize.write_node input nodes index idSuffix = .ok (.Ok idLen, writtenId))
    (advanceId : (pos + idLen) = Result.ok afterId)
    (appendSep : signature.append (putId writtenId) afterId (Array.to_slice (Array.make 2#usize [58#u8, 32#u8])) =
      .ok (.Ok (), separated, afterSep))
    (openValue : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨afterSep⟩ separated =
      .ok (valueSuffix, putValue))
    (writeValue : signature.value.write_component input component context scratch valueSuffix =
      .ok (.Ok valLen, scratchAfter, scratchBack, writtenValue))
    (advanceValue : (afterSep + valLen) = Result.ok afterValue)
    (appendNewline : signature.append (putValue writtenValue) afterValue (Array.to_slice (Array.make 1#usize [10#u8])) =
      .ok (.Ok (), lineOut, afterLine))
    (read : Slice.index_usize nodes index = .ok node) :
    signature.write_base_loop back input nodes selected context.bytes context.fields context.message
      scratch out pos index =
    signature.write_base_loop (fun s => back (scratchBack s)) input nodes selected context.bytes
      context.fields context.message scratchAfter lineOut afterLine node.next := by
  rw [signature.write_base_loop.eq_1]
  simp [lift, live, decode, try_ok, openId, writeId, advanceId, appendSep, openValue,
    writeValue, advanceValue, appendNewline, read]

theorem write_request_field (identifier argument : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out : Slice U8)
    (classified : signature.derived identifier = .ok .Field) :
    signature.value.write_request identifier argument flags request context scratch out =
      signature.value.write_field identifier argument flags request.fields context scratch out := by
  simp [signature.value.write_request, classified]

theorem write_request_direct (identifier argument value : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out encoded : Slice U8) (written : Usize)
    (derived : signature.Derived) (span : sf.Span)
    (hcase : (derived = .Method ∧ span = request.method) ∨
      (derived = .Uri ∧ span = request.target_uri) ∨
      (derived = .Target ∧ span = request.request_target))
    (classified : signature.derived identifier = .ok derived)
    (readValue : sf.Span.of span context.bytes = .ok (.Ok value))
    (nonempty : value.val ≠ [])
    (emit : signature.value.write_derived value out = .ok (.Ok written, encoded)) :
    signature.value.write_request identifier argument flags request context scratch out =
      .ok (.Ok written, scratch, (fun s => s), encoded) := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [signature.value.write_request, classified, readValue, try_ok, nonempty, emit]

theorem write_request_path (identifier argument path : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out encoded : Slice U8) (written : Usize)
    (classified : signature.derived identifier = .ok .Path)
    (readPath : sf.Span.of request.path context.bytes = .ok (.Ok path))
    (emit : signature.value.write_path path out = .ok (.Ok written, encoded)) :
    signature.value.write_request identifier argument flags request context scratch out =
      .ok (.Ok written, scratch, (fun s => s), encoded) := by
  simp [signature.value.write_request, classified, readPath, try_ok, emit]

theorem write_request_query (identifier argument query : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out mid suffix encoded : Slice U8)
    (back : Slice U8 → Slice U8) (pos written stop : Usize)
    (classified : signature.derived identifier = .ok .Query)
    (prefixRun : signature.append out 0#usize (Array.to_slice (Array.make 1#usize [63#u8])) =
      .ok (.Ok (), mid, pos))
    (readQuery : sf.Span.of request.query context.bytes = .ok (.Ok query))
    (opened : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ mid = .ok (suffix, back))
    (run : signature.value.write_derived query suffix = .ok (.Ok written, encoded))
    (add : (pos + written) = Result.ok stop) :
    signature.value.write_request identifier argument flags request context scratch out =
      .ok (.Ok stop, scratch, (fun s => s), back encoded) := by
  simp [signature.value.write_request, classified, lift, prefixRun, try_ok, readQuery, opened, run, add]

theorem write_request_scheme (identifier argument scheme : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out encoded : Slice U8) (written : Usize)
    (classified : signature.derived identifier = .ok .Scheme)
    (readScheme : sf.Span.of request.scheme context.bytes = .ok (.Ok scheme))
    (run : signature.value.write_lowercase scheme out = .ok (.Ok written, encoded)) :
    signature.value.write_request identifier argument flags request context scratch out =
      .ok (.Ok written, scratch, (fun s => s), encoded) := by
  simp [signature.value.write_request, classified, readScheme, try_ok, run]

theorem write_request_authority (identifier argument authority scheme : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out encoded : Slice U8) (written : Usize)
    (classified : signature.derived identifier = .ok .Authority)
    (readAuthority : sf.Span.of request.authority context.bytes = .ok (.Ok authority))
    (readScheme : sf.Span.of request.scheme context.bytes = .ok (.Ok scheme))
    (wrote : signature.value.write_authority authority scheme out = .ok (.Ok written, encoded)) :
    signature.value.write_request identifier argument flags request context scratch out =
      .ok (.Ok written, scratch, (fun s => s), encoded) := by
  simp [signature.value.write_request, classified, readAuthority, readScheme, try_ok, wrote]

theorem write_request_query_param (identifier argument query : Slice U8) (flags : U8)
    (request : signature.Request) (context : signature.Context)
    (scratch : signature.Scratch) (out work after : Slice U8)
    (result : core.result.Result Usize signature.Error)
    (classified : signature.derived identifier = .ok .QueryParam)
    (readQuery : sf.Span.of request.query context.bytes = .ok (.Ok query))
    (run : signature.query.write_param query argument scratch.bytes out = .ok (result, work, after)) :
    signature.value.write_request identifier argument flags request context scratch out =
      .ok (result, { scratch with bytes := work }, (fun s => s), after) := by
  simp [signature.value.write_request, classified, readQuery, try_ok, run]

end HttpsigInterface
