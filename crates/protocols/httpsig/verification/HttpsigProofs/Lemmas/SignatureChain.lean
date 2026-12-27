module

public import HttpsigProofs.Lemmas.Coverage
public import FictionetProtoHttpsig.Groups.signature_validate_metadata_value
public import FictionetProtoHttpsig.Groups.signature_SignatureInputs_get
import all Aeneas.Std.Primitives
import all Init.Internal.Order.Basic
public import FictionetProtoHttpsig.Groups.signature_validate_inputs_loop
import all FictionetProtoHttpsig.Groups.signature_Error_Insts_CoreConvertFromError_from
import all FictionetProtoHttpsig.Groups.signature_SignatureInputs
import all FictionetProtoHttpsig.Groups.signature_SignatureInputs_get
import all FictionetProtoHttpsig.Groups.signature_lookup_loop
import all FictionetProtoHttpsig.Groups.signature_span
import all FictionetProtoHttpsig.Groups.signature_validate_components_loop
import all FictionetProtoHttpsig.Groups.signature_validate_inputs_loop

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem bind_success {α β : Type} {action : Result α} {next : α → Result β} {value : β}
    (run : (action >>= next) = .ok value) :
    ∃ selected, action = .ok selected ∧ next selected = .ok value := by
  cases action with
  | ret selected => exact ⟨selected, rfl, by simpa only [bind_tc_ok] using run⟩
  | vis effect back =>
    cases effect
    rw [bind_tc_vis] at run
    exact (vis_not_ok run).elim
  | div =>
    rw [bind_tc_div] at run
    exact (div_not_ok run).elim

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

private theorem try_err {α ε : Type} (error : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err error) = .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) error)
  exact run

private theorem residual_err {α : Type} (error : signature.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame signature.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame signature.Error) error error rfl)
  exact run

unseal Result in
attribute [local implicit_reducible] Result in
private theorem success_admissible {α : Type} (post : α → Prop) :
    Lean.Order.admissible (fun action : Result α => ∀ value, action = .ok value → post value) := by
  intro set chain sound value returned
  have returnedTree : Lean.Order.CCPO.csup chain = @ITree.ret RustEffect α value := returned
  exact sound _ (ITree.csup_ret_mem chain returnedTree) value rfl

/-- Success of the translated component validator certifies a finite chain.
    Fixpoint induction derives the chain from the actual successful execution. -/
theorem validated_component_chain (input : Slice U8) (nodes : Slice sf.Node) (first : Usize)
    (run : signature.validate_components input nodes first = .ok (.Ok ())) :
    ∃ indices, ComponentChain nodes first indices := by
  let post (index : Usize) (outcome : core.result.Result Unit signature.Error) :=
    outcome = .Ok () → ∃ indices, ComponentChain nodes index indices
  have validates : ∀ index result, signature.validate_components_loop input nodes first index = .ok result →
      post index result := by
    apply signature.validate_components_loop.fixpoint_induct input nodes first
      (fun f => ∀ index result, f index = .ok result → post index result)
    · exact Lean.Order.admissible_pi_apply (fun index action => ∀ result, action = Result.ok result → post index result)
        (fun index => success_admissible (post index))
    · intro recurse ih index result run
      unfold post
      intro returned
      subst result
      dsimp only at run
      split at run
      · rename_i live
        have notEnd : index ≠ sf.NONE := by simpa using live
        obtain ⟨parsed, _, remaining⟩ := bind_success run
        cases parsed with
        | Err error => simp [try_err, residual_err] at remaining
        | Ok component =>
          simp [try_ok] at remaining
          obtain ⟨checked, _, remaining⟩ := bind_success remaining
          cases checked with
          | Err error => simp [try_err, residual_err] at remaining
          | Ok _ =>
            simp [try_ok] at remaining
            obtain ⟨node, read, tail⟩ := bind_success remaining
            obtain ⟨indices, chain⟩ := ih node.next _ tail rfl
            exact ⟨index :: indices, .component index node indices notEnd read chain⟩
      · rename_i ended
        have endLink : index = sf.NONE := by
          apply UScalar.eq_imp
          simpa using ended
        subst index
        exact ⟨[], .endOfChain⟩
  exact validates first _ run rfl

/-- Every accepted label points to an Inner List whose children were validated. -/
private inductive ValidatedEntries (nodes : Slice sf.Node) : Usize → Prop where
  | empty : ValidatedEntries nodes sf.NONE
  | entry (index : Usize) (node : sf.Node) (indices : List Usize)
      (live : index ≠ sf.NONE) (read : Slice.index_usize nodes index = .ok node)
      (kind : node.value = .InnerList) (children : ComponentChain nodes node.children indices)
      (rest : ValidatedEntries nodes node.next) : ValidatedEntries nodes index

private theorem validated_entries (input : Slice U8) (nodes : Slice sf.Node) (first : Usize)
    (run : signature.validate_inputs input nodes first = .ok (.Ok ())) :
    ValidatedEntries nodes first := by
  let post (index : Usize) (outcome : core.result.Result Unit signature.Error) :=
    outcome = .Ok () → ValidatedEntries nodes index
  have validates : ∀ index result, signature.validate_inputs_loop input nodes index = .ok result →
      post index result := by
    apply signature.validate_inputs_loop.fixpoint_induct input nodes
      (fun f => ∀ index result, f index = .ok result → post index result)
    · exact Lean.Order.admissible_pi_apply (fun index action => ∀ result, action = Result.ok result → post index result)
        (fun index => success_admissible (post index))
    · intro recurse ih index result executed
      unfold post
      intro returned
      subst result
      dsimp only at executed
      split at executed
      · rename_i ended
        subst index
        exact .empty
      · rename_i live
        obtain ⟨node, read, remaining⟩ := bind_success executed
        cases kind : node.value <;> simp [kind] at remaining
        obtain ⟨parsed, _, remaining⟩ := bind_success remaining
        cases parsed with
        | Err error => simp [try_err, residual_err] at remaining
        | Ok _ =>
          simp [try_ok] at remaining
          obtain ⟨checked, valid, remaining⟩ := bind_success remaining
          cases checked with
          | Err error => simp [try_err, residual_err] at remaining
          | Ok _ =>
            simp [try_ok] at remaining
            obtain ⟨indices, children⟩ := validated_component_chain input nodes node.children valid
            exact .entry index node indices live read kind children (ih node.next _ remaining rfl)
  exact validates first _ run rfl

private theorem lookup_validated (input : Slice U8) (nodes : Slice sf.Node) (label : Slice U8)
    (first selected : Usize) (chain : ValidatedEntries nodes first)
    (run : signature.lookup_loop input nodes label first = .ok (.Ok selected)) :
    ∃ node indices, Slice.index_usize nodes selected = .ok node ∧ node.value = .InnerList ∧
      ComponentChain nodes node.children indices := by
  induction chain with
  | empty => simp [signature.lookup_loop.eq_1] at run
  | entry index node indices live read kind children rest ih =>
    rw [signature.lookup_loop.eq_1] at run
    simp [live, read] at run
    obtain ⟨bytes, _, remaining⟩ := bind_success run
    obtain ⟨matched, _, tail⟩ := bind_success remaining
    cases matched
    · exact ih tail
    · have same : index = selected := by simpa using tail
      subst selected
      exact ⟨node, indices, read, kind, children⟩

private theorem parse_validated (input : Slice U8) (arena : Slice sf.Node)
    (parsed : signature.SignatureInputs) (out : Slice sf.Node)
    (run : signature.parse_signature_input input arena = .ok (.Ok parsed, out)) :
    ∃ root, Slice.index_usize parsed.nodes 0#usize = .ok root ∧
      ValidatedEntries parsed.nodes root.children := by
  unfold signature.parse_signature_input at run
  obtain ⟨⟨result, allNodes⟩, _, remaining⟩ := bind_success run
  cases result with
  | Err error =>
    let converted := match error with | .Syntax => signature.Error.Invalid | .Capacity => signature.Error.Capacity
    have conversion : signature.Error.Insts.CoreConvertFromError.from error = .ok converted := by
      cases error <;> rfl
    obtain ⟨_, residualRun, residualEq⟩ := returns
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
        signature.SignatureInputs signature.Error.Insts.CoreConvertFromError error converted conversion)
    simp [try_err, residualRun, residualEq] at remaining
  | Ok count =>
    simp [try_ok] at remaining
    obtain ⟨nodes, _, remaining⟩ := bind_success remaining
    obtain ⟨root, read, remaining⟩ := bind_success remaining
    split at remaining
    · simp at remaining
    · obtain ⟨result, checked, remaining⟩ := bind_success remaining
      cases result with
      | Err error => simp [try_err, residual_err] at remaining
      | Ok _ =>
        simp [try_ok] at remaining
        obtain ⟨rfl, rfl⟩ := remaining
        exact ⟨root, read, validated_entries input nodes root.children checked⟩

/-- Parsing Signature-Input and selecting a label through the actual public
    translated entrypoints supplies the finite-chain premise of the base writer. -/
theorem parsed_signature_input_chain (input : Slice U8) (arena : Slice sf.Node)
    (label : Slice U8) (parsed : signature.SignatureInputs) (out : Slice sf.Node)
    (selected : signature.SignatureInput)
    (read : signature.parse_signature_input input arena = .ok (.Ok parsed, out))
    (get : signature.SignatureInputs.get parsed label = .ok (.Ok selected)) :
    ∃ node indices, Slice.index_usize selected.nodes selected.index = .ok node ∧
      node.value = .InnerList ∧ ComponentChain selected.nodes node.children indices ∧
      indices.length ≤ selected.nodes.val.length := by
  obtain ⟨root, rootRead, valid⟩ := parse_validated input arena parsed out read
  unfold signature.SignatureInputs.get at get
  obtain ⟨outcome, lookup, got⟩ := bind_success get
  cases outcome with
  | Err error => simp [try_err, residual_err] at got
  | Ok index =>
    have same : (⟨parsed.input, parsed.nodes, index⟩ : signature.SignatureInput) = selected := by
      simpa [try_ok] using got
    subst selected
    simp [signature.lookup, rootRead] at lookup
    obtain ⟨node, indices, read, kind, chain⟩ :=
      lookup_validated parsed.input parsed.nodes label root.children index valid lookup
    exact ⟨node, indices, read, kind, chain, component_chain_bound chain⟩

theorem signature_span_reads (input : Slice U8) (span : sf.Span)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length) :
    ∃ read, signature.span input span = .ok read ∧
      read.val = input.val.slice span.start.val span.end.val := by
  obtain ⟨read, run, contents, _⟩ := returns
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨span.start, span.end⟩ input ordered inside)
  exact ⟨read, by simp [signature.span, run], contents⟩

theorem lookup_eq (input : Slice U8) (nodes : Slice sf.Node) (label : Slice U8) (root : sf.Node)
    (read : Slice.index_usize nodes 0#usize = .ok root) :
    signature.lookup input nodes label = signature.lookup_loop input nodes label root.children := by
  simp [signature.lookup, read]

theorem lookup_loop_none (input : Slice U8) (nodes : Slice sf.Node) (label : Slice U8) :
    signature.lookup_loop input nodes label sf.NONE = .ok (.Err .Missing) := by
  rw [signature.lookup_loop.eq_1]; simp

theorem lookup_loop_step_match (input : Slice U8) (nodes : Slice sf.Node) (label spelling : Slice U8)
    (index : Usize) (node : sf.Node)
    (live : index ≠ sf.NONE) (read : Slice.index_usize nodes index = .ok node)
    (readKey : signature.span input node.key = .ok spelling)
    (eq : signature.equal spelling label = .ok true) :
    signature.lookup_loop input nodes label index = .ok (.Ok index) := by
  rw [signature.lookup_loop.eq_1]; simp [live, read, readKey, eq]

theorem lookup_loop_step_skip (input : Slice U8) (nodes : Slice sf.Node) (label spelling : Slice U8)
    (index : Usize) (node : sf.Node)
    (live : index ≠ sf.NONE) (read : Slice.index_usize nodes index = .ok node)
    (readKey : signature.span input node.key = .ok spelling)
    (ne : signature.equal spelling label = .ok false) :
    signature.lookup_loop input nodes label index = signature.lookup_loop input nodes label node.next := by
  rw [signature.lookup_loop.eq_1]; simp [live, read, readKey, ne]

end HttpsigInterface
