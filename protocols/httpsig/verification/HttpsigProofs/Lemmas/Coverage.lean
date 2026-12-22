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

end HttpsigInterface
