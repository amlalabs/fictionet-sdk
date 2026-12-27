module

public import HttpsigProofs.Lemmas.ChainWrite
public import HttpsigProofs.Lemmas.InnerList
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_inner_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_error (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := Unit) (.Err error) =
      .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Unit) error)
  exact run

private theorem residual_error (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame sf.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Unit (core.convert.FromSame sf.Error) error error rfl)
  exact run

private theorem emit_then_assoc (first : EmitResult)
    (next final : sf.payload.Writer → Slice U8 → EmitResult) :
    emitThen (emitThen first next) final =
      emitThen first (fun writer out => emitThen (next writer out) final) := by
  simp only [emitThen, Std.bind_assoc]
  congr 1
  funext result
  obtain ⟨status, writer, out⟩ := result
  cases status with
  | Ok value => simp [branch_ok]
  | Err error => simp [branch_error, residual_error]

private def innerLoop (input : Slice U8) (nodes : Slice sf.Node) : EmitChainLoop :=
  fun writer out first left => sf.serialize.emit_inner_loop input nodes writer out first left

private def space (writer : sf.payload.Writer) (out : Slice U8) : EmitResult := writer.push out 32#u8

private theorem inner_loop_step (input : Slice U8) (nodes : Slice sf.Node)
    (writer : sf.payload.Writer) (out : Slice U8) (index : Usize) (node : sf.Node)
    (left remaining : Usize) (bare : sf.Bare)
    (live : index ≠ sf.NONE) (enough : left ≠ 0#usize)
    (found : nodes.val[index.val]? = some node) (kind : node.value = .Item bare)
    (decremented : left - 1#usize = Result.ok remaining) :
    innerLoop input nodes writer out index left =
      emitThen (sf.serialize.emit_member input nodes writer out node)
        (emitChainRest (innerLoop input nodes) space node.next remaining) := by
  have emitMember : sf.serialize.emit_member input nodes writer out node =
      emitThen (sf.serialize.emit_bare input writer out bare)
        (fun next after => sf.serialize.emit_params input nodes next after node.params) := by
    rw [emit_member_eq, kind]
  rw [emitMember, emit_then_assoc]
  have read := serialize_node_at nodes index node found
  have liveIndex : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
  unfold innerLoop at *
  rw [sf.serialize.emit_inner_loop]
  by_cases done : node.next = sf.NONE
  · simp [liveIndex, enough, decremented, read, branch_ok, kind, emitThen, emitChainRest, done]
    rfl
  · have liveNext : node.next.val ≠ sf.NONE.val := fun eq => done (UScalar.eq_imp _ _ eq)
    simp [liveIndex, enough, decremented, read, branch_ok, kind, emitThen, emitChainRest, done, liveNext, space]
    rfl

private theorem emit_inner_refines (input : Slice U8) (nodes : Slice sf.Node) (first : Usize)
    (items : List StructuredFields.Item) (parts : List (List Char))
    (model : NodeValues nodes (fun node value => ∃ index used,
      ItemNodeRepresents input used nodes index node value) first items)
    (serialized : items.mapM StructuredFields.serializeItem = some parts)
    (writer : sf.payload.Writer) (out : Slice U8)
    (room : writer.at.val + ('(' :: List.intercalate [' '] parts ++ [')']).length ≤ out.val.length) :
    Emits writer out ('(' :: List.intercalate [' '] parts ++ [')'])
      (sf.serialize.emit_inner input nodes writer out first) := by
  have emitsItems (next : sf.payload.Writer) (after : Slice U8)
      (spaceLeft : next.at.val + (List.intercalate [' '] parts ++ [')']).length ≤ after.val.length) :
      Emits next after (List.intercalate [' '] parts ++ [')'])
        (innerLoop input nodes next after first (Slice.len nodes)) := by
    apply emit_chain_refines nodes StructuredFields.serializeItem _ (innerLoop input nodes)
      (fun node writer out => sf.serialize.emit_member input nodes writer out node)
      space [' '] [')'] _ _ _ _ model next after parts serialized spaceLeft
    · intro node value wire writer out represented wireValue available
      obtain ⟨index, used, item⟩ := represented
      exact emit_item_refines input used nodes index node value wire item wireValue writer out available
    · intro writer out available
      exact emits_octet writer out 32#u8 (by simp only [List.length_singleton] at available; omega)
    · intro writer out left available
      have writes := emits_octet writer out 41#u8 (by simp only [List.length_singleton] at available; omega)
      unfold innerLoop
      rw [sf.serialize.emit_inner_loop]
      simpa [show charOf 41#u8 = ')' by rfl] using writes
    · intro writer out index node value left remaining live enough found represented decreased
      obtain ⟨_, _, bare, _, _, kind, _, _, _⟩ := represented
      exact inner_loop_step input nodes writer out index node left remaining bare live enough found kind decreased
  have opening : Emits writer out ['('] (writer.push out 40#u8) := by
    apply emits_octet
    simp only [List.length_cons, List.length_append] at room
    omega
  have run : sf.serialize.emit_inner input nodes writer out first =
      emitThen (writer.push out 40#u8) (fun next after => innerLoop input nodes next after first (Slice.len nodes)) := by
    rw [sf.serialize.emit_inner]
    rfl
  rw [run]
  exact emits_append writer out ['('] (List.intercalate [' '] parts ++ [')']) _ _ room opening emitsItems

/-- A represented member emits the RFC Item or Inner List, preserving
    member order, separators, and the final Parameter map. -/
theorem emit_member_refines (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (node : sf.Node) (value : StructuredFields.Member) (wire : List Char)
    (represented : MemberNodeRepresents input used nodes index node value)
    (serialized : StructuredFields.serializeMember value = some wire)
    (writer : sf.payload.Writer) (out : Slice U8)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    Emits writer out wire (sf.serialize.emit_member input nodes writer out node) := by
  cases value with
  | item item => exact emit_item_refines input used nodes index node item wire represented serialized writer out room
  | inner items parameters =>
    obtain ⟨itemEnd, last, params, kind, _, children, paramStart, paramModel⟩ := represented
    have itemChain := arena_chain_values children
    unfold StructuredFields.serializeMember at serialized
    obtain ⟨parts, encodedParts, tail⟩ := Option.bind_eq_some_iff.mp serialized
    obtain ⟨paramWire, encodedParams, shape⟩ := Option.bind_eq_some_iff.mp tail
    let body := '(' :: List.intercalate [' '] parts ++ [')']
    have wireEq : body ++ paramWire = wire := by
      simpa [body, List.cons_append, List.append_assoc] using Option.some.inj shape
    have run : sf.serialize.emit_member input nodes writer out node =
        emitThen (sf.serialize.emit_inner input nodes writer out node.children)
          (fun next after => sf.serialize.emit_params input nodes next after node.params) := by
      rw [emit_member_eq, kind]
    rw [run, ← wireEq]
    rw [← wireEq] at room
    apply emits_append writer out body paramWire _ _ room
    · apply emit_inner_refines input nodes node.children items parts itemChain encodedParts writer out
      change writer.at.val + body.length ≤ out.val.length
      simp only [List.length_append] at room
      omega
    · intro next after enough
      rw [paramStart]
      exact emit_parameters_refines input next after used nodes _ _ params parameters paramWire
        paramModel encodedParams enough

theorem emit_inner_eq (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) :
    sf.serialize.emit_inner input nodes w o index =
      emitThen (w.push o 40#u8) (fun w o =>
        sf.serialize.emit_inner_loop input nodes w o index (Slice.len nodes)) := by
  rw [sf.serialize.emit_inner]; rfl

theorem emit_inner_loop_none (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (left : Usize) :
    sf.serialize.emit_inner_loop input nodes w o sf.NONE left = w.push o 41#u8 := by
  rw [sf.serialize.emit_inner_loop]; simp

theorem emit_inner_loop_zero (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) (live : index ≠ sf.NONE) :
    sf.serialize.emit_inner_loop input nodes w o index 0#usize = .ok (.Err .Syntax, w, o) := by
  have ne : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
  rw [sf.serialize.emit_inner_loop]; simp [ne]

theorem emit_inner_loop_step (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index left rest : Usize)
    (live : index ≠ sf.NONE) (nz : left ≠ 0#usize) (dec : left - 1#usize = Result.ok rest) :
    sf.serialize.emit_inner_loop input nodes w o index left = (do
      let found ← sf.serialize.node_at nodes index
      let branch ← core.result.Result.Insts.CoreOpsTry.branch found
      match branch with
      | .Continue node =>
        match node.value with
        | .Item bare =>
          emitThen (sf.serialize.emit_bare input w o bare) (fun w o =>
            emitThen (sf.serialize.emit_params input nodes w o node.params) (fun w o =>
              if node.next = sf.NONE then sf.serialize.emit_inner_loop input nodes w o node.next rest
              else emitThen (w.push o 32#u8) (fun w o =>
                sf.serialize.emit_inner_loop input nodes w o node.next rest)))
        | _ => .ok (.Err .Syntax, w, o)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame sf.Error) residual
        .ok (error, w, o)) := by
  have test : (index != sf.NONE) = true := by simpa using live
  rw [sf.serialize.emit_inner_loop]
  simp only [test, ↓reduceIte, nz, dec, bind_ok]
  congr 1; funext found; congr 1; funext branch
  cases branch with
  | Break => rfl
  | Continue node =>
    dsimp only
    rcases node with ⟨value, key, children, params, next⟩
    dsimp only
    cases value with
    | Item bare =>
      by_cases last : next = sf.NONE <;> simp [last, emitThen] <;> rfl
    | _ => rfl

end HttpsigInterface
