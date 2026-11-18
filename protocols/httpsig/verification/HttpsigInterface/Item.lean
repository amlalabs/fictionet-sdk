module

public import HttpsigInterface.Bare
public import HttpsigInterface.ParameterArena
public import HttpsigInterface.ReaderWork

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The Item payload and its Parameters occupy the interval beginning at the
    Item slot and ending at the used cursor. Its enclosing collection owns
    the root node's key and sibling link. -/
def ItemNodeRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (index : Usize)
    (node : sf.Node) (item : StructuredFields.Item) : Prop :=
  ∃ wire chain,
    BareRepresents input wire item.bare ∧
    node.value = .Item wire ∧ node.children = sf.NONE ∧ node.params = chain.first ∧
    ConcreteParameterArena (BareRepresents input) input (index.val + 1) (nodes.val.take (index.val + 1))
      used nodes chain item.parameters

/-- A standalone Item starts with no key or sibling link. -/
def ItemRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (index : Usize)
    (item : StructuredFields.Item) : Prop :=
  ∃ node, nodes.val[index.val]? = some node ∧ node.key = sf.Span.EMPTY ∧ node.next = sf.NONE ∧
    ItemNodeRepresents input used nodes index node item

theorem item_node_congr (input : Slice U8) (used : Usize) (nodes out : Slice sf.Node)
    (index : Usize) (node newNode : sf.Node) (item : StructuredFields.Item)
    (model : ItemNodeRepresents input used nodes index node item)
    (value : newNode.value = node.value) (children : newNode.children = node.children)
    (params : newNode.params = node.params)
    (agrees : ∀ i, index.val < i → i < used.val → out.val[i]? = nodes.val[i]?) :
    ItemNodeRepresents input used out index newNode item := by
  obtain ⟨wire, chain, bare, payload, noChildren, head, model⟩ := model
  exact ⟨wire, chain, bare, value.trans payload, children.trans noChildren,
    params.trans head, concrete_parameter_congr _ _ _ _ _ _ _ _ model
      fun i lo hi => agrees i (by omega) hi⟩

theorem item_node_in_bounds (model : ItemNodeRepresents input used nodes index node item) :
    index.val < used.val := by
  obtain ⟨_, _, _, _, _, _, bound, _⟩ := model
  omega

/-- The translated Item reader consumes the RFC Item prefix with bounded
    resource usage, or reports the grammar or arena failure. -/
def ItemRefines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) : Prop :=
  ∃ result next out, sf.Reader.item reader input nodes = .ok (result, next, out) ∧
    reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
    reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
    out.val.length = nodes.val.length ∧
    next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
    HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
    (result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
      match StructuredFields.item ((input.val.drop reader.at.val).map charOf) with
      | none => result = .Err .Syntax
      | some (item, tail) =>
        result = .Ok reader.used ∧ ItemRepresents input next.used out reader.used item ∧
          reader.at.val < next.at.val ∧ (input.val.drop next.at.val).map charOf = tail ∧
          out.val.take reader.used.val = nodes.val.take reader.used.val)

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_error {α : Type} (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err error) =
      .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) error)
  exact run

private theorem residual_error (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) error error rfl)
  exact run

private def itemNode (wire : sf.Bare) : sf.Node :=
  ⟨.Item wire, sf.Span.EMPTY, sf.NONE, sf.NONE, sf.NONE⟩

theorem item_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    ItemRefines input reader nodes := by
  obtain ⟨result, afterBare, read, low, high, kept, matchesBare⟩ := bare_refines input reader cursor
  have keptSlots : afterBare.used.val ≤ nodes.val.length := by simpa [kept] using arena
  cases bare : StructuredFields.bare ((input.val.drop reader.at.val).map charOf) with
  | none =>
    rw [bare] at matchesBare
    refine ⟨.Err .Syntax, afterBare, nodes, ?_, low, high, by simp [kept], keptSlots, rfl, by rw [kept]; omega,
      .skipped low, .inr ?_⟩
    · simp [sf.Reader.item, read, matchesBare, bind_ok, branch_error, residual_error]
    · rw [StructuredFields.item, bare]
      rfl
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [bare] at matchesBare
    obtain ⟨wire, rfl, semantic, suffix⟩ := matchesBare
    have progressed := bare_success_progress input reader afterBare wire cursor read
    let node := itemNode wire
    have create : sf.Node.new (.Item wire) = .ok node := rfl
    have push := push_capacity afterBare nodes node
    by_cases room : afterBare.used.val < nodes.val.length
    · rw [ite_eq_left room] at push
      obtain ⟨afterPush, pushed, stored, pushAt, grew, pushBounds, pushedSize, update⟩ := push
      have startParams : afterPush.at.val ≤ input.val.length := by simpa only [pushAt] using high
      have paramsRoom : afterPush.used.val ≤ pushed.val.length := by rw [pushedSize]; exact pushBounds
      let floor := reader.used.val + 1
      let saved := pushed.val.take floor
      let model := ConcreteParameterArena (BareRepresents input) input floor saved
      have rootCovered : reader.used.val < floor := by simp [floor]
      have floorEq : floor = afterPush.used.val := by rw [grew, kept]
      have empty : model afterPush.used pushed ⟨sf.NONE, sf.NONE⟩ [] :=
        concrete_parameter_empty _ _ _ _ _ floorEq.le
      obtain ⟨paramsResult, next, beforeLink, _, paramsRun, paramsLow, paramsHigh, used, bounded, size,
        parameterCredit, trace, outcome⟩ :=
        params_refines _ model input (bare_refines input) trivial
          (concrete_parameter_insertion _ _ _ _) afterPush pushed startParams paramsRoom empty
      have rootIndex : afterBare.used = reader.used := kept
      have nextLow : reader.at.val ≤ next.at.val := by
        rw [pushAt] at paramsLow
        exact low.trans paramsLow
      have progress : reader.at.val < next.at.val := by
        rw [pushAt] at paramsLow
        exact progressed.trans_le paramsLow
      have arenaLow : reader.used.val ≤ next.used.val := by rw [← floorEq] at used; omega
      have sameSize := size.trans pushedSize
      have work : HasParameterWork input nodes.val.length reader.at.val next.at.val :=
        (HasParameterWork.skipped (show reader.at.val ≤ afterPush.at.val by rwa [pushAt])).append
          (HasParameterWork.parameters trace pushedSize)
      have credit : next.used.val + reader.at.val ≤ reader.used.val + next.at.val := by
        rw [pushAt, ← floorEq] at parameterCredit
        dsimp [floor] at parameterCredit
        omega
      have sameRFC : StructuredFields.item ((input.val.drop reader.at.val).map charOf) =
          (do
            let (parameters, rest) ← StructuredFields.parameters (tail.length + 1) [] tail
            some (⟨value, parameters⟩, rest)) := by
        rw [StructuredFields.item, bare]
        rfl
      rw [pushAt, suffix] at outcome
      rcases outcome with ⟨cap, full⟩ | modelOutcome
      · refine ⟨.Err .Capacity, next, beforeLink, ?_, nextLow, paramsHigh, arenaLow, bounded, sameSize, credit,
          work, .inl ⟨rfl, full.trans pushedSize⟩⟩
        simp [sf.Reader.item, read, create, stored, paramsRun, cap, bind_ok, branch_ok,
          branch_error, residual_error]
      · cases params : StructuredFields.parameters (tail.length + 1) [] tail with
        | none =>
          rw [params] at modelOutcome
          refine ⟨.Err .Syntax, next, beforeLink, ?_, nextLow, paramsHigh, arenaLow, bounded, sameSize,
            credit, work, .inr ?_⟩
          · simp [sf.Reader.item, read, create, stored, paramsRun, modelOutcome, bind_ok, branch_ok,
              branch_error, residual_error]
          · rw [sameRFC, params]
            rfl
        | some pair =>
          obtain ⟨values, rest⟩ := pair
          rw [params] at modelOutcome
          obtain ⟨chain, ok, represented, after⟩ := modelOutcome
          have savedEq : beforeLink.val.take floor = pushed.val.take floor := represented.2.1
          have lookup := congrArg (fun xs : List sf.Node => xs[reader.used.val]?) savedEq
          rw [List.getElem?_take_of_lt rootCovered, List.getElem?_take_of_lt rootCovered, update,
            rootIndex, List.getElem?_set_self (by simpa only [kept] using room)] at lookup
          have validSlot := (List.getElem?_eq_some_iff.mp lookup).choose
          obtain ⟨⟨existing, back⟩, readSlot, fromArena, backEq⟩ :=
            returns (Slice.index_mut_usize_spec beforeLink reader.used validSlot)
          have sameNode : existing = node := by
            rw [fromArena]
            exact (List.getElem?_eq_some_iff.mp lookup).choose_spec
          let linked := { node with params := chain.first }
          let out := beforeLink.set reader.used linked
          have sizeOut : out.val.length = beforeLink.val.length := by simp [out]
          refine ⟨.Ok reader.used, next, out, ?_, nextLow, paramsHigh, arenaLow,
            by simpa only [sizeOut] using bounded, sizeOut.trans sameSize, credit, work, .inr ?_⟩
          · simp [sf.Reader.item, read, create, stored, paramsRun, ok, readSlot, sameNode, backEq,
              linked, out, kept, bind_ok, branch_ok]
          · rw [sameRFC, params]
            refine ⟨rfl, ⟨linked, ?_, rfl, rfl, wire, chain, semantic, rfl, rfl, rfl, ?_⟩,
              progress, after, ?_⟩
            · simp only [out, Slice.set_val_eq, List.getElem?_set_self validSlot]
            · exact concrete_parameter_set_prefix _ _ _ _ _ _ _ _ _ _ represented rootCovered
            · have shorter := congrArg (List.take reader.used.val) savedEq
              simp only [List.take_take, show min reader.used.val floor = reader.used.val by
                simp [floor]] at shorter
              simp [out, List.take_set_of_le, shorter, update, rootIndex]
    · rw [ite_eq_right room] at push
      have full : afterBare.used.val = nodes.val.length := by omega
      refine ⟨.Err .Capacity, afterBare, nodes, ?_, low, high, by simp [kept], keptSlots, rfl, by rw [kept]; omega,
        .skipped low, .inl ⟨rfl, full⟩⟩
      simp [sf.Reader.item, read, create, push, bind_ok, branch_ok, branch_error, residual_error]

end HttpsigInterface
