module

public import HttpsigProofs.Lemmas.RoundTrip
import all HttpsigProofs.Lemmas.MemberWrite
import all FictionetProtoHttpsig.Groups.sf_serialize_node_at
import FictionetProtoHttpsig.Groups.sf_serialize_emit_collection_loop
import FictionetProtoHttpsig.Groups.sf_serialize_emit_dict_member
import FictionetProtoHttpsig.Groups.sf_serialize_emit_inner_loop
import FictionetProtoHttpsig.Groups.sf_serialize_emit_member
import FictionetProtoHttpsig.Groups.sf_serialize_emit_params_loop
import FictionetProtoHttpsig.Groups.sf_serialize_write_node
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_collection_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_dict_member
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_inner_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_member
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_params_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_write_node

public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Erasing the charge leaves the translated result, including any buffer
    changes before a refusal. Charges bound control-flow iterations and octet
    operations, with a fixed allowance for straight-line operations. -/
structure WriterRun where
  result : EmitResult
  work : Nat

private def charge (result : EmitResult) (work : Nat) : WriterRun := ⟨result, work⟩

private def addWork (run : WriterRun) (work : Nat) : WriterRun :=
  ⟨run.result, run.work + work⟩

private def thenWork (first : WriterRun) (next : sf.payload.Writer → Slice U8 → WriterRun) :
    WriterRun :=
  ⟨emitThen first.result (fun w o => (next w o).result),
    first.work + match first.result.match with
      | .ok (.Ok _, w, o) => (next w o).work
      | _ => 0⟩

private theorem thenWork_bound (first : WriterRun) (next : sf.payload.Writer → Slice U8 → WriterRun)
    (budget : Nat) (fits : ∀ w o, (next w o).work ≤ budget) :
    (thenWork first next).work ≤ first.work + budget := by
  apply Nat.add_le_add_left
  split
  · apply fits
  · exact Nat.zero_le _

private def halt (writer : sf.payload.Writer) (out : Slice U8) : EmitResult :=
  .ok (.Err .Syntax, writer, out)

private def withNode (nodes : Slice sf.Node) (index : Usize)
    (writer : sf.payload.Writer) (out : Slice U8) (next : sf.Node → WriterRun) : WriterRun :=
  ⟨(do
    let read ← sf.serialize.node_at nodes index
    let branch ← core.result.Result.Insts.CoreOpsTry.branch read
    match branch with
    | .Continue node => (next node).result
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame sf.Error) residual
      .ok (error, writer, out)),
   match (sf.serialize.node_at nodes index).match with
   | .ok (.Ok node) => (next node).work
   | _ => 0⟩

private theorem withNode_bound (nodes : Slice sf.Node) (index : Usize) (writer : sf.payload.Writer)
    (out : Slice U8) (next : sf.Node → WriterRun) (budget : Nat)
    (fits : ∀ node, (next node).work ≤ budget) :
    (withNode nodes index writer out next).work ≤ budget := by
  unfold withNode
  dsimp only
  split
  · apply fits
  · exact Nat.zero_le _

private abbrev WriteStep := sf.payload.Writer → Slice U8 → sf.Node → WriterRun

private def walkWork (nodes : Slice sf.Node) (step : WriteStep)
    (finish : sf.payload.Writer → Slice U8 → WriterRun) (fuel : Nat)
    (writer : sf.payload.Writer) (out : Slice U8) (index : Usize) : WriterRun :=
  if index = sf.NONE then finish writer out
  else match fuel with
    | 0 => charge (halt writer out) 1
    | fuel + 1 => addWork (withNode nodes index writer out fun node =>
        thenWork (step writer out node) (fun w o => walkWork nodes step finish fuel w o node.next)) 1

private theorem walkWork_bound (nodes : Slice sf.Node) (step : WriteStep)
    (finish : sf.payload.Writer → Slice U8 → WriterRun) (stepBudget finishBudget : Nat)
    (stepFits : ∀ w o node, (step w o node).work ≤ stepBudget)
    (finishFits : ∀ w o, (finish w o).work ≤ finishBudget) (fuel : Nat)
    (writer : sf.payload.Writer) (out : Slice U8) (index : Usize) :
    (walkWork nodes step finish fuel writer out index).work ≤
      fuel * (stepBudget + 1) + (finishBudget + 1) := by
  induction fuel generalizing writer out index with
  | zero =>
    rw [walkWork]
    split
    · have := finishFits writer out
      omega
    · simp [charge]
  | succ fuel ih =>
    rw [walkWork]
    split
    · have := finishFits writer out
      omega
    · dsimp only [addWork]
      have visits := withNode_bound nodes index writer out _
        (stepBudget + (fuel * (stepBudget + 1) + (finishBudget + 1))) fun node =>
          (thenWork_bound (step writer out node) _ _ fun w o => ih w o node.next).trans
            (Nat.add_le_add_right (stepFits writer out node) _)
      rw [Nat.succ_mul]
      omega

private theorem walkWork_erases (nodes : Slice sf.Node) (step : WriteStep)
    (finish : sf.payload.Writer → Slice U8 → WriterRun) (loop : EmitChainLoop)
    (stop : ∀ w o left, loop w o sf.NONE left = (finish w o).result)
    (empty : ∀ w o index, index ≠ sf.NONE → loop w o index 0#usize = halt w o)
    (more : ∀ w o index left rest, index ≠ sf.NONE → left ≠ 0#usize →
      left - 1#usize = Result.ok rest →
      loop w o index left = (withNode nodes index w o fun node =>
        thenWork (step w o node) (fun w o => charge (loop w o node.next rest) 0)).result)
    (fuel : Nat) (w : sf.payload.Writer) (o : Slice U8) (index left : Usize)
    (width : left.val = fuel) :
    (walkWork nodes step finish fuel w o index).result = loop w o index left := by
  induction fuel generalizing w o index left with
  | zero =>
    rw [walkWork]
    by_cases done : index = sf.NONE
    · subst index
      simpa using (stop w o left).symm
    · have zero : left = 0#usize := UScalar.eq_imp _ _ width
      simpa [done, zero, charge] using (empty w o index done).symm
  | succ fuel ih =>
    rw [walkWork]
    by_cases done : index = sf.NONE
    · subst index
      simpa using (stop w o left).symm
    · have nz : left ≠ 0#usize := by intro zero; simp [zero] at width
      have positive : 1 ≤ left.val := by omega
      obtain ⟨rest, dec, size⟩ :=
        returns (Usize.sub_spec (x := left) (y := 1#usize) (by simpa using positive))
      have remaining : rest.val = fuel := by simp at size; omega
      rw [ite_eq_right done, more w o index left rest done nz dec]
      simp only [addWork, withNode, thenWork, charge, ih _ _ _ _ remaining]

private def stopped (w : sf.payload.Writer) (o : Slice U8) : WriterRun :=
  charge (.ok (.Ok (), w, o)) 1

private def pushWork (byte : U8) (w : sf.payload.Writer) (o : Slice U8) : WriterRun :=
  charge (w.push o byte) 2

private def spanWidth (input : Slice U8) (span : sf.Span) : Nat :=
  match (sf.Span.of span input).match with
  | .ok (.Ok source) => source.val.length
  | _ => 0

private theorem span_width_bound (input : Slice U8) (span : sf.Span) :
    spanWidth input span ≤ input.val.length := by
  have run := span_bounds span input
  unfold spanWidth
  split at run
  · rename_i valid
    obtain ⟨source, selected, _, width⟩ := run
    simp only [selected, Result.match.ok, width]
    exact (Nat.sub_le _ _).trans valid.2
  · simp [run]

private def withKey (input : Slice U8) (key : sf.Span) (w : sf.payload.Writer) (o : Slice U8) :
    WriterRun :=
  charge (do
    let read ← sf.Span.of key input
    let branch ← core.result.Result.Insts.CoreOpsTry.branch read
    match branch with
    | .Continue source => sf.serialize.emit_key w o source
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame sf.Error) residual
      .ok (error, w, o)) (2 * spanWidth input key + 4)

private theorem withKey_bound (input : Slice U8) (key : sf.Span) (w : sf.payload.Writer)
    (o : Slice U8) : (withKey input key w o).work ≤ 2 * input.val.length + 4 := by
  have width := span_width_bound input key
  simp only [withKey, charge]
  omega

private theorem withKey_erases (input : Slice U8) (key : sf.Span) (w : sf.payload.Writer)
    (o : Slice U8) (next : sf.payload.Writer → Slice U8 → EmitResult) :
    emitThen (withKey input key w o).result next = (do
      let read ← sf.Span.of key input
      let branch ← core.result.Result.Insts.CoreOpsTry.branch read
      match branch with
      | .Continue source => emitThen (sf.serialize.emit_key w o source) next
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame sf.Error) residual
        .ok (error, w, o)) := by
  simp only [withKey, charge, emitThen, Std.bind_assoc]
  congr 1
  funext read
  congr 1
  funext branch
  cases branch with
  | Continue => rfl
  | Break residual =>
    cases residual with
    | Ok impossible => exact nomatch impossible
    | Err => simp [branch_error, residual_error]

/-- Charge for payload inspection, conversion, and output operations. The
    allowance covers both a validating scan and a writing pass where present.
    Numeric formatting uses two bounded digit loops and fixed punctuation. -/
private def bareBudget (input : Slice U8) : Nat := 8 * input.val.length + 64

private def bareWork (input : Slice U8) (bare : sf.Bare) : Nat :=
  match bare with
  | .String span | .Token span | .Bytes span | .Display span => 8 * spanWidth input span + 64
  | _ => 64

private theorem bare_work_bound (input : Slice U8) (bare : sf.Bare) :
    bareWork input bare ≤ bareBudget input := by
  unfold bareWork bareBudget
  split <;> (try exact Nat.le_add_left _ _)
  all_goals
    rename_i span
    have width := span_width_bound input span
    omega

private def parameterStep (input : Slice U8) : WriteStep := fun w o node =>
  match node.value with
  | .Item bare =>
    thenWork (pushWork 59#u8 w o) (fun w o =>
      thenWork (withKey input node.key w o) (fun w o =>
        charge (sf.serialize.emit_param_value input w o bare) (bareWork input bare + 2)))
  | _ => charge (halt w o) 1

private def parameterWork (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) : WriterRun :=
  walkWork nodes (parameterStep input) stopped nodes.val.length w o index

private theorem parameter_step_bound (input : Slice U8) (w : sf.payload.Writer) (o : Slice U8)
    (node : sf.Node) : (parameterStep input w o node).work ≤ 10 * input.val.length + 72 := by
  unfold parameterStep
  split
  · rename_i bare _
    refine (thenWork_bound (pushWork 59#u8 w o) _ (10 * input.val.length + 70) ?_).trans ?_
    · intro w o
      refine (thenWork_bound (withKey input node.key w o)
        (fun w o => charge (sf.serialize.emit_param_value input w o bare) (bareWork input bare + 2))
        (bareBudget input + 2) (fun _ _ => Nat.add_le_add_right (bare_work_bound input bare) _)).trans ?_
      have key := withKey_bound input node.key w o
      unfold bareBudget
      omega
    · simp [pushWork, charge]; omega
  · simp [charge]

private def parameterBudget (input : Slice U8) (nodes : Slice sf.Node) : Nat :=
  nodes.val.length * (10 * input.val.length + 73) + 2

private theorem parameter_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) :
    (parameterWork input nodes w o index).work ≤ parameterBudget input nodes :=
  walkWork_bound nodes (parameterStep input) stopped (10 * input.val.length + 72) 1
    (parameter_step_bound input) (fun _ _ => Nat.le_refl _) _ w o index

private theorem parameter_work_erases (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) :
    (parameterWork input nodes w o index).result = sf.serialize.emit_params input nodes w o index := by
  unfold parameterWork
  rw [sf.serialize.emit_params]
  apply walkWork_erases (loop := sf.serialize.emit_params_loop input nodes)
  · intro w o left
    rw [sf.serialize.emit_params_loop]
    simp [stopped, charge]
  · intro w o index live
    have ne : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
    rw [sf.serialize.emit_params_loop]
    simp [ne, halt]
  · intro w o index left rest live nz dec
    have test : (index != sf.NONE) = true := by simpa using live
    rw [sf.serialize.emit_params_loop]
    simp only [test, ↓reduceIte, nz, dec, bind_ok, withNode]
    congr 1
    funext found
    congr 1
    funext branch
    cases branch with
    | Break => rfl
    | Continue node =>
      cases eq : node.value <;> simp only [parameterStep, eq, halt, charge, thenWork, pushWork]
      all_goals try (solve | simp [emitThen, branch_error, residual_error])
      simp only [emit_then_assoc]
      simp only [withKey_erases]
      simp only [emitThen]
      rfl
  · simp

private def beforeNext (run : WriterRun) (sep : sf.payload.Writer → Slice U8 → WriterRun)
    (index : Usize) : WriterRun :=
  thenWork run (fun w o => if index = sf.NONE then charge (.ok (.Ok (), w, o)) 0 else sep w o)

private def innerStep (input : Slice U8) (nodes : Slice sf.Node) : WriteStep := fun w o node =>
  match node.value with
  | .Item bare => beforeNext
      (thenWork (charge (sf.serialize.emit_bare input w o bare) (bareWork input bare))
        (fun w o => parameterWork input nodes w o node.params))
      (pushWork 32#u8) node.next
  | _ => charge (halt w o) 1

private def innerWork (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) : WriterRun :=
  thenWork (pushWork 40#u8 w o) (fun w o =>
    walkWork nodes (innerStep input nodes) (pushWork 41#u8) nodes.val.length w o index)

private theorem beforeNext_bound (run : WriterRun) (sep : sf.payload.Writer → Slice U8 → WriterRun)
    (index : Usize) (budget : Nat) (fits : ∀ w o, (sep w o).work ≤ budget) :
    (beforeNext run sep index).work ≤ run.work + budget := by
  apply thenWork_bound
  intro w o
  split
  · exact Nat.zero_le _
  · apply fits

private theorem inner_step_bound (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (innerStep input nodes w o node).work ≤ bareBudget input + parameterBudget input nodes + 2 := by
  unfold innerStep
  split
  · rename_i bare _
    apply (beforeNext_bound _ _ _ 2 (fun _ _ => Nat.le_refl _)).trans
    apply Nat.add_le_add_right
    exact (thenWork_bound _ _ _ fun w o => parameter_work_bound input nodes w o node.params).trans
      (Nat.add_le_add_right (bare_work_bound input bare) _)
  · simp [charge, bareBudget]

private def innerBudget (input : Slice U8) (nodes : Slice sf.Node) : Nat :=
  2 + (nodes.val.length * (bareBudget input + parameterBudget input nodes + 2 + 1) + 3)

private theorem inner_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) :
    (innerWork input nodes w o index).work ≤ innerBudget input nodes := by
  apply thenWork_bound
  intro w o
  exact walkWork_bound nodes (innerStep input nodes) (pushWork 41#u8) _ 2
    (inner_step_bound input nodes) (fun _ _ => Nat.le_refl _) _ w o index

private theorem beforeNext_erases (run : WriterRun) (sep : sf.payload.Writer → Slice U8 → WriterRun)
    (index : Usize) (finish : sf.payload.Writer → Slice U8 → EmitResult) :
    emitThen (beforeNext run sep index).result finish = emitThen run.result (fun w o =>
      if index = sf.NONE then finish w o else emitThen (sep w o).result finish) := by
  simp only [beforeNext, thenWork, emit_then_assoc]
  congr 1
  funext w o
  split <;> simp [charge, emitThen, branch_ok]

private theorem inner_work_erases (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (index : Usize) :
    (innerWork input nodes w o index).result = sf.serialize.emit_inner input nodes w o index := by
  unfold innerWork
  rw [sf.serialize.emit_inner]
  change emitThen (w.push o 40#u8) _ = emitThen (w.push o 40#u8) _
  congr 1
  funext w o
  apply walkWork_erases (loop := sf.serialize.emit_inner_loop input nodes)
  · intro w o left
    rw [sf.serialize.emit_inner_loop]
    simp [pushWork, charge]
  · intro w o index live
    have ne : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
    rw [sf.serialize.emit_inner_loop]
    simp [ne, halt]
  · intro w o index left rest live nz dec
    have test : (index != sf.NONE) = true := by simpa using live
    rw [sf.serialize.emit_inner_loop]
    simp only [test, ↓reduceIte, nz, dec, bind_ok, withNode]
    congr 1
    funext found
    congr 1
    funext branch
    cases branch with
    | Break => rfl
    | Continue node =>
      cases eq : node.value <;> simp only [innerStep, eq, halt, charge, thenWork]
      all_goals try (solve | simp [emitThen, branch_error, residual_error])
      rw [beforeNext_erases, emit_then_assoc]
      simp only [parameter_work_erases]
      by_cases last : node.next = sf.NONE
      · simp [last, emitThen]; rfl
      · simp [last, pushWork, charge, emitThen]; rfl
  · simp

private def memberWork (input : Slice U8) (nodes : Slice sf.Node) : WriteStep := fun w o node =>
  match node.value with
  | .Item bare => thenWork (charge (sf.serialize.emit_bare input w o bare) (bareWork input bare))
      (fun w o => parameterWork input nodes w o node.params)
  | .InnerList => thenWork (innerWork input nodes w o node.children)
      (fun w o => parameterWork input nodes w o node.params)
  | _ => charge (halt w o) 1

private def memberBudget (input : Slice U8) (nodes : Slice sf.Node) : Nat :=
  innerBudget input nodes + bareBudget input + parameterBudget input nodes

private theorem member_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (memberWork input nodes w o node).work ≤ memberBudget input nodes := by
  unfold memberWork
  split
  · rename_i bare _
    have bound := thenWork_bound (charge (sf.serialize.emit_bare input w o bare) (bareWork input bare))
      _ _ (fun w o => parameter_work_bound input nodes w o node.params)
    have bare := bare_work_bound input bare
    exact bound.trans (by simp only [charge, memberBudget]; omega)
  · have bound := thenWork_bound (innerWork input nodes w o node.children) _ _
      (fun w o => parameter_work_bound input nodes w o node.params)
    have inner := inner_work_bound input nodes w o node.children
    exact bound.trans (by unfold memberBudget; omega)
  · simp [charge, memberBudget, innerBudget]; omega

private theorem member_work_erases (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (memberWork input nodes w o node).result = sf.serialize.emit_member input nodes w o node := by
  cases h : node.value <;>
    simp [memberWork, sf.serialize.emit_member, h, thenWork, charge, halt, emitThen,
      inner_work_erases, parameter_work_erases] <;> rfl

private def dictPayloadWork (input : Slice U8) (nodes : Slice sf.Node) (node : sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) : WriterRun :=
  match node.value with
  | .Item (.Boolean .True) => parameterWork input nodes w o node.params
  | _ => thenWork (pushWork 61#u8 w o) (fun w o => memberWork input nodes w o node)

private def dictWork (input : Slice U8) (nodes : Slice sf.Node) : WriteStep := fun w o node =>
  thenWork (withKey input node.key w o) (dictPayloadWork input nodes node)

private def dictBudget (input : Slice U8) (nodes : Slice sf.Node) : Nat :=
  (2 * input.val.length + 4) + (2 + memberBudget input nodes)

private theorem dict_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (dictWork input nodes w o node).work ≤ dictBudget input nodes := by
  unfold dictWork dictBudget
  refine (thenWork_bound _ _ (2 + memberBudget input nodes) ?_).trans
    (Nat.add_le_add_right (withKey_bound input node.key w o) _)
  intro w o
  unfold dictPayloadWork
  split
  · have bound := parameter_work_bound input nodes w o node.params
    unfold memberBudget
    omega
  · exact thenWork_bound _ _ _ fun w o => member_work_bound input nodes w o node

private theorem dict_work_erases (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (dictWork input nodes w o node).result = sf.serialize.emit_dict_member input nodes w o node := by
  simp only [dictWork, thenWork, withKey_erases, sf.serialize.emit_dict_member]
  congr 1
  funext read
  congr 1
  funext branch
  cases branch with
  | Break => rfl
  | Continue source =>
    cases h : node.value <;> try
      (simp [h, dictPayloadWork, thenWork, pushWork, charge, emitThen, member_work_erases]; rfl)
    case Item bare =>
      cases bare <;> try
        (simp [h, dictPayloadWork, thenWork, pushWork, charge, emitThen, member_work_erases]; rfl)
      case Boolean truth =>
        cases truth <;>
          simp [h, dictPayloadWork, thenWork, pushWork, charge, emitThen, member_work_erases,
            parameter_work_erases] <;> rfl

private def commaWork (w : sf.payload.Writer) (o : Slice U8) : WriterRun :=
  charge (w.copy o (Array.to_slice (Array.make 2#usize [44#u8, 32#u8]))) 3

private def collectionStep (input : Slice U8) (nodes : Slice sf.Node) (kind : sf.Value) : WriteStep :=
  fun w o node =>
    match kind with
    | .List => beforeNext (memberWork input nodes w o node) commaWork node.next
    | .Dictionary => beforeNext (dictWork input nodes w o node) commaWork node.next
    | _ => charge (halt w o) 1

private def collectionWork (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) : WriterRun :=
  walkWork nodes (collectionStep input nodes node.value) stopped nodes.val.length w o node.children

private def collectionBudget (input : Slice U8) (nodes : Slice sf.Node) : Nat :=
  nodes.val.length * (dictBudget input nodes + 3 + 1) + 2

private theorem collection_step_bound (input : Slice U8) (nodes : Slice sf.Node) (kind : sf.Value)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (collectionStep input nodes kind w o node).work ≤ dictBudget input nodes + 3 := by
  unfold collectionStep
  split
  · have visits := beforeNext_bound (memberWork input nodes w o node) commaWork node.next 3
      (fun _ _ => Nat.le_refl _)
    have member := member_work_bound input nodes w o node
    exact visits.trans (by unfold dictBudget; omega)
  · exact (beforeNext_bound _ _ _ 3 (fun _ _ => Nat.le_refl _)).trans
      (Nat.add_le_add_right (dict_work_bound input nodes w o node) _)
  · simp [charge, dictBudget]

private theorem collection_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (collectionWork input nodes w o node).work ≤ collectionBudget input nodes :=
  walkWork_bound nodes (collectionStep input nodes node.value) stopped _ 1
    (collection_step_bound input nodes node.value) (fun _ _ => Nat.le_refl _) _ w o node.children

private theorem collection_work_erases (input : Slice U8) (nodes : Slice sf.Node)
    (w : sf.payload.Writer) (o : Slice U8) (node : sf.Node) :
    (collectionWork input nodes w o node).result = sf.serialize.emit_collection input nodes w o node := by
  unfold collectionWork
  rw [sf.serialize.emit_collection]
  apply walkWork_erases (loop := fun w o index left =>
    sf.serialize.emit_collection_loop input nodes w o node.value index left)
  · intro w o left
    rw [sf.serialize.emit_collection_loop]
    simp [stopped, charge]
  · intro w o index live
    have ne : index.val ≠ sf.NONE.val := fun eq => live (UScalar.eq_imp _ _ eq)
    rw [sf.serialize.emit_collection_loop]
    simp [ne, halt]
  · intro w o index left rest live nz dec
    have test : (index != sf.NONE) = true := by simpa using live
    rw [sf.serialize.emit_collection_loop]
    simp only [test, ↓reduceIte, nz, dec, bind_ok, withNode]
    congr 1
    funext found
    congr 1
    funext branch
    cases branch with
    | Break => rfl
    | Continue member =>
      cases node.value <;> simp only [collectionStep, halt, charge, thenWork]
      all_goals try (solve | simp [emitThen, branch_error, residual_error])
      all_goals
        rw [beforeNext_erases]
        by_cases last : member.next = sf.NONE
        · simp [last, emitThen, member_work_erases, dict_work_erases]; rfl
        · simp [last, commaWork, charge, lift, emitThen, member_work_erases, dict_work_erases]; rfl
  · simp

private def rootWork (input : Slice U8) (nodes : Slice sf.Node) (node : sf.Node)
    (out : Slice U8) : WriterRun :=
  let writer : sf.payload.Writer := ⟨0#usize⟩
  match node.value with
  | .List | .Dictionary => collectionWork input nodes writer out node
  | _ => memberWork input nodes writer out node

private def returnWritten (run : EmitResult) : Result (core.result.Result Usize sf.Error × Slice U8) := do
  let (status, writer, out) ← run
  let branch ← core.result.Result.Insts.CoreOpsTry.branch status
  match branch with
  | .Continue _ => .ok (.Ok writer.at, out)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) residual
    .ok (error, out)

/-- Measure the arena writer using the translated primitive emitters and
    bounded traversal of the arena. Each arena look-up charges one visit;
    primitive emitters are conservatively charged for full selected spans
    and fixed-width formatting, even if a buffer shortage stops them early. -/
def writeNodeWithWork (input : Slice U8) (nodes : Slice sf.Node) (index : Usize) (out : Slice U8) :
    Result (core.result.Result Usize sf.Error × Slice U8) × Nat :=
  ⟨(do
    let read ← sf.serialize.node_at nodes index
    let branch ← core.result.Result.Insts.CoreOpsTry.branch read
    match branch with
    | .Continue node => returnWritten (rootWork input nodes node out).result
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame sf.Error) residual
      .ok (error, out)),
   1 + match (sf.serialize.node_at nodes index).match with
     | .ok (.Ok node) => (rootWork input nodes node out).work
     | _ => 0⟩

/-- The budget allows one full arena traversal at each of the fixed
    collection, inner-list and parameter levels. This applies to raw arena
    slices, including shared subchains and cyclic links. -/
def writeNodeBudget (input : Slice U8) (nodes : Slice sf.Node) : Nat :=
  1 + (collectionBudget input nodes + memberBudget input nodes)

theorem write_node_budget_linear (input : Slice U8) (nodes : Slice sf.Node) :
    writeNodeBudget input nodes ≤ 256 * (nodes.val.length + 1) ^ 3 * (input.val.length + 1) := by
  unfold writeNodeBudget collectionBudget dictBudget memberBudget innerBudget parameterBudget bareBudget
  ring_nf
  omega

theorem write_node_work_bound (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (out : Slice U8) :
    let measured := writeNodeWithWork input nodes index out
    measured.1 = sf.serialize.write_node input nodes index out ∧
      measured.2 ≤ writeNodeBudget input nodes := by
  constructor
  · simp only [writeNodeWithWork, sf.serialize.write_node]
    congr 1
    funext read
    congr 1
    funext branch
    cases branch with
    | Break => rfl
    | Continue node =>
      cases kind : node.value <;>
        simp [rootWork, kind, returnWritten, collection_work_erases, member_work_erases] <;> rfl
  · unfold writeNodeWithWork writeNodeBudget
    dsimp only
    apply Nat.add_le_add_left
    split
    · rename_i node _
      unfold rootWork
      split
      · exact (collection_work_bound input nodes _ out node).trans (Nat.le_add_right _ _)
      · exact (collection_work_bound input nodes _ out node).trans (Nat.le_add_right _ _)
      · exact (member_work_bound input nodes _ out node).trans (Nat.le_add_left _ _)
    · exact Nat.zero_le _

/-- The measured writer terminates with the canonical output for a represented
    field when that output fits in the caller's buffer. -/
theorem represented_write_node_work_bound (input out : Slice U8) (used index : Usize)
    (nodes : Slice sf.Node) (field : StructuredFields.Field) (wire : List Char)
    (model : FieldRepresents input used nodes index field)
    (serialized : StructuredFields.serialize field = some wire) (room : wire.length ≤ out.val.length) :
    let measured := writeNodeWithWork input nodes index out
    (∃ written encoded octets, measured.1 = .ok (.Ok written, encoded) ∧
      written.val = wire.length ∧ octets.map charOf = wire ∧
      encoded.val = octets ++ out.val.drop octets.length) ∧
    measured.2 ≤ writeNodeBudget input nodes := by
  obtain ⟨erases, cost⟩ := write_node_work_bound input nodes index out
  exact ⟨erases.symm ▸ write_represented_field input out used index nodes field wire model serialized room, cost⟩

end HttpsigInterface
