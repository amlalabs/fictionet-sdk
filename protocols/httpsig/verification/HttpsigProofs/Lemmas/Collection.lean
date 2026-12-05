module

public import HttpsigProofs.Lemmas.DictionaryArena
public import StructuredFields.Ascii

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

private theorem branch_error {α : Type} (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err error) =
      .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) error)
  exact run

private theorem residual_error {α : Type} (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame sf.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame sf.Error) error error rfl)
  exact run

abbrev CollectionLoop :=
  sf.Reader → Slice sf.Node → sf.Chain →
    Result (core.result.Result Unit sf.Error × sf.Reader × Slice sf.Node)

abbrev CollectionArena (α : Type) := Usize → Slice sf.Node → sf.Chain → α → Prop

/-- RFC collection parsing admits empty field values before reading the first
    member. A comma inside a nonempty collection requires another member. -/
def collectionValues (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (fuel : Nat) (entries : σ) (wire : List Char) : Option σ :=
  if wire.isEmpty then some entries else StructuredFields.commaSeparated read insert fuel entries wire

/-- The exact List or Dictionary member scan and its resulting chain update. -/
inductive CollectionMemberScanRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (chain : sf.Chain) : sf.FieldKind → sf.Duplicates → core.result.Result Unit sf.Error →
      sf.Reader → Slice sf.Node → sf.Chain → Nat → Prop where
  | listRejected
      (run : sf.Reader.collection_member reader input nodes chain .List duplicates =
        .ok (.Err error, next, out, chain))
      (member : MemberScanRun input reader nodes (.Err error) next out scans) :
      CollectionMemberScanRun input reader nodes chain .List duplicates (.Err error) next out chain scans
  | listAccepted
      (run : sf.Reader.collection_member reader input nodes chain .List duplicates =
        .ok (.Ok (), next, out, linked))
      (member : MemberScanRun input reader nodes (.Ok index) next parsed scans)
      (link : sf.Chain.append chain parsed index = .ok (linked, out)) :
      CollectionMemberScanRun input reader nodes chain .List duplicates (.Ok ()) next out linked scans
  | dictionaryRejected
      (run : sf.Reader.collection_member reader input nodes chain .Dictionary duplicates =
        .ok (.Err error, next, out, chain))
      (entry : DictionaryMemberScanRun input reader nodes (.Err error) next out scans) :
      CollectionMemberScanRun input reader nodes chain .Dictionary duplicates (.Err error) next out chain scans
  | dictionaryAccepted
      (run : sf.Reader.collection_member reader input nodes chain .Dictionary duplicates =
        .ok (.Ok (), next, out, linked))
      (entry : DictionaryMemberScanRun input reader nodes (.Ok index) next parsed scans)
      (link : sf.Chain.insert chain input parsed index duplicates = .ok (.Ok (), linked, out)) :
      CollectionMemberScanRun input reader nodes chain .Dictionary duplicates (.Ok ()) next out linked scans

theorem collection_member_scan_run_bound
    (trace : CollectionMemberScanRun input reader nodes chain kind duplicates result next out linked scans) :
    reader.at.val ≤ next.at.val ∧
      match result with
      | .Ok _ => scans + 8 ≤ 32 * (next.at.val - reader.at.val)
      | .Err _ => scans ≤ 32 * (next.at.val - reader.at.val) + 8 := by
  cases trace with
  | listRejected _ member | listAccepted _ member _ => exact member_scan_run_bound member
  | dictionaryRejected _ entry | dictionaryAccepted _ entry _ => exact dictionary_member_scan_run_bound entry

/-- A translated member step reads and inserts exactly one RFC entry. The
    arena model captures the resulting order and payloads. -/
def CollectionMemberRefines (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
    (root : Usize) (rootNode : sf.Node) (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (model : CollectionArena σ) : Prop :=
  ∀ (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain) (values : σ),
    reader.at.val ≤ input.val.length →
    reader.used.val ≤ nodes.val.length →
    root.val < reader.used.val →
    nodes.val[root.val]? = some rootNode →
    model reader.used nodes chain values →
    ∃ result next out linked, sf.Reader.collection_member reader input nodes chain kind duplicates =
        .ok (result, next, out, linked) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasReaderSearchWork input nodes.val.length reader.at.val next.at.val ∧
      (result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
        match read ((input.val.drop reader.at.val).map charOf) with
        | none => result = .Err .Syntax
        | some (entry, tail) =>
          result = .Ok () ∧ reader.at.val < next.at.val ∧
          (input.val.drop next.at.val).map charOf = tail ∧
          out.val[root.val]? = some rootNode ∧ model next.used out linked (insert values entry))

def CollectionMemberRefinesWithScans (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
    (root : Usize) (rootNode : sf.Node) (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (model : CollectionArena σ) : Prop :=
  ∀ (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain) (values : σ),
    reader.at.val ≤ input.val.length →
    reader.used.val ≤ nodes.val.length →
    root.val < reader.used.val →
    nodes.val[root.val]? = some rootNode →
    model reader.used nodes chain values →
    ∃ result next out linked, sf.Reader.collection_member reader input nodes chain kind duplicates =
        .ok (result, next, out, linked) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasReaderSearchWork input nodes.val.length reader.at.val next.at.val ∧
      (∃ scans, CollectionMemberScanRun input reader nodes chain kind duplicates result next out linked scans) ∧
      (result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
        match read ((input.val.drop reader.at.val).map charOf) with
        | none => result = .Err .Syntax
        | some (entry, tail) =>
          result = .Ok () ∧ reader.at.val < next.at.val ∧
          (input.val.drop next.at.val).map charOf = tail ∧
          out.val[root.val]? = some rootNode ∧ model next.used out linked (insert values entry))

private def afterCollectionMember (input : Slice U8) (loop : CollectionLoop)
    (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain) :
    Result (core.result.Result Unit sf.Error × sf.Reader × Slice sf.Node) := do
  let afterSpace ← sf.Reader.ows reader input
  if afterSpace.at < Slice.len input then
    let (result, afterComma) ← sf.Reader.take afterSpace input 44#u8
    let branch ← core.result.Result.Insts.CoreOpsTry.branch result
    match branch with
    | .Continue _ =>
      let next ← sf.Reader.ows afterComma input
      if next.at = Slice.len input then .ok (.Err .Syntax, next, nodes)
      else loop next nodes chain
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame sf.Error) residual
      .ok (error, afterComma, nodes)
  else loop afterSpace nodes chain

private def collectionStep (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
    (root : Usize) (loop : CollectionLoop) (reader : sf.Reader) (nodes : Slice sf.Node)
    (chain : sf.Chain) : Result (core.result.Result Unit sf.Error × sf.Reader × Slice sf.Node) := do
  if reader.at = Slice.len input then
    let (node, back) ← Slice.index_mut_usize nodes root
    .ok (.Ok (), reader, back { node with children := chain.first })
  else
    let (result, next, out, linked) ← sf.Reader.collection_member reader input nodes chain kind duplicates
    let branch ← core.result.Result.Insts.CoreOpsTry.branch result
    match branch with
    | .Continue _ => afterCollectionMember input loop next out linked
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame sf.Error) residual
      .ok (error, next, out)

/-- The collection loop visits the end test once per iteration. After an
    accepted member it scans OWS, tests for a separator, and, if a comma
    is taken, scans OWS again and tests that another member may follow. -/
inductive CollectionLoopScanRun (loop : CollectionLoop) (input : Slice U8)
    (kind : sf.FieldKind) (duplicates : sf.Duplicates) :
    sf.Reader → Slice sf.Node → sf.Chain → core.result.Result Unit sf.Error →
      sf.Reader → Slice sf.Node → Nat → Prop where
  | finished (ended : reader.at = Slice.len input)
      (run : loop reader nodes chain = .ok (.Ok (), reader, out)) :
      CollectionLoopScanRun loop input kind duplicates reader nodes chain (.Ok ()) reader out 1
  | memberRejected (more : reader.at ≠ Slice.len input)
      (run : loop reader nodes chain = .ok (.Err error, next, out))
      (member : CollectionMemberScanRun input reader nodes chain kind duplicates (.Err error) next out linked scans) :
      CollectionLoopScanRun loop input kind duplicates reader nodes chain (.Err error) next out (scans + 1)
  | afterEnd (more : reader.at ≠ Slice.len input)
      (run : loop reader nodes chain = .ok (.Ok (), spaced, out))
      (member : CollectionMemberScanRun input reader nodes chain kind duplicates
        (.Ok ()) next parsed linked memberScans)
      (space : OwsScanRun input next spaced) (ended : spaced.at = Slice.len input)
      (rest : CollectionLoopScanRun loop input kind duplicates spaced parsed linked (.Ok ()) spaced out restScans) :
      CollectionLoopScanRun loop input kind duplicates reader nodes chain (.Ok ()) spaced out
        (memberScans + prefixScanWork StructuredFields.ows (input.val.drop next.at.val) + restScans + 2)
  | badComma (more : reader.at ≠ Slice.len input)
      (run : loop reader nodes chain = .ok (.Err .Syntax, spaced, out))
      (member : CollectionMemberScanRun input reader nodes chain kind duplicates (.Ok ()) next out linked memberScans)
      (space : OwsScanRun input next spaced) (inside : spaced.at.val < input.val.length)
      (take : sf.Reader.take spaced input 44#u8 = .ok (.Err .Syntax, spaced)) :
      CollectionLoopScanRun loop input kind duplicates reader nodes chain (.Err .Syntax) spaced out
        (memberScans + prefixScanWork StructuredFields.ows (input.val.drop next.at.val) + 3)
  | trailingComma (more : reader.at ≠ Slice.len input)
      (run : loop reader nodes chain = .ok (.Err .Syntax, start, out))
      (member : CollectionMemberScanRun input reader nodes chain kind duplicates (.Ok ()) next out linked memberScans)
      (space : OwsScanRun input next spaced) (inside : spaced.at.val < input.val.length)
      (take : sf.Reader.take spaced input 44#u8 = .ok (.Ok (), afterComma))
      (advance : afterComma.at.val = spaced.at.val + 1)
      (afterSpace : OwsScanRun input afterComma start) (ended : start.at = Slice.len input) :
      CollectionLoopScanRun loop input kind duplicates reader nodes chain (.Err .Syntax) start out
        (memberScans + prefixScanWork StructuredFields.ows (input.val.drop next.at.val) +
          prefixScanWork StructuredFields.ows (input.val.drop afterComma.at.val) + 4)
  | continuing (more : reader.at ≠ Slice.len input)
      (run : loop reader nodes chain = .ok (result, final, out))
      (member : CollectionMemberScanRun input reader nodes chain kind duplicates
        (.Ok ()) next parsed linked memberScans)
      (space : OwsScanRun input next spaced) (inside : spaced.at.val < input.val.length)
      (take : sf.Reader.take spaced input 44#u8 = .ok (.Ok (), afterComma))
      (advance : afterComma.at.val = spaced.at.val + 1)
      (afterSpace : OwsScanRun input afterComma start) (nextMember : start.at ≠ Slice.len input)
      (rest : CollectionLoopScanRun loop input kind duplicates start parsed linked result final out restScans) :
      CollectionLoopScanRun loop input kind duplicates reader nodes chain result final out
        (memberScans + prefixScanWork StructuredFields.ows (input.val.drop next.at.val) +
          prefixScanWork StructuredFields.ows (input.val.drop afterComma.at.val) + restScans + 4)

theorem collection_loop_scan_run_bound {loop : CollectionLoop}
    (trace : CollectionLoopScanRun loop input kind duplicates reader nodes chain result next out scans) :
    reader.at.val ≤ next.at.val ∧ scans ≤ 32 * (next.at.val - reader.at.val) + 10 := by
  induction trace with
  | finished => simp
  | memberRejected _ _ member =>
    obtain ⟨forward, bound⟩ := collection_member_scan_run_bound member
    exact ⟨forward, by omega⟩
  | afterEnd _ _ member space _ _ ih =>
    obtain ⟨memberForward, memberBound⟩ := collection_member_scan_run_bound member
    have spaceForward := space.forward
    obtain ⟨_, restBound⟩ := ih
    rw [space.counted]
    omega
  | badComma _ _ member space _ _ =>
    obtain ⟨memberForward, memberBound⟩ := collection_member_scan_run_bound member
    have spaceForward := space.forward
    rw [space.counted]
    omega
  | trailingComma _ _ member space _ _ advance afterSpace _ =>
    obtain ⟨memberForward, memberBound⟩ := collection_member_scan_run_bound member
    have spaceForward := space.forward
    have afterForward := afterSpace.forward
    rw [space.counted, afterSpace.counted]
    omega
  | continuing _ _ member space _ _ advance afterSpace _ _ ih =>
    obtain ⟨memberForward, memberBound⟩ := collection_member_scan_run_bound member
    have spaceForward := space.forward
    have afterForward := afterSpace.forward
    obtain ⟨restForward, restBound⟩ := ih
    rw [space.counted, afterSpace.counted]
    omega

private theorem list_loop_step (input : Slice U8) (duplicates : sf.Duplicates) (root : Usize) :
    ∀ reader nodes chain, sf.Reader.collection_loop0 reader input nodes duplicates root chain =
      collectionStep input .List duplicates root
        (fun next out linked => sf.Reader.collection_loop0 next input out duplicates root linked)
        reader nodes chain := by
  intro reader nodes chain
  rw [sf.Reader.collection_loop0]
  rfl

private theorem dictionary_loop_step (input : Slice U8) (duplicates : sf.Duplicates) (root : Usize) :
    ∀ reader nodes chain, sf.Reader.collection_loop1 reader input nodes duplicates root chain =
      collectionStep input .Dictionary duplicates root
        (fun next out linked => sf.Reader.collection_loop1 next input out duplicates root linked)
        reader nodes chain := by
  intro reader nodes chain
  rw [sf.Reader.collection_loop1]
  rfl

private theorem at_end (input : Slice U8) (cursor : Usize) (bound : cursor.val ≤ input.val.length) :
    cursor = Slice.len input ↔ (input.val.drop cursor.val).isEmpty = true := by
  rw [List.isEmpty_iff, List.drop_eq_nil_iff]
  constructor
  · intro same
    simp [same]
  · intro past
    apply UScalar.eq_imp
    simpa using (show cursor.val = input.val.length by omega)

private theorem input_length (input : Slice U8) (cursor : Usize) :
    ((input.val.drop cursor.val).map charOf).length = input.val.length - cursor.val := by
  simp

private theorem not_at_end (input : Slice U8) (cursor : Usize) (bound : cursor.val ≤ input.val.length)
    (more : cursor ≠ Slice.len input) : ((input.val.drop cursor.val).map charOf).isEmpty = false := by
  rw [List.isEmpty_map]
  cases empty : (input.val.drop cursor.val).isEmpty
  · rfl
  · exact (more ((at_end input cursor bound).mpr empty)).elim

private def collectionTail (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (fuel : Nat) (values : σ) : List Char → Option σ
  | [] => some values
  | ',' :: rest => StructuredFields.commaSeparated read insert fuel values (rest.dropWhile StructuredFields.ows)
  | _ => none

private theorem collection_nonempty (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (fuel : Nat) (values : σ) (wire : List Char) (nonempty : wire.isEmpty = false) :
    collectionValues read insert (fuel + 1) values wire = (read wire).bind (fun (entry, tail) =>
      collectionTail read insert fuel (insert values entry) (tail.dropWhile StructuredFields.ows)) := by
  simp only [collectionValues, nonempty, Bool.false_eq_true, ite_false, StructuredFields.commaSeparated]
  cases read wire <;> rfl

private theorem collection_empty_after_comma (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (fuel : Nat) (values : σ) (empty : read [] = none) :
    StructuredFields.commaSeparated read insert fuel values [] = none := by
  cases fuel <;> simp [StructuredFields.commaSeparated, empty]

private def CollectionOutcome (input : Slice U8) (result : core.result.Result Unit sf.Error)
    (next : sf.Reader) (out prior : Slice sf.Node) (root : Usize) (rootNode : sf.Node)
    (model : CollectionArena σ) (expected : Option σ) : Prop :=
  result = .Err .Capacity ∧ next.used.val = prior.val.length ∨
  match expected with
  | none => result = .Err .Syntax
  | some values =>
    result = .Ok () ∧ next.at = Slice.len input ∧
    ∃ chain, out.val[root.val]? = some { rootNode with children := chain.first } ∧
      model next.used out chain values

private theorem finish_collection
    (loop : CollectionLoop) (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
    (root : Usize) (rootNode : sf.Node) (model : CollectionArena σ)
    (unroll : ∀ reader nodes chain, loop reader nodes chain =
        collectionStep input kind duplicates root loop reader nodes chain)
    (close : ∀ used nodes chain values, model used nodes chain values →
      model used (nodes.set root { rootNode with children := chain.first }) chain values)
    (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain) (values : σ)
    (ended : reader.at = Slice.len input) (rootRead : nodes.val[root.val]? = some rootNode)
    (represented : model reader.used nodes chain values) :
    ∃ out, loop reader nodes chain = .ok (.Ok (), reader, out) ∧
      out.val.length = nodes.val.length ∧
      CollectionOutcome input (.Ok ()) reader out nodes root rootNode model (some values) := by
  obtain ⟨back, found, set⟩ := read_slot nodes root rootNode rootRead
  let linked := { rootNode with children := chain.first }
  let out := nodes.set root linked
  refine ⟨out, ?_, by simp [out], .inr ⟨rfl, ended, chain, ?_, close _ _ _ _ represented⟩⟩
  · rw [unroll reader]
    simp [collectionStep, ended, found, set, linked, out]
  · have bound := (List.getElem?_eq_some_iff.mp rootRead).choose
    simp only [out, linked, Slice.set_val_eq, List.getElem?_set_self bound]

private theorem collection_rfc_reject_separator (read : StructuredFields.Parser α)
    (insert : σ → α → σ) (fuel : Nat) (values : σ) (first : Char) (rest : List Char)
    (notComma : first ≠ ',') :
    collectionTail read insert fuel values (first :: rest) = none := by
  rw [collectionTail.eq_3]
  · simp
  · intro tail shape
    exact notComma (List.cons.inj shape).1

private theorem collection_loop_refines
    (loop : CollectionLoop) (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
    (root : Usize) (rootNode : sf.Node) (model : CollectionArena σ)
    (read : StructuredFields.Parser α) (insert : σ → α → σ)
    (emptyRead : read [] = none)
    (unroll : ∀ reader nodes chain, loop reader nodes chain =
        collectionStep input kind duplicates root loop reader nodes chain)
    (memberStep : CollectionMemberRefinesWithScans input kind duplicates root rootNode read insert model)
    (close : ∀ used nodes chain values, model used nodes chain values →
      model used (nodes.set root { rootNode with children := chain.first }) chain values)
    (fuel : Nat) (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain) (values : σ)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length)
    (live : root.val < reader.used.val) (rootRead : nodes.val[root.val]? = some rootNode)
    (represented : model reader.used nodes chain values)
    (enough : input.val.length - reader.at.val < fuel) :
    ∃ result next out, loop reader nodes chain = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasReaderSearchWork input nodes.val.length reader.at.val next.at.val ∧
      (∃ scans, CollectionLoopScanRun loop input kind duplicates reader nodes chain result next out scans) ∧
      CollectionOutcome input result next out nodes root rootNode model
        (collectionValues read insert fuel values ((input.val.drop reader.at.val).map charOf)) := by
  induction fuel generalizing reader nodes chain values with
  | zero => omega
  | succ fuel ih =>
    by_cases ended : reader.at = Slice.len input
    · obtain ⟨out, run, size, outcome⟩ :=
        finish_collection loop input kind duplicates root rootNode model unroll close reader nodes
          chain values ended rootRead represented
      have inputEmpty := (at_end input reader.at cursor).mp ended
      refine ⟨.Ok (), reader, out, run, by rfl, cursor, by rfl, by omega, size, by rfl,
        HasReaderSearchWork.skipped (by rfl), ⟨1, .finished ended run⟩, ?_⟩
      simpa only [collectionValues, List.isEmpty_map, inputEmpty, ite_true] using outcome
    · have inputNonempty := not_at_end input reader.at cursor ended
      rw [collection_nonempty read insert fuel values _ inputNonempty]
      obtain ⟨result, next, out, linked, run, forward, bounded, grows, usage, size, credit, work, ⟨memberScans, memberScan⟩, outcome⟩ :=
        memberStep reader nodes chain values cursor arena live rootRead represented
      rcases outcome with ⟨rfl, full⟩ | outcome
      · have readLoop : loop reader nodes chain = .ok (.Err .Capacity, next, out) := by
          rw [unroll reader]
          simp [collectionStep, ended, run, branch_error, residual_error]
        exact ⟨.Err .Capacity, next, out, readLoop, forward, bounded, grows, usage, size, credit, work,
          ⟨_, .memberRejected ended readLoop memberScan⟩, .inl ⟨rfl, full⟩⟩
      · cases parsed : read ((input.val.drop reader.at.val).map charOf) with
        | none =>
          rw [parsed] at outcome
          subst result
          have readLoop : loop reader nodes chain = .ok (.Err .Syntax, next, out) := by
            rw [unroll reader]
            simp [collectionStep, ended, run, branch_error, residual_error]
          exact ⟨.Err .Syntax, next, out, readLoop, forward, bounded, grows, usage, size, credit, work,
            ⟨_, .memberRejected ended readLoop memberScan⟩, .inr rfl⟩
        | some pair =>
          obtain ⟨entry, tail⟩ := pair
          rw [parsed] at outcome
          obtain ⟨rfl, progress, tailEq, nextRoot, nextModel⟩ := outcome
          simp only [Option.bind_some]
          obtain ⟨spaced, spaces, sameUsed, spaceLow, spaceHigh, _, spaceTail, spaceCount⟩ :=
            ows_refines_with_work next input bounded
          have spaceScan : OwsScanRun input next spaced := ⟨spaces, spaceLow, spaceHigh, spaceCount⟩
          rw [tailEq] at spaceTail
          have spaceUsed : reader.used.val ≤ spaced.used.val := by rw [sameUsed]; exact grows
          have spent : spaced.used.val ≤ out.val.length := by rwa [sameUsed]
          have spacedModel : model spaced.used out linked (insert values entry) := by rwa [sameUsed]
          have throughSpace := work.append (HasReaderSearchWork.skipped spaceLow)
          generalize wireEq : input.val.drop spaced.at.val = bytes
          rw [wireEq] at spaceTail
          cases bytes with
          | nil =>
            have endSpace : spaced.at = Slice.len input :=
              (at_end input spaced.at spaceHigh).mpr (by simp [wireEq])
            have noMore : ¬ spaced.at.val < input.val.length := by simp [endSpace]
            obtain ⟨final, done, finalSize, agrees⟩ :=
              finish_collection loop input kind duplicates root rootNode model unroll close spaced
                out linked (insert values entry) endSpace nextRoot spacedModel
            have readLoop : loop reader nodes chain = .ok (.Ok (), spaced, final) := by
              rw [unroll reader]
              simp [collectionStep, ended, run, branch_ok, afterCollectionMember, spaces, noMore, done]
            refine ⟨.Ok (), spaced, final, readLoop, by omega, spaceHigh, spaceUsed, by omega,
              finalSize.trans size, by rw [sameUsed]; omega, throughSpace,
              ⟨_, .afterEnd ended readLoop memberScan spaceScan endSpace (.finished endSpace done)⟩, ?_⟩
            rw [← spaceTail]
            unfold CollectionOutcome at agrees ⊢
            simpa only [size, List.map_nil, collectionTail.eq_1] using agrees
          | cons first rest =>
            have below : spaced.at.val < input.val.length := by
              by_contra! past
              simp [List.drop_eq_nil_of_le past] at wireEq
            have take := take_refines spaced input 44#u8
            rw [wireEq] at take
            by_cases comma : first = 44#u8
            · subst first
              simp only [ite_true] at take
              obtain ⟨pos, commaRun, nextPos, posBound, afterPos⟩ := take
              let afterComma := { spaced with «at» := pos }
              obtain ⟨start, afterSpaces, kept, afterLow, afterBound, _, remainder, afterCount⟩ :=
                ows_refines_with_work afterComma input posBound
              have afterScan : OwsScanRun input afterComma start :=
                ⟨afterSpaces, afterLow, afterBound, afterCount⟩
              change pos.val ≤ start.at.val at afterLow
              change start.used = spaced.used at kept
              change (input.val.drop start.at.val).map charOf =
                ((input.val.drop pos.val).map charOf).dropWhile StructuredFields.ows at remainder
              rw [afterPos] at remainder
              have afterRead : StructuredFields.commaSeparated read insert fuel (insert values entry)
                  ((rest.map charOf).dropWhile StructuredFields.ows) =
                StructuredFields.commaSeparated read insert fuel (insert values entry)
                  ((input.val.drop start.at.val).map charOf) := by rw [remainder]
              rw [← spaceTail]
              simp only [List.map_cons, show charOf 44#u8 = ',' by rfl,
                collectionTail.eq_2]
              rw [afterRead]
              by_cases atEnd : start.at = Slice.len input
              · have empty : (input.val.drop start.at.val).map charOf = [] := by
                  have dropEmpty := (at_end input start.at afterBound).mp atEnd
                  simp [List.isEmpty_iff.mp dropEmpty]
                rw [empty, collection_empty_after_comma read insert fuel _ emptyRead]
                have readLoop : loop reader nodes chain = .ok (.Err .Syntax, start, out) := by
                  rw [unroll reader]
                  simp [collectionStep, ended, run, branch_ok, afterCollectionMember, spaces, below,
                    commaRun, ← show afterComma = { spaced with «at» := pos } by rfl, afterSpaces, atEnd]
                refine ⟨.Err .Syntax, start, out, readLoop, by omega, afterBound, by rwa [kept],
                  by rwa [kept], size, by rw [kept, sameUsed]; omega,
                  throughSpace.append (HasReaderSearchWork.skipped (by omega)),
                  ⟨_, .trailingComma ended readLoop memberScan spaceScan below commaRun nextPos afterScan atEnd⟩,
                  .inr rfl⟩
              · have restNonempty := not_at_end input start.at afterBound atEnd
                have remaining : input.val.length - start.at.val < fuel := by omega
                obtain ⟨res, final, finalNodes, exec, finalLow, finalHigh, finalGrow, finalUsage,
                  finalSize, finalCredit, restWork, ⟨restScans, restScan⟩, agrees⟩ :=
                  ih start out linked (insert values entry) afterBound (by rwa [kept])
                    (by rw [kept]; omega) nextRoot (by rwa [kept]) remaining
                rw [kept] at finalGrow finalCredit
                rw [sameUsed] at finalCredit
                rw [size] at restWork
                have throughComma := throughSpace.append
                  (HasReaderSearchWork.skipped (show spaced.at.val ≤ start.at.val by omega))
                have readLoop : loop reader nodes chain = .ok (res, final, finalNodes) := by
                  rw [unroll reader]
                  simp [collectionStep, ended, run, branch_ok, afterCollectionMember, spaces, below,
                    commaRun, ← show afterComma = { spaced with «at» := pos } by rfl, afterSpaces, atEnd, exec]
                refine ⟨res, final, finalNodes, readLoop, by omega, finalHigh, by omega, finalUsage,
                  finalSize.trans size, by omega, throughComma.append restWork,
                  ⟨_, .continuing ended readLoop memberScan spaceScan below commaRun nextPos afterScan atEnd restScan⟩,
                  ?_⟩
                unfold CollectionOutcome at agrees ⊢
                simpa only [size, collectionValues, restNonempty, Bool.false_eq_true, ite_false] using agrees
            · simp only [ite_eq_right comma] at take
              have unrelated : charOf first ≠ ',' := fun eq =>
                comma (byte_char_injective (show charOf first = charOf 44#u8 from eq))
              have readLoop : loop reader nodes chain = .ok (.Err .Syntax, spaced, out) := by
                rw [unroll reader]
                simp [collectionStep, ended, run, branch_ok, afterCollectionMember, spaces, below,
                  take, branch_error, residual_error]
              refine ⟨.Err .Syntax, spaced, out, readLoop, by omega, spaceHigh, spaceUsed, spent, size,
                by rw [sameUsed]; omega, throughSpace,
                ⟨_, .badComma ended readLoop memberScan spaceScan below take⟩, .inr ?_⟩
              rw [← spaceTail, List.map_cons]
              rw [collection_rfc_reject_separator read insert fuel _ _ _ unrelated]

private def collectionLaunch (loop : Usize → CollectionLoop) (reader : sf.Reader)
    (nodes : Slice sf.Node) (rootNode : sf.Node) :
    Result (core.result.Result Unit sf.Error × sf.Reader × Slice sf.Node) := do
  let (result, start, out) ← reader.push nodes rootNode
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | .Continue root =>
    let chain ← sf.Chain.new
    loop root start out chain
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame sf.Error) residual
    .ok (error, start, out)

/-- Root allocation either fails immediately or starts one exact collection loop. -/
inductive CollectionLaunchScanRun (loop : Usize → CollectionLoop) (input : Slice U8)
    (kind : sf.FieldKind) (duplicates : sf.Duplicates) (reader : sf.Reader)
    (nodes : Slice sf.Node) (rootNode : sf.Node) :
    core.result.Result Unit sf.Error → sf.Reader → Slice sf.Node → Nat → Prop where
  | full (push : sf.Reader.push reader nodes rootNode = .ok (.Err .Capacity, reader, nodes)) :
      CollectionLaunchScanRun loop input kind duplicates reader nodes rootNode (.Err .Capacity) reader nodes 0
  | started (push : sf.Reader.push reader nodes rootNode = .ok (.Ok reader.used, start, initial))
      (startsAt : start.at = reader.at)
      (scan : CollectionLoopScanRun (loop reader.used) input kind duplicates
        start initial ⟨sf.NONE, sf.NONE⟩ result next out scans) :
      CollectionLaunchScanRun loop input kind duplicates reader nodes rootNode result next out scans

theorem collection_launch_scan_run_bound {loop : Usize → CollectionLoop}
    (trace : CollectionLaunchScanRun loop input kind duplicates reader nodes rootNode result next out scans) :
    reader.at.val ≤ next.at.val ∧ scans ≤ 32 * (next.at.val - reader.at.val) + 10 := by
  cases trace with
  | full => simp
  | started _ startsAt scan =>
    have h := collection_loop_scan_run_bound scan
    simpa only [startsAt] using h

/-- The translated loop selected by the List or Dictionary reader. -/
def translatedCollectionLoop (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
    (root : Usize) : CollectionLoop :=
  match kind with
  | .Item => fun reader nodes _ => .ok (.Err .Syntax, reader, nodes)
  | .List => fun reader nodes chain => reader.collection_loop0 input nodes duplicates root chain
  | .Dictionary => fun reader nodes chain => reader.collection_loop1 input nodes duplicates root chain

/-- The root node supplied to the translated collection reader's first push. -/
def CollectionRootCreated (kind : sf.FieldKind) (root : sf.Node) : Prop :=
  match kind with
  | .Item => False
  | .List => sf.Node.new .List = .ok root
  | .Dictionary => sf.Node.new .Dictionary = .ok root

structure CollectionReadScanRun (input : Slice U8) (kind : sf.FieldKind) (reader : sf.Reader)
    (nodes : Slice sf.Node) (result : core.result.Result Unit sf.Error) (next : sf.Reader)
    (out : Slice sf.Node) (scans : Nat) : Prop where
  run : sf.Reader.collection reader input nodes kind .Overwrite = .ok (result, next, out)
  bound : next.at.val ≤ input.val.length
  launch : ∃ root, CollectionRootCreated kind root ∧
    CollectionLaunchScanRun (translatedCollectionLoop input kind .Overwrite) input kind .Overwrite reader
      nodes root result next out scans

/-- The public parser's leading and, on success, trailing SP scans, with its
    actual translated collection call. Errors do not run the trailing scan. -/
inductive CollectionFieldScanRun (input : Slice U8) (kind : sf.FieldKind) (nodes : Slice sf.Node) :
    core.result.Result Usize sf.Error → Slice sf.Node → Nat → Prop where
  | rejected
      (run : sf.parse input kind nodes = .ok (.Err error, out))
      (leading : SpacesScanRun input ⟨0#usize, 0#usize⟩ start)
      (scan : CollectionReadScanRun input kind start nodes (.Err error) next out scans) :
      CollectionFieldScanRun input kind nodes (.Err error) out
        (prefixScanWork StructuredFields.sp input.val + scans)
  | accepted
      (run : sf.parse input kind nodes = .ok (.Ok final.used, out))
      (leading : SpacesScanRun input ⟨0#usize, 0#usize⟩ start)
      (scan : CollectionReadScanRun input kind start nodes (.Ok ()) next out scans)
      (trailing : SpacesScanRun input next final) (ended : final.at = Slice.len input) :
      CollectionFieldScanRun input kind nodes (.Ok final.used) out
        (prefixScanWork StructuredFields.sp input.val + scans +
          prefixScanWork StructuredFields.sp (input.val.drop next.at.val) + 1)

theorem collection_field_scan_run_erases
    (trace : CollectionFieldScanRun input kind nodes result out scans) :
    sf.parse input kind nodes = .ok (result, out) := by
  cases trace <;> assumption

theorem collection_field_scan_run_bound
    (trace : CollectionFieldScanRun input kind nodes result out scans) :
    scans ≤ 32 * input.val.length + 16 := by
  cases trace with
  | rejected _ leading scan =>
    obtain ⟨_, _, launch⟩ := scan.launch
    obtain ⟨forward, bound⟩ := collection_launch_scan_run_bound launch
    have lead := leading.counted
    have nextBound := scan.bound
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.sub_zero] at lead
    omega
  | accepted _ leading scan trailing _ =>
    obtain ⟨_, _, launch⟩ := scan.launch
    obtain ⟨forward, bound⟩ := collection_launch_scan_run_bound launch
    have lead := leading.counted
    have trail := trailing.counted
    have trailForward := trailing.forward
    have trailBound := trailing.bound
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.sub_zero] at lead
    omega

private theorem collection_launch_refines (input : Slice U8) (reader : sf.Reader)
    (nodes : Slice sf.Node) (kind : sf.FieldKind) (duplicates : sf.Duplicates) (rootNode : sf.Node)
    (loop : Usize → CollectionLoop) (model : CollectionArena σ)
    (read : StructuredFields.Parser α) (insert : σ → α → σ) (empty : σ)
    (emptyRead : read [] = none)
    (unroll : ∀ next out chain, loop reader.used next out chain =
      collectionStep input kind duplicates reader.used (loop reader.used) next out chain)
    (memberStep : CollectionMemberRefinesWithScans input kind duplicates reader.used rootNode read insert model)
    (close : ∀ used nodes chain values, model used nodes chain values →
      model used (nodes.set reader.used { rootNode with children := chain.first }) chain values)
    (emptyChain : ∀ used out, model used out ⟨sf.NONE, sf.NONE⟩ empty)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    ∃ result next out, collectionLaunch loop reader nodes rootNode = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val + 1 ∧
      (result = .Ok () → reader.used.val < next.used.val) ∧
      HasReaderSearchWork input nodes.val.length reader.at.val next.at.val ∧
      (∃ scans, CollectionLaunchScanRun loop input kind duplicates reader nodes rootNode result next out scans) ∧
      CollectionOutcome input result next out nodes reader.used rootNode model
        (collectionValues read insert (chars.length + 1) empty chars) := by
  let chars := (input.val.drop reader.at.val).map charOf
  have push := push_capacity reader nodes rootNode
  by_cases room : reader.used.val < nodes.val.length
  · rw [ite_eq_left room] at push
    obtain ⟨start, initial, pushRun, startAt, startUsed, startBound, initialSize, update⟩ := push
    let chain : sf.Chain := ⟨sf.NONE, sf.NONE⟩
    have newChain : sf.Chain.new = .ok chain := rfl
    have stored : initial.val[reader.used.val]? = some rootNode := by
      rw [update, List.getElem?_set_self room]
    obtain ⟨result, next, out, exec, forward, bounded, grows, usage, size, credit, work, ⟨scans, scan⟩, outcome⟩ :=
      collection_loop_refines (loop reader.used) input kind duplicates reader.used rootNode model
        read insert emptyRead unroll memberStep close (chars.length + 1) start initial chain empty
        (by rwa [startAt]) (by rwa [initialSize]) (by omega) stored (emptyChain _ _)
        (by rw [startAt, input_length]; omega)
    rw [startAt] at forward credit
    rw [startUsed] at credit grows
    rw [startAt, initialSize] at work
    refine ⟨result, next, out, ?_, forward, bounded, by omega, usage, size.trans initialSize, by omega,
      fun _ => by omega, work, ⟨scans, .started pushRun startAt scan⟩, ?_⟩
    · simp [collectionLaunch, pushRun, branch_ok, newChain, exec]
    · rw [startAt] at outcome
      unfold CollectionOutcome at outcome ⊢
      simpa only [initialSize] using outcome
  · rw [ite_eq_right room] at push
    refine ⟨.Err .Capacity, reader, nodes, ?_, by rfl, cursor, by rfl, arena, rfl, by omega,
      fun invalid => by contradiction, HasReaderSearchWork.skipped (by rfl), ⟨0, .full push⟩, .inl ⟨rfl, by omega⟩⟩
    simp [collectionLaunch, push, branch_error, residual_error]

private def listRoot : sf.Node :=
  ⟨.List, sf.Span.EMPTY, sf.NONE, sf.NONE, sf.NONE⟩

private def listModel (input : Slice U8) (root : Usize) : CollectionArena (List StructuredFields.Member) :=
  fun used nodes chain entries =>
    ArenaChain memberArenaValue input nodes used (root.val + 1) chain.first chain.last entries.reverse

private theorem list_member_refines (input : Slice U8) (duplicates : sf.Duplicates) (root : Usize) :
    CollectionMemberRefinesWithScans input .List duplicates root listRoot StructuredFields.member
      (fun entries member => member :: entries) (listModel input root) := by
  intro reader nodes chain entries cursor arena live rootRead represented
  obtain ⟨result, next, out, run, forward, bounded, grows, usage, size, credit, paramWork, ⟨scans, scan⟩, outcome⟩ :=
    member_refines_with_scans input reader nodes cursor arena
  have work := paramWork.asReaderSearchWork
  rcases outcome with ⟨rfl, full⟩ | outcome
  · have readMember : sf.Reader.collection_member reader input nodes chain .List duplicates =
        .ok (.Err .Capacity, next, out, chain) := by
      simp [sf.Reader.collection_member, run, branch_error, residual_error]
    exact ⟨.Err .Capacity, next, out, chain, readMember, forward, bounded, grows, usage, size, credit,
      work, ⟨scans, .listRejected readMember scan⟩, .inl ⟨rfl, full⟩⟩
  · cases parsed : StructuredFields.member ((input.val.drop reader.at.val).map charOf) with
    | none =>
      rw [parsed] at outcome
      subst result
      have readMember : sf.Reader.collection_member reader input nodes chain .List duplicates =
          .ok (.Err .Syntax, next, out, chain) := by
        simp [sf.Reader.collection_member, run, branch_error, residual_error]
      exact ⟨.Err .Syntax, next, out, chain, readMember, forward, bounded, grows, usage, size, credit, work,
        ⟨scans, .listRejected readMember scan⟩, .inr rfl⟩
    | some pair =>
      obtain ⟨entry, tail⟩ := pair
      rw [parsed] at outcome
      obtain ⟨rfl, member, progress, tailEq, frame⟩ := outcome
      have oldChain := arena_chain_congr represented (Nat.le_refl _)
        (fun i _ hi => take_reads _ _ _ frame i hi)
      obtain ⟨linked, final, appended, finalSize, chainModel, preserved⟩ :=
        arena_chain_append memberArenaValue input out reader.used next.used reader.used (root.val + 1)
          chain entries.reverse entry oldChain (by omega) (by rfl) usage member
      have finalRoot : final.val[root.val]? = some listRoot := by
        rw [preserved _ (by omega), take_reads _ _ _ frame _ live, rootRead]
      have readMember : sf.Reader.collection_member reader input nodes chain .List duplicates =
          .ok (.Ok (), next, final, linked) := by
        simp [sf.Reader.collection_member, run, branch_ok, appended]
      refine ⟨.Ok (), next, final, linked, readMember, forward, bounded, grows, by rwa [finalSize],
        finalSize.trans size, credit, work, ⟨scans, .listAccepted readMember scan appended⟩,
        .inr ⟨rfl, progress, tailEq, finalRoot, ?_⟩⟩
      simpa only [listModel, List.reverse_cons] using chainModel

private theorem list_model_link_root (input : Slice U8) (root : Usize)
    (used : Usize) (nodes : Slice sf.Node) (chain : sf.Chain) (entries : List StructuredFields.Member)
    (model : listModel input root used nodes chain entries) :
    listModel input root used (nodes.set root { listRoot with children := chain.first }) chain entries := by
  apply arena_chain_congr model (Nat.le_refl _)
  intro i lo _
  rw [Slice.set_val_eq, List.getElem?_set_ne]
  omega

/-- Root and ordered members of a List stored in the bounded translated arena. -/
def ListRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (root : Usize)
    (values : List StructuredFields.Member) : Prop :=
  root.val < used.val ∧
  ∃ chain : sf.Chain, nodes.val[root.val]? =
      some ⟨.List, sf.Span.EMPTY, chain.first, sf.NONE, sf.NONE⟩ ∧
    ArenaChain memberArenaValue input nodes used (root.val + 1) chain.first chain.last values

private theorem list_collection_refines (input : Slice U8) (reader : sf.Reader)
    (nodes : Slice sf.Node) (duplicates : sf.Duplicates)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    ∃ result next out, sf.Reader.collection reader input nodes .List duplicates =
        .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val + 1 ∧
      (result = .Ok () → reader.used.val < next.used.val) ∧
      HasReaderSearchWork input nodes.val.length reader.at.val next.at.val ∧
      (∃ scans, CollectionLaunchScanRun (translatedCollectionLoop input .List duplicates) input
        .List duplicates reader nodes listRoot result next out scans) ∧
      CollectionOutcome input result next out nodes reader.used listRoot (listModel input reader.used)
        (collectionValues StructuredFields.member (fun entries member => member :: entries)
          (chars.length + 1) [] chars) := by
  let loop := translatedCollectionLoop input .List duplicates
  have create : sf.Node.new .List = .ok listRoot := rfl
  have run : sf.Reader.collection reader input nodes .List duplicates = collectionLaunch loop reader nodes listRoot := by
    simp only [sf.Reader.collection, create, bind_ok]
    rfl
  rw [run]
  exact collection_launch_refines input reader nodes .List duplicates listRoot loop (listModel input reader.used)
    StructuredFields.member (fun entries member => member :: entries) [] rfl (list_loop_step input duplicates reader.used)
    (list_member_refines input duplicates reader.used) (list_model_link_root input reader.used)
    (fun _ _ => .empty _) cursor arena

private theorem spaces_at_end (input : Slice U8) (reader : sf.Reader)
    (ended : reader.at = Slice.len input) : reader.spaces input = .ok reader := by
  have suffix : input.val.drop reader.at.val = [] := by simp [ended]
  rw [sf.Reader.spaces, sf.Reader.spaces_loop]
  simp [sf.Reader.peek, byte_from_drop, suffix]

/-- The public translated List parser agrees with the RFC List grammar on
    any input, allowing an exhausted caller-provided arena. -/
theorem parse_list_refines_with_scans (input : Slice U8) (nodes : Slice sf.Node) :
    ∃ result out, sf.parse input .List nodes = .ok (result, out) ∧
      out.val.length = nodes.val.length ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length ∧
      (∃ scans, CollectionFieldScanRun input .List nodes result out scans) ∧
      (result = .Err .Capacity ∧ nodes.val.length ≤ input.val.length + 1 ∨
        match StructuredFields.parse .list (input.val.map charOf) with
        | some (.list values) =>
          ∃ used, result = .Ok used ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length + 1 ∧
            ListRepresents input used out 0#usize values
        | _ => result = .Err .Syntax) := by
  let initial : sf.Reader := ⟨0#usize, 0#usize⟩
  obtain ⟨start, spaces, startUsed, startForward, cursor, _, trim, leadingCount⟩ :=
    spaces_refines_with_work initial input (by simp [initial])
  change sf.Reader.spaces ⟨0#usize, 0#usize⟩ input = .ok start at spaces
  change start.used = 0#usize at startUsed
  have leading : SpacesScanRun input ⟨0#usize, 0#usize⟩ start :=
    ⟨spaces, startForward, cursor, leadingCount⟩
  let chars := (input.val.drop start.at.val).map charOf
  have trimmed : chars = (input.val.map charOf).dropWhile StructuredFields.sp := by
    simpa [initial, chars] using trim
  let parsed := collectionValues StructuredFields.member (fun entries member => member :: entries)
    (chars.length + 1) [] chars
  have rfc : StructuredFields.parse .list (input.val.map charOf) =
      parsed.map (fun entries => .list entries.reverse) := by
    dsimp only [parsed]
    rw [StructuredFields.parse_list_grammar, ← trimmed]
    generalize chars = wire
    cases wire <;> simp [collectionValues, Functor.map, Option.map_map, Function.comp_def]
  rw [rfc]
  obtain ⟨result, next, out, readerRun, _, bounds, _, usage, size, credit, allocated, measured, ⟨scans, launch⟩, outcome⟩ :=
    list_collection_refines input start nodes .Overwrite cursor (by simp [startUsed])
  have scan : CollectionReadScanRun input .List start nodes result next out scans :=
    ⟨readerRun, bounds, _, rfl, launch⟩
  have work := measured.full_input bounds
  change CollectionOutcome input result next out nodes start.used listRoot (listModel input start.used) parsed at outcome
  have budget : next.used.val ≤ input.val.length + 1 := by
    rw [startUsed] at credit
    simp only [UScalar.ofNatCore_val_eq] at credit
    omega
  rcases outcome with ⟨rfl, full⟩ | outcome
  · have run : sf.parse input .List nodes = .ok (.Err .Capacity, out) := by
      simp [sf.parse, sf.parse_field, spaces, readerRun, branch_error, residual_error]
    exact ⟨.Err .Capacity, out, run, size, work, ⟨_, .rejected run leading scan⟩,
      .inl ⟨rfl, full ▸ budget⟩⟩
  · cases answer : parsed with
    | none =>
      rw [answer] at outcome
      subst result
      have run : sf.parse input .List nodes = .ok (.Err .Syntax, out) := by
        simp [sf.parse, sf.parse_field, spaces, readerRun, branch_error, residual_error]
      exact ⟨.Err .Syntax, out, run, size, work, ⟨_, .rejected run leading scan⟩, .inr rfl⟩
    | some entries =>
      rw [answer] at outcome
      obtain ⟨rfl, ended, chain, root, model⟩ := outcome
      have rootLive : (0#usize).val < next.used.val := by simpa only [startUsed] using allocated rfl
      have trailing := spaces_scan_run (spaces_at_end input next ended) bounds
      have run : sf.parse input .List nodes = .ok (.Ok next.used, out) := by
        simp [sf.parse, sf.parse_field, spaces, readerRun, branch_ok, trailing.run, ended]
      refine ⟨.Ok next.used, out, run, size, work, ⟨_, .accepted run leading scan trailing ended⟩,
        .inr ⟨next.used, rfl, usage, budget, rootLive, chain, ?_, ?_⟩⟩
      · simpa only [startUsed, listRoot] using root
      · simpa only [listModel, startUsed] using model

theorem parse_list_refines (input : Slice U8) (nodes : Slice sf.Node) :
    ∃ result out, sf.parse input .List nodes = .ok (result, out) ∧
      out.val.length = nodes.val.length ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length ∧
      (result = .Err .Capacity ∧ nodes.val.length ≤ input.val.length + 1 ∨
        match StructuredFields.parse .list (input.val.map charOf) with
        | some (.list values) =>
          ∃ used, result = .Ok used ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length + 1 ∧
            ListRepresents input used out 0#usize values
        | _ => result = .Err .Syntax) := by
  obtain ⟨result, out, run, size, work, _, outcome⟩ := parse_list_refines_with_scans input nodes
  exact ⟨result, out, run, size, work, outcome⟩

private def dictionaryRoot : sf.Node :=
  ⟨.Dictionary, sf.Span.EMPTY, sf.NONE, sf.NONE, sf.NONE⟩

private def dictionaryPut (values : StructuredFields.OrderedMap StructuredFields.Member)
    (entry : StructuredFields.Key × StructuredFields.Member) : StructuredFields.OrderedMap StructuredFields.Member :=
  StructuredFields.put entry.1 entry.2 values

private theorem dictionary_member_put_refines (input : Slice U8) (root : Usize) :
    CollectionMemberRefinesWithScans input .Dictionary .Overwrite root dictionaryRoot StructuredFields.entry
      dictionaryPut (DictionaryArena input (root.val + 1)) := by
  intro reader nodes chain entries cursor arena live rootRead represented
  obtain ⟨result, next, out, run, forward, bounded, grows, usage, size, credit, progress,
    paramWork, ⟨scans, scan⟩, keySpan, outcome⟩ :=
    dictionary_member_refines_with_scans input reader nodes cursor arena
  rcases outcome with ⟨rfl, full⟩ | outcome
  · have readMember : sf.Reader.collection_member reader input nodes chain .Dictionary .Overwrite =
        .ok (.Err .Capacity, next, out, chain) := by
      simp [sf.Reader.collection_member, run, branch_error, residual_error]
    exact ⟨.Err .Capacity, next, out, chain, readMember, forward, bounded, grows, usage, size, credit,
      paramWork.asReaderSearchWork, ⟨scans, .dictionaryRejected readMember scan⟩, .inl ⟨rfl, full⟩⟩
  · cases parsed : StructuredFields.entry ((input.val.drop reader.at.val).map charOf) with
    | none =>
      rw [parsed] at outcome
      subst result
      have readMember : sf.Reader.collection_member reader input nodes chain .Dictionary .Overwrite =
          .ok (.Err .Syntax, next, out, chain) := by
        simp [sf.Reader.collection_member, run, branch_error, residual_error]
      exact ⟨.Err .Syntax, next, out, chain, readMember, forward, bounded, grows, usage, size, credit,
        paramWork.asReaderSearchWork, ⟨scans, .dictionaryRejected readMember scan⟩, .inr rfl⟩
    | some pair =>
      obtain ⟨⟨key, member⟩, tail⟩ := pair
      rw [parsed] at outcome
      obtain ⟨rfl, value, tailEq, frame⟩ := outcome
      obtain ⟨linked, final, inserted, finalSize, model, unchanged, node, indices, read, walk, valid, keys, _⟩ :=
        dictionary_arena_insert_with_work input (root.val + 1) nodes out reader.used next.used
          chain entries key member (by omega) usage represented value frame
      have finalRoot : final.val[root.val]? = some dictionaryRoot := by
        rw [take_reads _ _ _ unchanged _ (by omega), take_reads _ _ _ frame _ live, rootRead]
      obtain ⟨tests, nested⟩ := paramWork
      obtain ⟨start, keyNonempty, keyEnd⟩ := keySpan reader.used node rfl read
      have lookup : Slice.index_usize out reader.used = .ok node := by simp [Slice.index_usize, read]
      have work : HasReaderSearchWork input nodes.val.length reader.at.val next.at.val :=
        ⟨tests, _, .dictionary nested lookup walk valid keys ⟨start.le, keyNonempty, keyEnd⟩ size inserted⟩
      have readMember : sf.Reader.collection_member reader input nodes chain .Dictionary .Overwrite =
          .ok (.Ok (), next, final, linked) := by
        simp [sf.Reader.collection_member, run, branch_ok, inserted]
      exact ⟨.Ok (), next, final, linked, readMember, forward, bounded, grows, by rwa [finalSize],
        finalSize.trans size, credit, work, ⟨scans, .dictionaryAccepted readMember scan inserted⟩,
        .inr ⟨rfl, progress _ rfl, tailEq, finalRoot, model⟩⟩

private theorem dictionary_collection_refines (input : Slice U8) (reader : sf.Reader)
    (nodes : Slice sf.Node)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    ∃ result next out, sf.Reader.collection reader input nodes .Dictionary .Overwrite =
        .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val + 1 ∧
      (result = .Ok () → reader.used.val < next.used.val) ∧
      HasReaderSearchWork input nodes.val.length reader.at.val next.at.val ∧
      (∃ scans, CollectionLaunchScanRun (translatedCollectionLoop input .Dictionary .Overwrite) input
        .Dictionary .Overwrite reader nodes dictionaryRoot result next out scans) ∧
      CollectionOutcome input result next out nodes reader.used dictionaryRoot
        (DictionaryArena input (reader.used.val + 1))
        (collectionValues StructuredFields.entry dictionaryPut (chars.length + 1) [] chars) := by
  let loop := translatedCollectionLoop input .Dictionary .Overwrite
  have create : sf.Node.new .Dictionary = .ok dictionaryRoot := rfl
  have run : sf.Reader.collection reader input nodes .Dictionary .Overwrite =
      collectionLaunch loop reader nodes dictionaryRoot := by
    simp only [sf.Reader.collection, create, bind_ok]
    rfl
  rw [run]
  exact collection_launch_refines input reader nodes .Dictionary .Overwrite dictionaryRoot
    loop (DictionaryArena input (reader.used.val + 1)) StructuredFields.entry dictionaryPut [] rfl
    (dictionary_loop_step input .Overwrite reader.used) (dictionary_member_put_refines input reader.used)
    (fun _ _ _ _ model => dictionary_arena_set_before model _ _ (by omega))
    (dictionary_arena_empty input (reader.used.val + 1)) cursor arena

/-- Root and ordered entries of a Dictionary stored in the translated arena. -/
def DictionaryRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (root : Usize)
    (values : StructuredFields.OrderedMap StructuredFields.Member) : Prop :=
  root.val < used.val ∧
  ∃ chain : sf.Chain, nodes.val[root.val]? =
      some ⟨.Dictionary, sf.Span.EMPTY, chain.first, sf.NONE, sf.NONE⟩ ∧
    DictionaryArena input (root.val + 1) used nodes chain values

/-- The public translated Dictionary parser agrees with the RFC Dictionary
    grammar and last-value, first-position semantics on any input,
    allowing an exhausted caller-provided arena. -/
theorem parse_dictionary_refines_with_scans (input : Slice U8) (nodes : Slice sf.Node) :
    ∃ result out, sf.parse input .Dictionary nodes = .ok (result, out) ∧
      out.val.length = nodes.val.length ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length ∧
      (∃ scans, CollectionFieldScanRun input .Dictionary nodes result out scans) ∧
      (result = .Err .Capacity ∧ nodes.val.length ≤ input.val.length + 1 ∨
        match StructuredFields.parse .dictionary (input.val.map charOf) with
        | some (.dictionary values) =>
          ∃ used, result = .Ok used ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length + 1 ∧
            DictionaryRepresents input used out 0#usize values
        | _ => result = .Err .Syntax) := by
  let initial : sf.Reader := ⟨0#usize, 0#usize⟩
  obtain ⟨start, spaces, startUsed, startForward, cursor, _, trim, leadingCount⟩ :=
    spaces_refines_with_work initial input (by simp [initial])
  change sf.Reader.spaces ⟨0#usize, 0#usize⟩ input = .ok start at spaces
  change start.used = 0#usize at startUsed
  have leading : SpacesScanRun input ⟨0#usize, 0#usize⟩ start :=
    ⟨spaces, startForward, cursor, leadingCount⟩
  let chars := (input.val.drop start.at.val).map charOf
  have trimmed : chars = (input.val.map charOf).dropWhile StructuredFields.sp := by
    simpa [initial, chars] using trim
  let parsed := collectionValues StructuredFields.entry dictionaryPut (chars.length + 1) [] chars
  have rfc : StructuredFields.parse .dictionary (input.val.map charOf) = parsed.map .dictionary := by
    dsimp only [parsed]
    rw [StructuredFields.parse_dictionary_grammar, ← trimmed]
    generalize chars = wire
    cases wire
    · simp [collectionValues]
    · simp [collectionValues, Functor.map]
      rfl
  rw [rfc]
  obtain ⟨result, next, out, readerRun, _, bounds, _, usage, size, credit, allocated, measured, ⟨scans, launch⟩, outcome⟩ :=
    dictionary_collection_refines input start nodes cursor (by simp [startUsed])
  have scan : CollectionReadScanRun input .Dictionary start nodes result next out scans :=
    ⟨readerRun, bounds, _, rfl, launch⟩
  have work := measured.full_input bounds
  change CollectionOutcome input result next out nodes start.used dictionaryRoot
    (DictionaryArena input (start.used.val + 1)) parsed at outcome
  have budget : next.used.val ≤ input.val.length + 1 := by
    rw [startUsed] at credit
    simp only [UScalar.ofNatCore_val_eq] at credit
    omega
  rcases outcome with ⟨rfl, full⟩ | outcome
  · have run : sf.parse input .Dictionary nodes = .ok (.Err .Capacity, out) := by
      simp [sf.parse, sf.parse_field, spaces, readerRun, branch_error, residual_error]
    exact ⟨.Err .Capacity, out, run, size, work, ⟨_, .rejected run leading scan⟩,
      .inl ⟨rfl, full ▸ budget⟩⟩
  · cases answer : parsed with
    | none =>
      rw [answer] at outcome
      subst result
      have run : sf.parse input .Dictionary nodes = .ok (.Err .Syntax, out) := by
        simp [sf.parse, sf.parse_field, spaces, readerRun, branch_error, residual_error]
      exact ⟨.Err .Syntax, out, run, size, work, ⟨_, .rejected run leading scan⟩, .inr rfl⟩
    | some values =>
      rw [answer] at outcome
      obtain ⟨rfl, ended, chain, root, model⟩ := outcome
      have rootLive : (0#usize).val < next.used.val := by simpa only [startUsed] using allocated rfl
      have trailing := spaces_scan_run (spaces_at_end input next ended) bounds
      have run : sf.parse input .Dictionary nodes = .ok (.Ok next.used, out) := by
        simp [sf.parse, sf.parse_field, spaces, readerRun, branch_ok, trailing.run, ended]
      refine ⟨.Ok next.used, out, run, size, work, ⟨_, .accepted run leading scan trailing ended⟩,
        .inr ⟨next.used, rfl, usage, budget, rootLive, chain, ?_, ?_⟩⟩
      · simpa only [startUsed, dictionaryRoot] using root
      · simpa only [startUsed] using model

theorem parse_dictionary_refines (input : Slice U8) (nodes : Slice sf.Node) :
    ∃ result out, sf.parse input .Dictionary nodes = .ok (result, out) ∧
      out.val.length = nodes.val.length ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length ∧
      (result = .Err .Capacity ∧ nodes.val.length ≤ input.val.length + 1 ∨
        match StructuredFields.parse .dictionary (input.val.map charOf) with
        | some (.dictionary values) =>
          ∃ used, result = .Ok used ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length + 1 ∧
            DictionaryRepresents input used out 0#usize values
        | _ => result = .Err .Syntax) := by
  obtain ⟨result, out, run, size, work, _, outcome⟩ := parse_dictionary_refines_with_scans input nodes
  exact ⟨result, out, run, size, work, outcome⟩

end HttpsigInterface
