module

public import HttpsigProofs.Lemmas.DictionaryArena
public import StructuredFields.Ascii
import all FictionetProtoHttpsig.Groups.sf_Reader_collection_loop0

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface


namespace CollectionInternal
theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run


end CollectionInternal
open CollectionInternal

namespace CollectionInternal
theorem branch_error {α : Type} (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err error) =
      .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) error)
  exact run


end CollectionInternal

namespace CollectionInternal
theorem residual_error {α : Type} (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame sf.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame sf.Error) error error rfl)
  exact run


end CollectionInternal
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

namespace CollectionInternal
def afterCollectionMember (input : Slice U8) (loop : CollectionLoop)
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

def collectionStep (input : Slice U8) (kind : sf.FieldKind) (duplicates : sf.Duplicates)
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


end CollectionInternal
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


namespace CollectionInternal
theorem list_loop_step (input : Slice U8) (duplicates : sf.Duplicates) (root : Usize) :
    ∀ reader nodes chain, sf.Reader.collection_loop0 reader input nodes duplicates root chain =
      collectionStep input .List duplicates root
        (fun next out linked => sf.Reader.collection_loop0 next input out duplicates root linked)
        reader nodes chain := by
  intro reader nodes chain
  rw [sf.Reader.collection_loop0]
  rfl


end CollectionInternal

namespace CollectionInternal
theorem dictionary_loop_step (input : Slice U8) (duplicates : sf.Duplicates) (root : Usize) :
    ∀ reader nodes chain, sf.Reader.collection_loop1 reader input nodes duplicates root chain =
      collectionStep input .Dictionary duplicates root
        (fun next out linked => sf.Reader.collection_loop1 next input out duplicates root linked)
        reader nodes chain := by
  intro reader nodes chain
  rw [sf.Reader.collection_loop1]
  rfl


end CollectionInternal
private theorem at_end (input : Slice U8) (cursor : Usize) (bound : cursor.val ≤ input.val.length) :
    cursor = Slice.len input ↔ (input.val.drop cursor.val).isEmpty = true := by
  rw [List.isEmpty_iff, List.drop_eq_nil_iff]
  constructor
  · intro same
    simp [same]
  · intro past
    apply UScalar.eq_imp
    simpa using (show cursor.val = input.val.length by omega)


namespace CollectionInternal
theorem input_length (input : Slice U8) (cursor : Usize) :
    ((input.val.drop cursor.val).map charOf).length = input.val.length - cursor.val := by
  simp


end CollectionInternal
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


namespace CollectionInternal
def CollectionOutcome (input : Slice U8) (result : core.result.Result Unit sf.Error)
    (next : sf.Reader) (out prior : Slice sf.Node) (root : Usize) (rootNode : sf.Node)
    (model : CollectionArena σ) (expected : Option σ) : Prop :=
  result = .Err .Capacity ∧ next.used.val = prior.val.length ∨
  match expected with
  | none => result = .Err .Syntax
  | some values =>
    result = .Ok () ∧ next.at = Slice.len input ∧
    ∃ chain, out.val[root.val]? = some { rootNode with children := chain.first } ∧
      model next.used out chain values


end CollectionInternal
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


namespace CollectionInternal
theorem collection_loop_refines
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


end CollectionInternal

end HttpsigInterface
