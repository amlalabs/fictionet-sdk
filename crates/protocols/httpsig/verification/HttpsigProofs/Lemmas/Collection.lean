module

public import HttpsigProofs.Lemmas.Collection.Core
public import HttpsigProofs.Lemmas.ItemEntrypoint
import all FictionetProtoHttpsig.Groups.sf_Reader_collection_loop0
import all FictionetProtoHttpsig.Groups.sf_Reader_collection_member

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

open CollectionInternal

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
    have newChain : sf.Chain.new = .ok chain := chain_new_eq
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
  have create : sf.Node.new .List = .ok listRoot := node_new_eq .List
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
  have bound : reader.at.val ≤ input.val.length := by simp [ended]
  obtain ⟨next, run, used, forward, nextBound, _, _⟩ := spaces_refines reader input bound
  have hlen : reader.at.val = input.val.length := by simpa using congrArg UScalar.val ended
  have hat : next.at = reader.at := UScalar.eq_imp _ _ (by omega)
  have hnext : next = reader := by cases next; cases reader; simp_all
  rwa [hnext] at run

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
    ⟨readerRun, bounds, _, node_new_eq .List, launch⟩
  have work := measured.full_input bounds
  change CollectionOutcome input result next out nodes start.used listRoot (listModel input start.used) parsed at outcome
  have budget : next.used.val ≤ input.val.length + 1 := by
    rw [startUsed] at credit
    simp only [UScalar.ofNatCore_val_eq] at credit
    omega
  rcases outcome with ⟨rfl, full⟩ | outcome
  · have run : sf.parse input .List nodes = .ok (.Err .Capacity, out) :=
      parse_collection_err input .List nodes out start next .Capacity (.inl rfl) spaces readerRun
    exact ⟨.Err .Capacity, out, run, size, work, ⟨_, .rejected run leading scan⟩,
      .inl ⟨rfl, full ▸ budget⟩⟩
  · cases answer : parsed with
    | none =>
      rw [answer] at outcome
      subst result
      have run : sf.parse input .List nodes = .ok (.Err .Syntax, out) :=
        parse_collection_err input .List nodes out start next .Syntax (.inl rfl) spaces readerRun
      exact ⟨.Err .Syntax, out, run, size, work, ⟨_, .rejected run leading scan⟩, .inr rfl⟩
    | some entries =>
      rw [answer] at outcome
      obtain ⟨rfl, ended, chain, root, model⟩ := outcome
      have rootLive : (0#usize).val < next.used.val := by simpa only [startUsed] using allocated rfl
      have trailing := spaces_scan_run (spaces_at_end input next ended) bounds
      have run : sf.parse input .List nodes = .ok (.Ok next.used, out) :=
        parse_collection_ok input .List nodes out start next next (.inl rfl) spaces readerRun trailing.run ended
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
  have create : sf.Node.new .Dictionary = .ok dictionaryRoot := node_new_eq .Dictionary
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
    ⟨readerRun, bounds, _, node_new_eq .Dictionary, launch⟩
  have work := measured.full_input bounds
  change CollectionOutcome input result next out nodes start.used dictionaryRoot
    (DictionaryArena input (start.used.val + 1)) parsed at outcome
  have budget : next.used.val ≤ input.val.length + 1 := by
    rw [startUsed] at credit
    simp only [UScalar.ofNatCore_val_eq] at credit
    omega
  rcases outcome with ⟨rfl, full⟩ | outcome
  · have run : sf.parse input .Dictionary nodes = .ok (.Err .Capacity, out) :=
      parse_collection_err input .Dictionary nodes out start next .Capacity (.inr rfl) spaces readerRun
    exact ⟨.Err .Capacity, out, run, size, work, ⟨_, .rejected run leading scan⟩,
      .inl ⟨rfl, full ▸ budget⟩⟩
  · cases answer : parsed with
    | none =>
      rw [answer] at outcome
      subst result
      have run : sf.parse input .Dictionary nodes = .ok (.Err .Syntax, out) :=
        parse_collection_err input .Dictionary nodes out start next .Syntax (.inr rfl) spaces readerRun
      exact ⟨.Err .Syntax, out, run, size, work, ⟨_, .rejected run leading scan⟩, .inr rfl⟩
    | some values =>
      rw [answer] at outcome
      obtain ⟨rfl, ended, chain, root, model⟩ := outcome
      have rootLive : (0#usize).val < next.used.val := by simpa only [startUsed] using allocated rfl
      have trailing := spaces_scan_run (spaces_at_end input next ended) bounds
      have run : sf.parse input .Dictionary nodes = .ok (.Ok next.used, out) :=
        parse_collection_ok input .Dictionary nodes out start next next (.inr rfl) spaces readerRun trailing.run ended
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
