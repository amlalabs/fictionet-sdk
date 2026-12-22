module

public import HttpsigProofs.Lemmas.Parameter
public import HttpsigProofs.Lemmas.KeyWork
import all FictionetProtoHttpsig.Groups.sf_Chain
import all FictionetProtoHttpsig.Groups.sf_Reader_params_loop
import all FictionetProtoHttpsig.Groups.sf_Reader_peek

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The arena interpretation supplied by the caller relates a chain and a
    used-prefix length to its RFC ordered map. -/
abbrev ParameterArena := Usize → Slice sf.Node → sf.Chain → StructuredFields.Parameters → Prop

/-- Representation obligations for the deterministic arena update selected
    by the translated chain search. The first identifies the old chain in
    the arena after a fresh node is written. The second interprets the
    overwrite or append as RFC ordered-map insertion. -/
def ParameterInsertion (represents : sf.Bare → StructuredFields.Bare → Prop)
    (model : ParameterArena) (input : Slice U8) : Prop :=
  ∀ (chain : sf.Chain) (nodes out : Slice sf.Node) (index used : Usize)
    (entries : StructuredFields.Parameters) (keySpan : sf.Span) (wire : sf.Bare)
    (key : StructuredFields.Key) (value : StructuredFields.Bare),
    model index nodes chain entries →
    index.val < nodes.val.length →
    used.val = index.val + 1 →
    out.val = nodes.val.set index.val (parameterNode keySpan wire) →
    KeySpanValid input keySpan →
    (input.val.slice keySpan.start.val keySpan.end.val).map charOf = key →
    represents wire value →
    ∃ indices, ComponentChain out chain.first indices ∧
      (∀ i ∈ indices, ∀ old, Slice.index_usize out i = .ok old → KeySpanValid input old.key) ∧
      ∃ next final,
        (match firstMatchingKey input out keySpan indices with
        | some (pos, old) => Aeneas.Std.Result.ok (chain, out.set pos { parameterNode keySpan wire with next := old.next })
        | none => sf.Chain.append chain out index) = .ok (next, final) ∧
        final.val.length = nodes.val.length ∧
        model used final next (StructuredFields.put key value entries)

private theorem parameter_marker (c : U8) : charOf c = ';' ↔ c = 59#u8 := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, charOf (octet i) = ';' ↔ octet i = 59#u8 := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

private theorem parameter_rfc_step (body : List Char) (fuel : Nat) (entries : StructuredFields.Parameters) :
    StructuredFields.parameters (fuel + 1) entries (';' :: body) =
      (parameterAfterSemicolon body).bind (fun (key, value, tail) =>
        StructuredFields.parameters fuel (StructuredFields.put key value entries) tail) := by
  simp only [StructuredFields.parameters, parameterAfterSemicolon]
  cases StructuredFields.key (body.dropWhile StructuredFields.sp) with
  | none => rfl
  | some pair =>
    obtain ⟨key, suffix⟩ := pair
    change (StructuredFields.parameterValue suffix).bind
        (fun (value, tail) => StructuredFields.parameters fuel (StructuredFields.put key value entries) tail) =
      ((StructuredFields.parameterValue suffix).bind (fun (value, tail) => some (key, value, tail))).bind
        (fun (key, value, tail) => StructuredFields.parameters fuel (StructuredFields.put key value entries) tail)
    cases StructuredFields.parameterValue suffix <;> rfl

private theorem parameter_rfc_stop (chars : List Char) (fuel : Nat)
    (entries : StructuredFields.Parameters) (marker : chars.head? ≠ some ';') :
    StructuredFields.parameters (fuel + 1) entries chars = some (entries, chars) := by
  cases chars with
  | nil => rfl
  | cons c rest =>
    rw [StructuredFields.parameters.eq_3]
    intro more eq
    exact marker (congrArg List.head? eq)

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

private theorem new_parameter_read (nodes out : Slice sf.Node) (index : Usize) (node : sf.Node)
    (room : index.val < nodes.val.length)
    (update : out.val = nodes.val.set index.val node) :
    Slice.index_usize out index = .ok node := by
  have atIndex : out.val[index.val]? = some node := by
    rw [update, List.getElem?_set_self room]
  simp [Slice.index_usize, atIndex]

private theorem parameter_insert_exec
    (input : Slice U8) (chain : sf.Chain) (out : Slice sf.Node) (index : Usize)
    (node : sf.Node) (indices : List Usize)
    (walk : ComponentChain out chain.first indices)
    (slot : Slice.index_usize out index = .ok node)
    (valid : KeySpanValid input node.key)
    (keys : ∀ i ∈ indices, ∀ old, Slice.index_usize out i = .ok old → KeySpanValid input old.key)
    (next : sf.Chain) (final : Slice sf.Node)
    (update :
      (match firstMatchingKey input out node.key indices with
      | some (pos, old) => Aeneas.Std.Result.ok (chain, out.set pos { node with next := old.next })
      | none => sf.Chain.append chain out index) = .ok (next, final)) :
    sf.Chain.insert chain input out index .Overwrite = .ok (.Ok (), next, final) := by
  rw [chain_insert_refines chain input out index node .Overwrite indices walk slot valid keys]
  cases found : firstMatchingKey input out node.key indices with
  | none =>
    simp only [found] at update ⊢
    simp [update]
  | some pair =>
    obtain ⟨pos, old⟩ := pair
    simp only [found] at update ⊢
    simp only [Result.ok.injEq, Prod.mk.injEq] at update
    obtain ⟨rfl, rfl⟩ := update
    rfl

/-- Execution of the translated Parameters loop. The two counts record the
    guards and ordered-map search, and the guards and Parameter scans.
    Each terminating branch accounts for its final guard. -/
inductive ParameterWorkRun (input : Slice U8) :
    sf.Reader → Slice sf.Node → sf.Chain → core.result.Result Usize sf.Error →
    sf.Reader → Slice sf.Node → Nat → Nat → Prop where
  | stop (peek : sf.Reader.peek reader input = .ok octet) (done : octet ≠ 59#u8) :
      ParameterWorkRun input reader nodes chain (.Ok chain.first) reader nodes 1 1
  | rejected (peek : sf.Reader.peek reader input = .ok 59#u8)
      (read : ParameterScanRun input reader nodes (.Err error) next out scanned)
      (forward : reader.at.val ≤ next.at.val) (size : out.val.length = nodes.val.length) :
      ParameterWorkRun input reader nodes chain (.Err error) next out 1 (1 + scanned)
  | inserted (peek : sf.Reader.peek reader input = .ok 59#u8)
      (read : ParameterScanRun input reader nodes (.Ok index) next out scanned)
      (nodeRead : Slice.index_usize out index = .ok node)
      (walk : ComponentChain out chain.first indices)
      (valid : KeySpanValid input node.key)
      (keys : ∀ i ∈ indices, ∀ old, Slice.index_usize out i = .ok old → KeySpanValid input old.key)
      (within : reader.at.val < node.key.start.val ∧ node.key.start.val < node.key.end.val ∧
        node.key.end.val ≤ next.at.val)
      (size : out.val.length = nodes.val.length)
      (insert : sf.Chain.insert chain input out index .Overwrite = .ok (.Ok (), linked, final))
      (kept : final.val.length = nodes.val.length)
      (rest : ParameterWorkRun input next final linked result stop last tests remaining) :
      ParameterWorkRun input reader nodes chain result stop last
        (1 + (searchKeysWithWork input out node.key indices).2 + tests) (1 + scanned + remaining)

abbrev ParameterSearchRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (chain : sf.Chain) (result : core.result.Result Usize sf.Error)
    (next : sf.Reader) (out : Slice sf.Node) (tests : Nat) : Prop :=
  ∃ scans, ParameterWorkRun input reader nodes chain result next out tests scans

abbrev ParametersScanRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (result : core.result.Result Usize sf.Error) (next : sf.Reader) (out : Slice sf.Node)
    (scans : Nat) : Prop :=
  ∃ tests, ParameterWorkRun input reader nodes ⟨sf.NONE, sf.NONE⟩ result next out tests scans

theorem parameters_scans
    (trace : ParameterSearchRun input reader nodes ⟨sf.NONE, sf.NONE⟩ result next out tests) :
    ∃ scans, ParametersScanRun input reader nodes result next out scans := by
  obtain ⟨scans, trace⟩ := trace
  exact ⟨scans, tests, trace⟩

theorem parameter_search_run_erases
    (trace : ParameterSearchRun input reader nodes chain result next out tests) :
    sf.Reader.params_loop reader input nodes chain = .ok (result, next, out) := by
  obtain ⟨_, trace⟩ := trace
  induction trace with
  | stop peek done =>
    rw [sf.Reader.params_loop]
    simp [peek, done]
  | rejected peek read _ _ =>
    rw [sf.Reader.params_loop]
    simp [peek, read.erase, branch_error, residual_error]
  | inserted peek read _ _ _ _ _ _ insert _ _ ih =>
    rw [sf.Reader.params_loop]
    simp [peek, read.erase, branch_ok, insert, ih]

theorem parameters_scan_run_erases
    (trace : ParametersScanRun input reader nodes result next out scans) :
    sf.Reader.params reader input nodes = .ok (result, next, out) := by
  obtain ⟨tests, trace⟩ := trace
  have run := parameter_search_run_erases (tests := tests) ⟨scans, trace⟩
  simp [sf.Reader.params, sf.Chain.new, bind_ok, run]

/-- The Parameters loop guards and key comparisons cost at most two
    arena-sized units per consumed octet plus the terminating guard.
    The bound includes syntax errors and exhaustion of the caller's arena. -/
theorem parameter_search_work_bound
    (trace : ParameterSearchRun input reader nodes chain result next out tests) :
    reader.at.val ≤ next.at.val ∧
      tests ≤ (next.at.val - reader.at.val) * (2 * (nodes.val.length + 1)) + 1 := by
  obtain ⟨_, trace⟩ := trace
  induction trace with
  | stop => simp
  | rejected _ _ forward _ => exact ⟨forward, by omega⟩
  | @inserted reader nodes index next out scanned node indices chain linked final result stop last tests remaining
      _ _ _ walk _ _ within size _ kept _ ih =>
    obtain ⟨start, nonempty, stopKey⟩ := within
    obtain ⟨forward, restBound⟩ := ih
    rw [kept] at restBound
    obtain ⟨_, searched⟩ := search_keys_work_bound input out node.key indices
    have bytes : (keyOctets input node.key).length ≤ node.key.end.val - node.key.start.val := by
      simp [keyOctets, List.slice]
    have width : (keyOctets input node.key).length + 2 ≤ (next.at.val - reader.at.val) * 2 := by
      omega
    have slots := component_chain_bound walk
    rw [size] at slots
    have searchBound : (searchKeysWithWork input out node.key indices).2 ≤
        (next.at.val - reader.at.val) * (2 * nodes.val.length) := by
      calc
        _ ≤ nodes.val.length * ((next.at.val - reader.at.val) * 2) :=
          searched.trans (Nat.mul_le_mul slots width)
        _ = _ := by ac_rfl
    have spent : 1 + (searchKeysWithWork input out node.key indices).2 ≤
        (next.at.val - reader.at.val) * (2 * (nodes.val.length + 1)) := by
      rw [Nat.mul_add 2, Nat.mul_one, Nat.mul_add]
      omega
    have split : stop.at.val - reader.at.val =
        (next.at.val - reader.at.val) + (stop.at.val - next.at.val) := by omega
    rw [split, Nat.add_mul]
    exact ⟨by omega, by omega⟩

private theorem parameter_loop_scan_bound
    (trace : ParameterWorkRun input reader nodes chain result next out tests scans) :
    reader.at.val ≤ next.at.val ∧ scans ≤ 32 * (next.at.val - reader.at.val) + 1 := by
  induction trace with
  | stop => simp
  | rejected _ read forward _ =>
    obtain ⟨_, _, budget⟩ := read.budget
    exact ⟨forward, by omega⟩
  | @inserted reader nodes index next out scanned node indices chain linked final result stop last tests remaining
      _ read _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨_, progress, budget⟩ := read.budget
    obtain ⟨forward, rest⟩ := ih
    exact ⟨by omega, by omega⟩

/-- The translated Parameters loop charges each guard once and each
    Parameter's own lexical scans, including rejection and arena exhaustion. -/
theorem parameters_scan_run_bound
    (trace : ParametersScanRun input reader nodes result next out scans) :
    reader.at.val ≤ next.at.val ∧ scans ≤ 32 * (next.at.val - reader.at.val) + 1 := by
  obtain ⟨_, trace⟩ := trace
  exact parameter_loop_scan_bound trace

/-- The loop follows the RFC Parameters parser under the explicit one-node
    arena interpretation obligation. The cursor and arena usage stay within
    their slices on all results. It may report Capacity on an exhausted arena. -/
theorem params_loop_refines (represents : sf.Bare → StructuredFields.Bare → Prop)
    (model : ParameterArena) (input : Slice U8) (bare : ParameterBareRefines represents input)
    (implicitTrue : represents (.Boolean .True) (.boolean true))
    (insertion : ParameterInsertion represents model input)
    (fuel : Nat) (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain)
    (entries : StructuredFields.Parameters) (cursor : reader.at.val ≤ input.val.length)
    (arena : reader.used.val ≤ nodes.val.length) (rep : model reader.used nodes chain entries)
    (enough : input.val.length - reader.at.val < fuel) :
    ∃ result next out tests, sf.Reader.params_loop reader input nodes chain = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      ParameterSearchRun input reader nodes chain result next out tests ∧
      (result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
        match StructuredFields.parameters fuel entries ((input.val.drop reader.at.val).map charOf) with
        | none => result = .Err .Syntax
        | some (values, tail) =>
          ∃ final, result = .Ok final.first ∧ model next.used out final values ∧
            (input.val.drop next.at.val).map charOf = tail) := by
  induction fuel generalizing reader nodes chain entries with
  | zero => omega
  | succ fuel ih =>
    let bytes := input.val.drop reader.at.val
    have peek := byte_from_drop input reader.at
    by_cases opening : bytes.head? = some 59#u8
    · obtain ⟨body, bodyEq⟩ : ∃ body, bytes = 59#u8 :: body := by
        cases shape : bytes with
        | nil => simp [shape] at opening
        | cons c body =>
          have eq : c = 59#u8 := by simpa [shape] using opening
          exact ⟨body, by rw [eq]⟩
      have mark : input.val.drop reader.at.val = 59#u8 :: body := bodyEq
      have peekSemi : sf.byte input reader.at = .ok 59#u8 := by simpa [mark] using peek
      have tagged : sf.Reader.peek reader input = .ok 59#u8 := peekSemi
      have parameter := parameter_refines_with_scans represents input reader nodes body mark arena bare implicitTrue
      obtain ⟨result, next, out, read, advanced, bounded, usedBound, ⟨scanned, scan, _⟩, agreement⟩ := parameter
      have remaining : input.val.length - next.at.val < fuel := by omega
      have rfcWidth : ((input.val.drop reader.at.val).map charOf) = ';' :: body.map charOf := by
        rw [mark]
        rfl
      rw [rfcWidth, parameter_rfc_step]
      cases rfc : parameterAfterSemicolon (body.map charOf) with
      | none =>
        rw [rfc] at agreement
        obtain ⟨rfl, used, unchanged⟩ := agreement
        subst out
        refine ⟨.Err .Syntax, next, nodes, 1, ?_, by omega, bounded, by simp [used], usedBound, rfl,
          by rw [used]; omega, ⟨1 + scanned, .rejected tagged scan advanced.le rfl⟩, ?_⟩
        · rw [sf.Reader.params_loop]
          simp [sf.Reader.peek, peekSemi, read, branch_error, residual_error]
        · exact .inr rfl
      | some triple =>
        obtain ⟨key, value, tail⟩ := triple
        rw [rfc] at agreement
        obtain ⟨tailEq, alloc⟩ := agreement
        by_cases room : reader.used.val < nodes.val.length
        · rw [ite_eq_left room] at alloc
          obtain ⟨keySpan, wire, keyStart, start, finish, keyEq, wireValue, rfl, used, updated⟩ := alloc
          have valid : KeySpanValid input keySpan := ⟨by omega, by omega⟩
          have slot := new_parameter_read nodes out reader.used (parameterNode keySpan wire) room updated
          obtain ⟨indices, walk, keys, linked, final, update, finalSize, modelNext⟩ :=
            insertion chain nodes out reader.used next.used entries keySpan wire key value
              rep room used updated valid keyEq wireValue
          have inserted := parameter_insert_exec input chain out reader.used (parameterNode keySpan wire)
            indices walk slot valid keys linked final update
          obtain ⟨res, after, resultNodes, _, run, forward, endBound, usedForward, usage, length, credit, trace, outcome⟩ :=
            ih next final linked (StructuredFields.put key value entries)
              bounded (by omega) modelNext remaining
          have writtenSize : out.val.length = nodes.val.length := by simp [updated]
          obtain ⟨remainingScans, trace⟩ := trace
          refine ⟨res, after, resultNodes, _, ?_, by omega, endBound, by omega, usage, by omega, by omega,
            ⟨1 + scanned + remainingScans,
              .inserted tagged scan slot walk valid keys ⟨keyStart, start, finish⟩ writtenSize inserted finalSize trace⟩, ?_⟩
          · rw [sf.Reader.params_loop]
            simp [sf.Reader.peek, peekSemi, read, branch_ok, inserted, run]
          · rw [tailEq, finalSize] at outcome
            exact outcome
        · rw [ite_eq_right room] at alloc
          obtain ⟨rfl, used, unchanged⟩ := alloc
          subst out
          refine ⟨.Err .Capacity, next, nodes, 1, ?_, by omega, bounded, by simp [used], usedBound, rfl,
            by rw [used]; omega, ⟨1 + scanned, .rejected tagged scan advanced.le rfl⟩, ?_⟩
          · rw [sf.Reader.params_loop]
            simp [sf.Reader.peek, peekSemi, read, branch_error, residual_error]
          · exact .inl ⟨rfl, by rw [used]; omega⟩
    · have nonSemi : bytes.head?.getD 0#u8 ≠ 59#u8 := by
        intro eq
        cases shape : bytes.head? with
        | none => simp [shape] at eq
        | some first =>
          have same : first = 59#u8 := by simpa only [shape, Option.getD_some] using eq
          exact opening (same ▸ shape)
      have noSemiChar : (bytes.map charOf).head? ≠ some ';' := by
        rw [List.head?_map]
        cases shape : bytes.head? with
        | none => simp
        | some first =>
          intro eq
          apply opening
          have isSemi : first = 59#u8 := (parameter_marker first).mp (by simpa using eq)
          exact isSemi ▸ shape
      have shows : sf.Reader.peek reader input = .ok (bytes.head?.getD 0#u8) := peek
      refine ⟨.Ok chain.first, reader, nodes, 1, ?_, Nat.le_refl _, cursor, Nat.le_refl _, arena, rfl, by rfl,
        ⟨1, .stop shows nonSemi⟩, ?_⟩
      · rw [sf.Reader.params_loop]
        simp only [sf.Reader.peek, peek, bind_ok, show (input.val.drop reader.at.val).head?.getD 0#u8 ≠
          59#u8 from nonSemi, ite_false]
      · rw [parameter_rfc_stop _ _ _ noSemiChar]
        exact .inr ⟨chain, rfl, rep, rfl⟩

/-- The public Parameters reader starts an empty chain. Its RFC fuel is the
    remaining input length plus one. -/
theorem params_refines (represents : sf.Bare → StructuredFields.Bare → Prop)
    (model : ParameterArena) (input : Slice U8) (bare : ParameterBareRefines represents input)
    (implicitTrue : represents (.Boolean .True) (.boolean true))
    (insertion : ParameterInsertion represents model input)
    (reader : sf.Reader) (nodes : Slice sf.Node)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length)
    (empty : model reader.used nodes ⟨sf.NONE, sf.NONE⟩ []) :
    let chars := (input.val.drop reader.at.val).map charOf
    ∃ result next out tests, sf.Reader.params reader input nodes = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      ParameterSearchRun input reader nodes ⟨sf.NONE, sf.NONE⟩ result next out tests ∧
      (result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
        match StructuredFields.parameters (chars.length + 1) [] chars with
        | none => result = .Err .Syntax
        | some (values, tail) =>
          ∃ final, result = .Ok final.first ∧ model next.used out final values ∧
            (input.val.drop next.at.val).map charOf = tail) := by
  let chars := (input.val.drop reader.at.val).map charOf
  have enough : input.val.length - reader.at.val < chars.length + 1 := by
    simp [chars]
  obtain ⟨result, next, out, tests, run, lower, upper, used, cap, size, credit, work, outcome⟩ :=
    params_loop_refines represents model input bare implicitTrue insertion (chars.length + 1)
      reader nodes ⟨sf.NONE, sf.NONE⟩ [] cursor arena empty enough
  refine ⟨result, next, out, tests, ?_, lower, upper, used, cap, size, credit, work, outcome⟩
  simp [sf.Reader.params, sf.Chain.new, bind_ok, run]

end HttpsigInterface
