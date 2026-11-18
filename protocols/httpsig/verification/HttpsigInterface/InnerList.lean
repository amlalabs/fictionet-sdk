module

public import HttpsigInterface.ItemChain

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

private theorem peek_delimiter (input : Slice U8) (reader : sf.Reader) (c : U8)
    (nonzero : c ≠ 0#u8) :
    sf.Reader.peek reader input = .ok c ↔
      ((input.val.drop reader.at.val).map charOf).head? = some (charOf c) := by
  rw [sf.Reader.peek, byte_from_drop]
  cases input.val.drop reader.at.val with
  | nil => simp [Ne.symm nonzero]
  | cons first more => simp [byte_char_injective.eq_iff]

theorem read_slot (nodes : Slice sf.Node) (index : Usize) (node : sf.Node)
    (found : nodes.val[index.val]? = some node) :
    ∃ back, Slice.index_mut_usize nodes index = .ok (node, back) ∧
      ∀ next, back next = nodes.set index next := by
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨⟨actual, back⟩, run, same, update⟩ :=
    returns (Slice.index_mut_usize_spec nodes index bound)
  subst actual
  rw [value] at run
  exact ⟨back, run, fun next => congrFun update next⟩

/-- Fresh Inner List root with empty key, child, parameter and sibling links. -/
def innerRoot : sf.Node :=
  ⟨.InnerList, sf.Span.EMPTY, sf.NONE, sf.NONE, sf.NONE⟩

private theorem fresh_inner_root : sf.Node.new .InnerList = .ok innerRoot := rfl

/-- In the arena, an Inner List stores its Item and Parameter chains
    separately. The Item footprints end before the first Parameter slot. -/
def InnerNodeRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (node : sf.Node) (items : List StructuredFields.Item)
    (params : StructuredFields.Parameters) : Prop :=
  ∃ itemEnd itemLast paramChain,
    node.value = .InnerList ∧ index.val < itemEnd.val ∧
    ItemChain input nodes itemEnd (index.val + 1) node.children itemLast items ∧
    node.params = paramChain.first ∧
    ConcreteParameterArena (BareRepresents input) input itemEnd.val (nodes.val.take itemEnd.val)
      used nodes paramChain params

/-- Result agreement for a translated Inner List reader. An arena failure
    is possible only at capacity. Successful reads preserve the slots
    before the Inner List root. -/
def InnerOutcome (input : Slice U8) (result : core.result.Result Usize sf.Error)
    (next : sf.Reader) (out prior : Slice sf.Node) (index : Usize)
    (expected : Option ((List StructuredFields.Item × StructuredFields.Parameters) × List Char)) :
    Prop :=
  result = .Err .Capacity ∧ next.used.val = prior.val.length ∨
  match expected with
  | none => result = .Err .Syntax
  | some ((items, params), tail) =>
    result = .Ok index ∧
      (∃ node, out.val[index.val]? = some node ∧ node.key = sf.Span.EMPTY ∧
        node.next = sf.NONE ∧ InnerNodeRepresents input next.used out index node items params) ∧
      (input.val.drop next.at.val).map charOf = tail ∧
      out.val.take index.val = prior.val.take index.val

private theorem inner_outcome_frame
    (agrees : InnerOutcome input result next out prior index expected)
    (sameSize : prior.val.length = original.val.length)
    (frame : prior.val.take index.val = original.val.take index.val) :
    InnerOutcome input result next out original index expected := by
  unfold InnerOutcome at agrees ⊢
  rw [← sameSize]
  rcases agrees with capacity | agrees
  · exact .inl capacity
  · refine .inr ?_
    cases expected with
    | none => exact agrees
    | some pair =>
      obtain ⟨⟨items, params⟩, tail⟩ := pair
      exact ⟨agrees.1, agrees.2.1, agrees.2.2.1, agrees.2.2.2.trans frame⟩

private theorem inner_close_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (index : Usize) (chain : sf.Chain) (items : List StructuredFields.Item) (rest : List U8)
    (closing : input.val.drop reader.at.val = 41#u8 :: rest)
    (root : nodes.val[index.val]? = some innerRoot)
    (rootLive : index.val < reader.used.val) (arena : reader.used.val ≤ nodes.val.length)
    (children : ItemChain input nodes reader.used (index.val + 1) chain.first chain.last items) :
    ∃ result next out, sf.Reader.inner_list_loop reader input nodes index chain =
        .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      InnerOutcome input result next out nodes index (do
        let (params, tail) ← StructuredFields.parameters (rest.length + 1) [] (rest.map charOf)
        some ((items, params), tail)) := by
  obtain ⟨pos, inc, afterClose, posBound, suffix⟩ := advance_input input reader.at 41#u8 rest closing
  have peek : sf.Reader.peek reader input = .ok 41#u8 := by
    simp [sf.Reader.peek, byte_from_drop, closing]
  obtain ⟨back, read, update⟩ := read_slot nodes index innerRoot root
  let withChildren := { innerRoot with children := chain.first }
  let attached := nodes.set index withChildren
  have rewrote : back { innerRoot with children := chain.first } = attached := update _
  have attachedSize : attached.val.length = nodes.val.length := by simp [attached]
  let floor := reader.used.val
  let saved := attached.val.take floor
  let model := ConcreteParameterArena (BareRepresents input) input floor saved
  let start := { reader with «at» := pos }
  have empty : model start.used attached ⟨sf.NONE, sf.NONE⟩ [] :=
    concrete_parameter_empty _ _ _ _ _ (by rfl)
  obtain ⟨result, next, beforeLink, _, run, forward, bounded, grows, usage, size, parsedCredit, trace, outcome⟩ :=
    params_refines _ model input (bare_refines input) trivial
      (concrete_parameter_insertion _ _ _ _) start attached posBound (by simpa [start, attachedSize]) empty
  have after : reader.at.val ≤ next.at.val := by
    change pos.val ≤ next.at.val at forward
    omega
  have credit : next.used.val + reader.at.val ≤ reader.used.val + next.at.val := by
    change next.used.val + pos.val ≤ reader.used.val + next.at.val at parsedCredit
    omega
  have sameSize := size.trans attachedSize
  have work : HasParameterWork input nodes.val.length reader.at.val next.at.val :=
    (HasParameterWork.skipped (show reader.at.val ≤ start.at.val by change reader.at.val ≤ pos.val; omega)).append
      (HasParameterWork.parameters trace attachedSize)
  change reader.used.val ≤ next.used.val at grows
  have paramsInput : (input.val.drop start.at.val).map charOf = rest.map charOf := by
    simpa only [start] using congrArg (List.map charOf) suffix
  simp only [paramsInput, List.length_map] at outcome
  rcases outcome with ⟨rfl, full⟩ | outcome
  · refine ⟨.Err .Capacity, next, beforeLink, ?_, after, bounded, grows, usage, sameSize, credit,
      work, .inl ⟨rfl, full.trans attachedSize⟩⟩
    rw [sf.Reader.inner_list_loop]
    simp [peek, inc, read, rewrote, ← show start = { reader with «at» := pos } by rfl,
      run, branch_error, residual_error]
  · cases parsed : StructuredFields.parameters (rest.length + 1) [] (rest.map charOf) with
    | none =>
      rw [parsed] at outcome
      subst result
      refine ⟨.Err .Syntax, next, beforeLink, ?_, after, bounded, grows, usage, sameSize, credit, work, .inr ?_⟩
      · rw [sf.Reader.inner_list_loop]
        simp [peek, inc, read, rewrote, ← show start = { reader with «at» := pos } by rfl,
          run, branch_error, residual_error]
      · rfl
    | some pair =>
      obtain ⟨params, tail⟩ := pair
      rw [parsed] at outcome
      obtain ⟨paramChain, rfl, represented, tailEq⟩ := outcome
      have prefixEq : beforeLink.val.take floor = attached.val.take floor := represented.2.1
      have readPrefix (i : Nat) (below : i < floor) :
          beforeLink.val[i]? = attached.val[i]? := by
        have lookup := congrArg (fun ns : List sf.Node => ns[i]?) prefixEq
        simpa only [List.getElem?_take_of_lt below] using lookup
      have rootBound : index.val < nodes.val.length := by omega
      have attachedRoot : attached.val[index.val]? = some withChildren := by
        simp only [attached, Slice.set_val_eq, List.getElem?_set_self rootBound]
      have priorRoot := (readPrefix _ rootLive).trans attachedRoot
      obtain ⟨finalBack, finalRead, finalUpdate⟩ := read_slot beforeLink index withChildren priorRoot
      let linked := { withChildren with params := paramChain.first }
      let out := beforeLink.set index linked
      have outSize : out.val.length = beforeLink.val.length := by simp [out]
      have finalSet : finalBack { withChildren with params := paramChain.first } = out := finalUpdate _
      refine ⟨.Ok index, next, out, ?_, after, bounded, grows, by rwa [outSize],
        outSize.trans sameSize, credit, work, .inr ?_⟩
      · rw [sf.Reader.inner_list_loop]
        simp [peek, inc, read, rewrote, ← show start = { reader with «at» := pos } by rfl,
          run, branch_ok, finalRead, finalSet]
      · refine ⟨rfl, ⟨linked, ?_, rfl, rfl, reader.used, chain.last, paramChain,
          rfl, rootLive, ?_, rfl, ?_⟩, tailEq, ?_⟩
        · have bound : index.val < beforeLink.val.length := by omega
          simp only [out, Slice.set_val_eq, List.getElem?_set_self bound]
        · apply arena_chain_congr children (Nat.le_refl _)
          intro i lo hi
          have different : index.val ≠ i := by omega
          calc
            out.val[i]? = beforeLink.val[i]? := by
              rw [show out = beforeLink.set index linked by rfl, Slice.set_val_eq,
                List.getElem?_set_ne different]
            _ = attached.val[i]? := readPrefix i hi
            _ = nodes.val[i]? := by
              rw [show attached = nodes.set index withChildren by rfl, Slice.set_val_eq,
                List.getElem?_set_ne different]
        · exact concrete_parameter_set_prefix _ _ _ _ _ _ _ _ _ _ represented rootLive
        · have smaller := congrArg (List.take index.val) prefixEq
          simp only [List.take_take, min_eq_left (show index.val ≤ floor by omega)] at smaller
          simp [out, attached, List.take_set_of_le, smaller]

theorem take_eq_of_reads (a b : List sf.Node) (length : Nat)
    (reads : ∀ i, i < length → a[i]? = b[i]?) :
    a.take length = b.take length := by
  apply List.ext_getElem?
  intro i
  by_cases below : i < length
  · simpa only [List.getElem?_take_of_lt below] using reads i below
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take]; omega)]

theorem take_reads (a b : List sf.Node) (length : Nat) (eq : a.take length = b.take length)
    (i : Nat) (below : i < length) : a[i]? = b[i]? := by
  simpa only [List.getElem?_take_of_lt below] using congrArg (fun xs : List sf.Node => xs[i]?) eq

private abbrev innerSeparator (chars : List Char) : Prop :=
  chars.head? = some ' ' ∨ chars.head? = some ')'

private theorem inner_body (wire chars : List Char) (acc : List StructuredFields.Item)
    (fuel : Nat) (trimmed : wire.dropWhile StructuredFields.sp = chars)
    (notClosing : chars.head? ≠ some ')') :
    StructuredFields.inner (fuel + 1) acc wire =
      (StructuredFields.item chars).bind (fun (item, tail) =>
        if innerSeparator tail then StructuredFields.inner fuel (item :: acc) tail else none) := by
  rw [StructuredFields.inner, trimmed]
  cases chars with
  | nil => simp [StructuredFields.item, StructuredFields.bare]
  | cons first rest =>
    have noEnd : first ≠ ')' := by simpa using notClosing
    simp only [List.head?_cons] at notClosing
    split
    · rename_i same
      exact (noEnd (List.cons.inj same).1).elim
    · cases parsed : StructuredFields.item (first :: rest) with
      | none => rfl
      | some pair =>
        obtain ⟨item, tail⟩ := pair
        cases tail with
        | nil => simp [innerSeparator]
        | cons c more =>
          by_cases sp : c = ' '
          · subst c; simp [innerSeparator]
          · by_cases close : c = ')'
            · subst c; simp [innerSeparator]
            · simp [innerSeparator, sp, close]

/-- The translated Inner List loop follows the RFC Items and Parameters in
    order. Its recursive call starts after a successfully consumed Item,
    so the length of the remaining RFC input strictly decreases. -/
theorem inner_list_loop_refines (input : Slice U8) (index : Usize) (fuel : Nat)
    (reader : sf.Reader) (nodes : Slice sf.Node) (chain : sf.Chain)
    (acc : List StructuredFields.Item) (wire : List Char)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length)
    (rootLive : index.val < reader.used.val) (root : nodes.val[index.val]? = some innerRoot)
    (children : ItemChain input nodes reader.used (index.val + 1) chain.first chain.last acc.reverse)
    (trimmed : wire.dropWhile StructuredFields.sp = (input.val.drop reader.at.val).map charOf)
    (enough : wire.length < fuel) :
    ∃ result next out, sf.Reader.inner_list_loop reader input nodes index chain =
        .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      InnerOutcome input result next out nodes index (StructuredFields.inner fuel acc wire) := by
  induction fuel generalizing reader nodes chain acc wire with
  | zero => omega
  | succ fuel ih =>
    let bytes := input.val.drop reader.at.val
    have peek := byte_from_drop input reader.at
    by_cases closing : bytes.head? = some 41#u8
    · obtain ⟨rest, shape⟩ : ∃ rest, bytes = 41#u8 :: rest := by
        cases form : bytes with
        | nil => simp [form] at closing
        | cons first rest =>
          have same : first = 41#u8 := by simpa [form] using closing
          exact ⟨rest, by rw [same]⟩
      have closed := inner_close_refines input reader nodes index chain acc.reverse rest shape
        root rootLive arena children
      have body : wire.dropWhile StructuredFields.sp = ')' :: rest.map charOf := by
        rw [trimmed, show input.val.drop reader.at.val = 41#u8 :: rest from shape]
        rfl
      simpa only [StructuredFields.inner, body, List.length_map] using closed
    · have notClosing : ((input.val.drop reader.at.val).map charOf).head? ≠ some ')' := by
        intro h
        have hit := (peek_delimiter input reader 41#u8 (by decide)).mpr h
        rw [sf.Reader.peek, peek] at hit
        apply closing
        cases form : bytes.head? with
        | none => simp [bytes, form] at hit
        | some first => simpa [← show bytes = input.val.drop reader.at.val by rfl, form] using hit
      have notCloseByte : bytes.head?.getD 0#u8 ≠ 41#u8 := by
        cases form : bytes.head? <;> simp_all
      rw [inner_body _ _ _ _ trimmed notClosing]
      obtain ⟨result, next, out, run, forward, bounded, grows, usage, size, parsedCredit, work, outcome⟩ :=
        item_refines input reader nodes cursor arena
      rcases outcome with ⟨rfl, full⟩ | outcome
      · refine ⟨.Err .Capacity, next, out, ?_, forward, bounded, grows, usage, size, parsedCredit,
          work, .inl ⟨rfl, full⟩⟩
        rw [sf.Reader.inner_list_loop]
        simp [sf.Reader.peek, peek, ← show bytes = input.val.drop reader.at.val by rfl, notCloseByte,
          run, branch_error, residual_error]
      · cases parsed : StructuredFields.item ((input.val.drop reader.at.val).map charOf) with
        | none =>
          rw [parsed] at outcome
          subst result
          refine ⟨.Err .Syntax, next, out, ?_, forward, bounded, grows, usage, size, parsedCredit, work, .inr rfl⟩
          rw [sf.Reader.inner_list_loop]
          simp [sf.Reader.peek, peek, ← show bytes = input.val.drop reader.at.val by rfl, notCloseByte,
            run, branch_error, residual_error]
        | some pair =>
          obtain ⟨item, tail⟩ := pair
          rw [parsed] at outcome
          obtain ⟨rfl, represented, progress, tailEq, preserved⟩ := outcome
          have model := arena_chain_congr children (Nat.le_refl _)
            (fun i _ high => take_reads _ _ _ preserved i high)
          obtain ⟨appended, linked, appendRun, linkedSize, nextItems, frame⟩ :=
            arena_chain_append itemArenaValue input out reader.used next.used reader.used (index.val + 1) chain
              acc.reverse item model (by omega) (by rfl) usage represented
          let octet := (input.val.drop next.at.val).head?.getD 0#u8
          have nextByte : sf.byte input next.at = .ok octet := byte_from_drop _ _
          have nextPeek : sf.Reader.peek next input = .ok octet := nextByte
          have separator : (octet = 32#u8 ∨ octet = 41#u8) ↔ innerSeparator tail := by
            have space := peek_delimiter input next 32#u8 (by decide)
            have close := peek_delimiter input next 41#u8 (by decide)
            change _ ↔ ((input.val.drop next.at.val).map charOf).head? = some ' ' at space
            change _ ↔ ((input.val.drop next.at.val).map charOf).head? = some ')' at close
            unfold innerSeparator
            rw [← tailEq, ← space, ← close, nextPeek]
            simp only [Result.ok.injEq]
          by_cases valid : innerSeparator tail
          · obtain ⟨spaced, spacesRun, sameUsed, spacedLow, spacedBound, _, spacedTail⟩ :=
              spaces_refines next input bounded
            rw [tailEq] at spacedTail
            have tailLength := congrArg List.length tailEq
            have wireLength := congrArg List.length trimmed
            have splitLength := congrArg List.length
              (List.takeWhile_append_dropWhile (p := StructuredFields.sp) (l := wire))
            simp only [List.length_append] at splitLength
            simp only [List.length_map, List.length_drop] at tailLength wireLength
            have remaining : tail.length < fuel := by omega
            have nextRoot : linked.val[index.val]? = some innerRoot := by
              rw [frame _ (by omega), take_reads _ _ _ preserved _ rootLive, root]
            have sameAcc : (item :: acc).reverse = acc.reverse ++ [item] := List.reverse_cons
            obtain ⟨res, final, finalNodes, exec, finalLow, finalHigh, finalGrow, finalUsage, finalSize, finalCredit,
              restWork, agrees⟩ :=
              ih spaced linked appended (item :: acc) tail spacedBound (by rw [sameUsed, linkedSize]; exact usage)
                (by rw [sameUsed]; omega) nextRoot (by rwa [sameUsed, sameAcc]) spacedTail.symm remaining
            rw [sameUsed] at finalGrow finalCredit
            rw [linkedSize, size] at restWork
            refine ⟨res, final, finalNodes, ?_, by omega, finalHigh, by omega, finalUsage,
              finalSize.trans (linkedSize.trans size), by omega,
              work.append ((HasParameterWork.skipped spacedLow).append restWork), ?_⟩
            · rw [sf.Reader.inner_list_loop]
              simp [sf.Reader.peek, peek, ← show bytes = input.val.drop reader.at.val by rfl, notCloseByte,
                run, branch_ok, appendRun, nextByte, separator.mpr valid, spacesRun, exec]
            · have prefixEq : linked.val.take index.val = nodes.val.take index.val := by
                apply take_eq_of_reads
                intro i lo
                rw [frame i (by omega), take_reads _ _ _ preserved i (by omega)]
              simp only [Option.bind_some, ite_eq_left valid]
              exact inner_outcome_frame agrees (linkedSize.trans size) prefixEq
          · refine ⟨.Err .Syntax, next, linked, ?_, forward, bounded, grows,
              by simpa only [linkedSize] using usage, linkedSize.trans size, parsedCredit, work, .inr ?_⟩
            · have notSeparator : ¬ (octet = 32#u8 ∨ octet = 41#u8) := fun h => valid (separator.mp h)
              rw [sf.Reader.inner_list_loop]
              simp [sf.Reader.peek, peek, ← show bytes = input.val.drop reader.at.val by rfl, notCloseByte,
                run, branch_ok, appendRun, nextByte, notSeparator]
            · simp [valid]

/-- After the opening parenthesis, the entire translated Inner List reader
    follows the RFC grammar through the closing parenthesis and Parameters. -/
theorem inner_list_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (rest : List U8) (opening : input.val.drop reader.at.val = 40#u8 :: rest)
    (arena : reader.used.val ≤ nodes.val.length) :
    ∃ result next out, sf.Reader.inner_list reader input nodes = .ok (result, next, out) ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      InnerOutcome input result next out nodes reader.used
        (StructuredFields.inner (rest.length + 1) [] (rest.map charOf)) := by
  have taken := take_refines reader input 40#u8
  rw [opening] at taken
  simp only [ite_true] at taken
  obtain ⟨pos, takeRun, atPos, posBound, suffix⟩ := taken
  let afterOpen := { reader with «at» := pos }
  have push := push_capacity afterOpen nodes innerRoot
  by_cases room : reader.used.val < nodes.val.length
  · rw [ite_eq_left room] at push
    obtain ⟨afterPush, pushed, pushRun, pushAt, pushUsed, pushBound, pushedSize, update⟩ := push
    change afterPush.at = pos at pushAt
    change afterPush.used.val = reader.used.val + 1 at pushUsed
    obtain ⟨start, spacesRun, sameUsed, spacesLow, spacesBound, _, spacesTail⟩ :=
      spaces_refines afterPush input (by rwa [pushAt])
    rw [pushAt, suffix] at spacesTail
    rw [pushAt] at spacesLow
    let empty : sf.Chain := ⟨sf.NONE, sf.NONE⟩
    have newChain : sf.Chain.new = .ok empty := rfl
    have root : pushed.val[reader.used.val]? = some innerRoot := by
      rw [update, List.getElem?_set_self room]
    have startUsage : start.used.val = reader.used.val + 1 := by rw [sameUsed, pushUsed]
    obtain ⟨result, next, out, exec, forward, bounded, grows, usage, size, parsedCredit, work, outcome⟩ :=
      inner_list_loop_refines input reader.used (rest.length + 1) start pushed empty [] (rest.map charOf)
        spacesBound (by rw [pushedSize, sameUsed]; exact pushBound) (by omega) root
        (.empty _) spacesTail.symm (by simp)
    rw [pushedSize] at work
    refine ⟨result, next, out, ?_, by omega, bounded, by omega, usage, size.trans pushedSize, by omega,
      (HasParameterWork.skipped (show reader.at.val ≤ start.at.val by omega)).append work, ?_⟩
    · have execAt : start.inner_list_loop input pushed afterOpen.used empty = .ok (result, next, out) := exec
      simp [sf.Reader.inner_list, takeRun, ← show afterOpen = { reader with «at» := pos } by rfl,
        fresh_inner_root, pushRun, branch_ok, newChain, spacesRun, execAt]
    · apply inner_outcome_frame outcome pushedSize
      rw [update, List.take_set_of_le (by rfl)]
  · rw [ite_eq_right room] at push
    refine ⟨.Err .Capacity, afterOpen, nodes, ?_, ?_, posBound, by rfl, arena, rfl,
      (by change reader.used.val + reader.at.val ≤ reader.used.val + pos.val; omega),
      .skipped (by change reader.at.val ≤ pos.val; omega), .inl ⟨rfl, by change reader.used.val = nodes.val.length; omega⟩⟩
    · simp [sf.Reader.inner_list, takeRun, ← show afterOpen = { reader with «at» := pos } by rfl,
        fresh_inner_root, push, branch_ok, branch_error, residual_error]
    · change reader.at.val < pos.val
      omega

/-- A List or Dictionary member has the arena representation of its RFC
    Item or Inner List value. The enclosing collection owns the root's key
    and sibling link. -/
def MemberNodeRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node) (index : Usize)
    (node : sf.Node) (value : StructuredFields.Member) : Prop :=
  match value with
  | .item item => ItemNodeRepresents input used nodes index node item
  | .inner items params => InnerNodeRepresents input used nodes index node items params

theorem member_node_in_bounds
    (value : MemberNodeRepresents input used nodes index node member) : index.val < used.val := by
  cases member with
  | item item => exact item_node_in_bounds value
  | inner items params =>
    obtain ⟨_, _, _, _, lo, _, _, hi, _⟩ := value
    exact lo.trans_le hi

theorem member_node_congr (input : Slice U8) (used : Usize) (nodes out : Slice sf.Node)
    (index : Usize) (node newNode : sf.Node) (member : StructuredFields.Member)
    (model : MemberNodeRepresents input used nodes index node member)
    (value : newNode.value = node.value) (children : newNode.children = node.children)
    (params : newNode.params = node.params)
    (agrees : ∀ i, index.val < i → i < used.val → out.val[i]? = nodes.val[i]?) :
    MemberNodeRepresents input used out index newNode member := by
  cases member with
  | item item =>
    exact item_node_congr _ _ _ _ _ _ _ _ model value children params agrees
  | inner items parameters =>
    obtain ⟨itemEnd, last, chain, payload, floor, itemsModel, paramsHead, paramsModel⟩ := model
    have paramsBound := paramsModel.1
    refine ⟨itemEnd, last, chain, value.trans payload, floor, ?_, params.trans paramsHead, ?_⟩
    · rw [children]
      exact arena_chain_congr itemsModel (Nat.le_refl _) fun i lo hi => agrees i (by omega) (by omega)
    · exact concrete_parameter_congr _ _ _ _ _ _ _ _ paramsModel fun i lo hi => agrees i (by omega) hi

def memberArenaValue : ArenaValue StructuredFields.Member :=
  ⟨MemberNodeRepresents, member_node_in_bounds, member_node_congr⟩

/-- A newly read member has no Dictionary key or sibling yet. -/
abbrev MemberRepresents := FreshNodeRepresents memberArenaValue

private theorem member_is_item (chars : List Char) (opening : chars.head? ≠ some '(') :
    StructuredFields.member chars = (do
      let (value, suffix) ← StructuredFields.item chars
      some (.item value, suffix)) := by
  cases chars with
  | nil => rfl
  | cons first rest =>
    rw [StructuredFields.member.eq_2]
    intro tail eq
    exact opening (congrArg List.head? eq)

/-- Translated member dispatch accepts exactly the RFC member prefixes with
    available storage. Success preserves the old arena prefix, advances the
    cursor and returns a member with the exact RFC value and suffix. -/
theorem member_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    ∃ result next out, sf.Reader.member reader input nodes = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧
      out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      (result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
        match StructuredFields.member ((input.val.drop reader.at.val).map charOf) with
        | none => result = .Err .Syntax
        | some (value, tail) =>
          result = .Ok reader.used ∧ MemberRepresents input next.used out reader.used value ∧
          reader.at.val < next.at.val ∧ (input.val.drop next.at.val).map charOf = tail ∧
          out.val.take reader.used.val = nodes.val.take reader.used.val) := by
  let bytes := input.val.drop reader.at.val
  let octet := bytes.head?.getD 0#u8
  have peek : sf.Reader.peek reader input = .ok octet := byte_from_drop _ _
  by_cases inner : octet = 40#u8
  · obtain ⟨rest, opening⟩ : ∃ rest, bytes = 40#u8 :: rest := by
      cases form : bytes with
      | nil => simp [octet, form] at inner
      | cons first rest =>
        have same : first = 40#u8 := by simpa [octet, form] using inner
        exact ⟨rest, by rw [same]⟩
    obtain ⟨result, next, out, run, progress, bounded, grows, usage, size, parsedCredit, work, outcome⟩ :=
      inner_list_refines input reader nodes rest opening arena
    refine ⟨result, next, out, ?_, progress.le, bounded, grows, usage, size, parsedCredit, work, ?_⟩
    · simp [sf.Reader.member, peek, inner, run]
    · have rfc : StructuredFields.member (bytes.map charOf) = (do
          let ((values, params), suffix) ← StructuredFields.inner (rest.length + 1) [] (rest.map charOf)
          some (.inner values params, suffix)) := by
        rw [opening]
        simp only [List.map_cons, show charOf 40#u8 = '(' by rfl, StructuredFields.member, List.length_map]
      change InnerOutcome input result next out nodes reader.used _ at outcome
      rw [show input.val.drop reader.at.val = bytes by rfl, rfc]
      rcases outcome with capacity | outcome
      · exact .inl capacity
      · refine .inr ?_
        cases parsed : StructuredFields.inner (rest.length + 1) [] (rest.map charOf) with
        | none =>
          rw [parsed] at outcome
          exact outcome
        | some pair =>
          obtain ⟨⟨values, params⟩, tail⟩ := pair
          rw [parsed] at outcome
          exact ⟨outcome.1, outcome.2.1, progress, outcome.2.2.1, outcome.2.2.2⟩
  · have notOpening : (bytes.map charOf).head? ≠ some '(' := by
      intro h
      have hit := (peek_delimiter input reader 40#u8 (by decide)).mpr h
      exact inner (Result.ok_injective (peek.symm.trans hit))
    obtain ⟨result, next, out, run, forward, bounded, grows, usage, size, parsedCredit, work, outcome⟩ :=
      item_refines input reader nodes cursor arena
    refine ⟨result, next, out, ?_, forward, bounded, grows, usage, size, parsedCredit, work, ?_⟩
    · simp [sf.Reader.member, peek, inner, run]
    · rw [member_is_item _ notOpening]
      rcases outcome with capacity | outcome
      · exact .inl capacity
      · refine .inr ?_
        cases parsed : StructuredFields.item (bytes.map charOf) with
        | none =>
          rw [show input.val.drop reader.at.val = bytes by rfl, parsed] at outcome
          exact outcome
        | some pair =>
          obtain ⟨item, tail⟩ := pair
          rw [show input.val.drop reader.at.val = bytes by rfl, parsed] at outcome
          exact outcome

end HttpsigInterface
