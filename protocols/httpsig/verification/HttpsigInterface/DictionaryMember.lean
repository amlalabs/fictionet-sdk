module

public import HttpsigInterface.InnerList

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

private theorem residual_error (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) error error rfl)
  exact run

private def trueRoot : sf.Node :=
  ⟨.Item (.Boolean .True), sf.Span.EMPTY, sf.NONE, sf.NONE, sf.NONE⟩

/-- A newly read Dictionary member stores its key on the root of the member
    and has no sibling link until ordered-map insertion. -/
def DictionaryMemberRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (entry : StructuredFields.Key × StructuredFields.Member) : Prop :=
  ∃ node, nodes.val[index.val]? = some node ∧ node.next = sf.NONE ∧
    KeySpanValid input node.key ∧ parameterKeyChars input node.key = entry.1 ∧
    MemberNodeRepresents input used nodes index node entry.2

private abbrev DictionaryResult :=
  Result (core.result.Result Usize sf.Error × sf.Reader × Slice sf.Node)

private def SavedEntryKey (out : Slice sf.Node) (result : core.result.Result Usize sf.Error)
    (span : sf.Span) : Prop :=
  ∀ index node, result = .Ok index → out.val[index.val]? = some node → node.key = span

private def attachKey (key : sf.Span) (index : Usize) (reader : sf.Reader) (nodes : Slice sf.Node) :
    DictionaryResult := do
  let (node, back) ← Slice.index_mut_usize nodes index
  .ok (.Ok index, reader, back { node with key := key })

private theorem attach_key_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (index : Usize) (span : sf.Span) (key : StructuredFields.Key) (member : StructuredFields.Member)
    (valid : KeySpanValid input span) (matchesKey : parameterKeyChars input span = key)
    (represented : MemberRepresents input reader.used nodes index member) :
    ∃ out, attachKey span index reader nodes = .ok (.Ok index, reader, out) ∧
      out.val.length = nodes.val.length ∧
      DictionaryMemberRepresents input reader.used out index (key, member) ∧
      out.val.take index.val = nodes.val.take index.val ∧ SavedEntryKey out (.Ok index) span := by
  obtain ⟨node, found, _, endLink, value⟩ := represented
  obtain ⟨back, run, update⟩ := read_slot nodes index node found
  let keyed := { node with key := span }
  let out := nodes.set index keyed
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  have installed : out.val[index.val]? = some keyed := by
    simp only [out, Slice.set_val_eq, List.getElem?_set_self bound]
  refine ⟨out, ?_, by simp [out], ⟨keyed, installed, endLink, valid, matchesKey, ?_⟩, ?_, ?_⟩
  · simp [attachKey, run, update, out, keyed]
  · apply member_node_congr _ _ _ _ _ _ _ _ value rfl rfl rfl
    intro i lo _
    rw [show out = nodes.set index keyed by rfl, Slice.set_val_eq, List.getElem?_set_ne]
    omega
  · simp [out, List.take_set_of_le]
  · intro i old same read
    have eq : index = i := core.result.Result.Ok.inj same
    subst i
    rw [installed] at read
    obtain rfl := Option.some.inj read
    rfl

private def readExplicitEntry (reader : sf.Reader) (input : Slice U8) (nodes : Slice sf.Node)
    (key : sf.Span) : DictionaryResult := do
  let pos ← reader.at + 1#usize
  let (result, next, out) ← sf.Reader.member { reader with «at» := pos } input nodes
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | .Continue index => attachKey key index next out
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) residual
    .ok (error, next, out)

private def readImplicitEntry (reader : sf.Reader) (input : Slice U8) (nodes : Slice sf.Node)
    (key : sf.Span) : DictionaryResult := do
  let node ← sf.Node.EMPTY
  let (result, next, out) ← sf.Reader.push reader nodes node
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | .Continue index =>
    let (result, next, out) ← sf.Reader.params next input out
    let branch ← core.result.Result.Insts.CoreOpsTry.branch result
    match branch with
    | .Continue params =>
      let (node, back) ← Slice.index_mut_usize out index
      attachKey key index next (back { node with params := params })
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame sf.Error) residual
      .ok (error, next, out)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) residual
    .ok (error, next, out)

/-- Grammar and arena agreement for a translated Dictionary member read. -/
def DictionaryEntryOutcome (input : Slice U8) (result : core.result.Result Usize sf.Error)
    (reader next : sf.Reader) (nodes out : Slice sf.Node)
    (expected : Option ((StructuredFields.Key × StructuredFields.Member) × List Char)) : Prop :=
  result = .Err .Capacity ∧ next.used.val = nodes.val.length ∨
  match expected with
  | none => result = .Err .Syntax
  | some (entry, tail) =>
    result = .Ok reader.used ∧ DictionaryMemberRepresents input next.used out reader.used entry ∧
      (input.val.drop next.at.val).map charOf = tail ∧
      out.val.take reader.used.val = nodes.val.take reader.used.val

private theorem explicit_entry_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (span : sf.Span) (key : StructuredFields.Key) (rest : List U8)
    (valid : KeySpanValid input span) (keyEq : parameterKeyChars input span = key)
    (equals : input.val.drop reader.at.val = 61#u8 :: rest)
    (arena : reader.used.val ≤ nodes.val.length) :
    ∃ result next out, readExplicitEntry reader input nodes span = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧ out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      SavedEntryKey out result span ∧
      DictionaryEntryOutcome input result reader next nodes out (do
        let (member, tail) ← StructuredFields.member (rest.map charOf)
        some ((key, member), tail)) := by
  obtain ⟨pos, inc, advanced, posBound, atPos⟩ := advance_input input reader.at 61#u8 rest equals
  let afterEquals := { reader with «at» := pos }
  obtain ⟨result, next, out, run, forward, bounded, grows, usage, size, parsedCredit, nestedWork, outcome⟩ :=
    member_refines input afterEquals nodes posBound arena
  change pos.val ≤ next.at.val at forward
  change reader.used.val ≤ next.used.val at grows
  change next.used.val + pos.val ≤ reader.used.val + next.at.val at parsedCredit
  have credit : next.used.val + reader.at.val ≤ reader.used.val + next.at.val := by omega
  have step : reader.at.val ≤ next.at.val := by omega
  have work : HasParameterWork input nodes.val.length reader.at.val next.at.val :=
    (HasParameterWork.skipped (show reader.at.val ≤ afterEquals.at.val by change reader.at.val ≤ pos.val; omega)).append
      nestedWork
  change _ ∨ (match StructuredFields.member ((input.val.drop pos.val).map charOf) with
    | none => result = .Err .Syntax
    | some (value, tail) => result = .Ok reader.used ∧
      MemberRepresents input next.used out reader.used value ∧
      pos.val < next.at.val ∧ (input.val.drop next.at.val).map charOf = tail ∧
      out.val.take reader.used.val = nodes.val.take reader.used.val) at outcome
  rw [atPos] at outcome
  rcases outcome with ⟨rfl, full⟩ | outcome
  · refine ⟨.Err .Capacity, next, out, ?_, step, bounded, grows, usage, size, credit, work,
      fun _ _ impossible _ => by contradiction, .inl ⟨rfl, full⟩⟩
    simp [readExplicitEntry, inc, ← show afterEquals = { reader with «at» := pos } by rfl,
      run, branch_error, residual_error]
  · cases parsed : StructuredFields.member (rest.map charOf) with
    | none =>
      rw [parsed] at outcome
      subst result
      refine ⟨.Err .Syntax, next, out, ?_, step, bounded, grows, usage, size, credit, work,
        fun _ _ impossible _ => by contradiction, .inr rfl⟩
      simp [readExplicitEntry, inc, ← show afterEquals = { reader with «at» := pos } by rfl,
        run, branch_error, residual_error]
    | some pair =>
      obtain ⟨member, tail⟩ := pair
      rw [parsed] at outcome
      obtain ⟨rfl, rep, _, tailEq, frame⟩ := outcome
      obtain ⟨final, attached, finalSize, represented, preserved, keyStored⟩ :=
        attach_key_refines input next out reader.used span key member valid keyEq rep
      refine ⟨.Ok reader.used, next, final, ?_, step, bounded, grows, by rwa [finalSize],
        finalSize.trans size, credit, work, keyStored, .inr ⟨rfl, represented, tailEq, preserved.trans frame⟩⟩
      simp [readExplicitEntry, inc, ← show afterEquals = { reader with «at» := pos } by rfl,
        run, branch_ok, attached]

private theorem implicit_entry_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (span : sf.Span) (key : StructuredFields.Key)
    (valid : KeySpanValid input span) (keyEq : parameterKeyChars input span = key)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    let chars := (input.val.drop reader.at.val).map charOf
    ∃ result next out, readImplicitEntry reader input nodes span = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧ out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val + 1 ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      SavedEntryKey out result span ∧
      DictionaryEntryOutcome input result reader next nodes out (do
        let (params, tail) ← StructuredFields.parameters (chars.length + 1) [] chars
        some ((key, .item ⟨.boolean true, params⟩), tail)) := by
  let chars := (input.val.drop reader.at.val).map charOf
  have emptyNode : sf.Node.EMPTY = .ok trueRoot := by rw [sf.Node.EMPTY]; rfl
  have push := push_capacity reader nodes trueRoot
  by_cases room : reader.used.val < nodes.val.length
  · rw [ite_eq_left room] at push
    obtain ⟨start, pushed, pushRun, pushAt, pushUsed, pushBound, pushedSize, update⟩ := push
    have position : start.at.val ≤ input.val.length := by rwa [pushAt]
    let floor := reader.used.val + 1
    let model := ConcreteParameterArena (BareRepresents input) input floor (pushed.val.take floor)
    have empty : model start.used pushed ⟨sf.NONE, sf.NONE⟩ [] :=
      concrete_parameter_empty _ _ _ _ _ pushUsed.ge
    obtain ⟨result, next, out, _, read, forward, bounded, grows, usage, size, parsedCredit, trace, outcome⟩ :=
      params_refines _ model input (bare_refines input) trivial
        (concrete_parameter_insertion _ _ _ _) start pushed position (by rwa [pushedSize]) empty
    rw [pushAt] at forward outcome parsedCredit
    rw [pushUsed] at parsedCredit
    have credit : next.used.val + reader.at.val ≤ reader.used.val + next.at.val + 1 := by omega
    have sameSize := size.trans pushedSize
    have work := HasParameterWork.parameters trace pushedSize
    rw [pushAt] at work
    have monotone : reader.used.val ≤ next.used.val := by omega
    rcases outcome with ⟨rfl, full⟩ | outcome
    · refine ⟨.Err .Capacity, next, out, ?_, forward, bounded, monotone, usage, sameSize, credit,
        work, fun _ _ impossible _ => by contradiction, .inl ⟨rfl, full.trans pushedSize⟩⟩
      simp [readImplicitEntry, emptyNode, pushRun, branch_ok, read, branch_error, residual_error]
    · cases parsed : StructuredFields.parameters (chars.length + 1) [] chars with
      | none =>
        rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed] at outcome
        subst result
        refine ⟨.Err .Syntax, next, out, ?_, forward, bounded, monotone, usage, sameSize, credit,
          work, fun _ _ impossible _ => by contradiction, ?_⟩
        · simp [readImplicitEntry, emptyNode, pushRun, branch_ok, read, branch_error, residual_error]
        · rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed]
          exact .inr rfl
      | some pair =>
        obtain ⟨params, tail⟩ := pair
        rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed] at outcome
        obtain ⟨chain, rfl, paramModel, tailEq⟩ := outcome
        have saved : out.val.take floor = pushed.val.take floor := paramModel.2.1
        have root : out.val[reader.used.val]? = some trueRoot := by
          rw [take_reads _ _ _ saved _ (by simp [floor]), update, List.getElem?_set_self room]
        obtain ⟨back, found, set⟩ := read_slot out reader.used trueRoot root
        let linked := { trueRoot with params := chain.first }
        let withParams := out.set reader.used linked
        have updated : back { trueRoot with params := chain.first } = withParams := set _
        have prefixEq : withParams.val.take reader.used.val = nodes.val.take reader.used.val := by
          have shorter := congrArg (List.take reader.used.val) saved
          have within : reader.used.val ≤ floor := by
            change reader.used.val ≤ reader.used.val + 1
            omega
          simp only [List.take_take, min_eq_left within] at shorter
          simp [withParams, List.take_set_of_le, shorter, update]
        let member : StructuredFields.Member := .item ⟨.boolean true, params⟩
        have rep : MemberRepresents input next.used withParams reader.used member := by
          refine ⟨linked, ?_, rfl, rfl, .Boolean .True, chain, trivial, rfl, rfl, rfl, ?_⟩
          · have rootBound := (List.getElem?_eq_some_iff.mp root).choose
            simp only [withParams, Slice.set_val_eq, List.getElem?_set_self rootBound]
          · exact concrete_parameter_set_prefix _ _ _ _ _ _ _ _ _ _ paramModel (by simp)
        obtain ⟨final, attach, finalSize, rep, preserved, keyStored⟩ :=
          attach_key_refines input next withParams reader.used span key member valid keyEq rep
        have outSize : final.val.length = out.val.length := by simpa [withParams] using finalSize
        refine ⟨.Ok reader.used, next, final, ?_, forward, bounded, monotone, by rwa [outSize],
          outSize.trans sameSize, credit, work, keyStored, ?_⟩
        · simp [readImplicitEntry, emptyNode, pushRun, branch_ok, read, found, updated, attach]
        · rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed]
          exact .inr ⟨rfl, rep, tailEq, preserved.trans prefixEq⟩
  · rw [ite_eq_right room] at push
    refine ⟨.Err .Capacity, reader, nodes, ?_, by rfl, cursor, by rfl, arena, rfl, by omega,
      HasParameterWork.skipped (by rfl), fun _ _ impossible _ => by contradiction,
      .inl ⟨rfl, by omega⟩⟩
    simp [readImplicitEntry, emptyNode, push, branch_error, residual_error]

private theorem dictionary_entry_without_equals (chars : List Char) (key : StructuredFields.Key)
    (tail : List Char) (parsed : StructuredFields.key chars = some (key, tail))
    (noEquals : tail.head? ≠ some '=') :
    StructuredFields.entry chars = (do
      let (params, suffix) ← StructuredFields.parameters (tail.length + 1) [] tail
      some ((key, .item ⟨.boolean true, params⟩), suffix)) := by
  rw [StructuredFields.entry, parsed]
  change (match tail with
    | '=' :: rest => do
      let (value, suffix) ← StructuredFields.member rest
      some ((key, value), suffix)
    | _ => do
      let (params, suffix) ← StructuredFields.parameters (tail.length + 1) [] tail
      some ((key, .item ⟨.boolean true, params⟩), suffix)) = _
  split
  · exact (noEquals rfl).elim
  · rfl

/-- Parsing a translated Dictionary member agrees with the RFC key and
    value grammar, including omitted true values with Parameters.
    Success preserves all previously used arena slots. -/
theorem dictionary_member_refines (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    ∃ result next out, sf.Reader.dictionary_member reader input nodes = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧ out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      (∀ index, result = .Ok index → reader.at.val < next.at.val) ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      (∀ index node, result = .Ok index → out.val[index.val]? = some node →
        reader.at.val = node.key.start.val ∧ node.key.start.val < node.key.end.val ∧ node.key.end.val ≤ next.at.val) ∧
      DictionaryEntryOutcome input result reader next nodes out
        (StructuredFields.entry ((input.val.drop reader.at.val).map charOf)) := by
  let chars := (input.val.drop reader.at.val).map charOf
  have refines := key_refines reader input
  unfold ReadsWord at refines
  change (match StructuredFields.key chars with
    | none => sf.Reader.key reader input = .ok (.Err .Syntax, reader)
    | some (value, _) =>
      ∃ next : Usize, sf.Reader.key reader input =
        .ok (.Ok ⟨reader.at, next⟩, { reader with «at» := next }) ∧ next.val = reader.at.val + value.length)
    at refines
  cases parsed : StructuredFields.key chars with
  | none =>
    rw [parsed] at refines
    refine ⟨.Err .Syntax, reader, nodes, ?_, by rfl, cursor, by rfl, arena, rfl, by omega,
      fun _ mismatch => by contradiction, HasParameterWork.skipped (by rfl),
      fun _ _ mismatch _ => by contradiction, .inr ?_⟩
    · simp [sf.Reader.dictionary_member, refines, branch_error, residual_error]
    · rw [StructuredFields.entry, show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed]
      rfl
  | some pair =>
    obtain ⟨key, tail⟩ := pair
    rw [parsed] at refines
    obtain ⟨pos, readKey, endKey⟩ := refines
    let span : sf.Span := ⟨reader.at, pos⟩
    let keyed := { reader with «at» := pos }
    have keyRun : sf.Reader.key reader input = .ok (.Ok span, keyed) := readKey
    obtain ⟨actual, suffix, actualRead, _, nonempty, bounded, _, _, selected⟩ :=
      word_span _ _ reader input (key_refines reader input) keyRun
    change StructuredFields.key chars = some (actual, suffix) at actualRead
    rw [parsed] at actualRead
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj actualRead)
    have keyEq : parameterKeyChars input span = key := selected
    have valid : KeySpanValid input span := ⟨nonempty.le, bounded⟩
    have keyTail : (input.val.drop keyed.at.val).map charOf = tail := by
      change (input.val.drop pos.val).map charOf = tail
      rw [endKey, ← List.drop_drop, List.map_drop]
      change chars.drop key.length = tail
      rw [word_parts StructuredFields.keyStart StructuredFields.keyChar parsed, List.drop_left]
    let bytes := input.val.drop keyed.at.val
    let octet := bytes.head?.getD 0#u8
    have peek : sf.Reader.peek keyed input = .ok octet := byte_from_drop _ _
    have exec : sf.Reader.dictionary_member reader input nodes =
      if octet = 61#u8 then readExplicitEntry keyed input nodes span
      else readImplicitEntry keyed input nodes span := by
      simp [sf.Reader.dictionary_member, keyRun, branch_ok, peek]
      rfl
    by_cases explicit : octet = 61#u8
    · obtain ⟨rest, equals⟩ : ∃ rest, bytes = 61#u8 :: rest := by
        cases shape : bytes with
        | nil => simp [octet, shape] at explicit
        | cons first rest =>
          have same : first = 61#u8 := by simpa [octet, shape] using explicit
          exact ⟨rest, by rw [same]⟩
      have tailEq : tail = '=' :: rest.map charOf := by
        change bytes.map charOf = tail at keyTail
        rw [equals] at keyTail
        exact keyTail.symm
      have entry : StructuredFields.entry chars = (do
          let (member, suffix) ← StructuredFields.member (rest.map charOf)
          some ((key, member), suffix)) := by
        rw [StructuredFields.entry, parsed, tailEq]
        rfl
      obtain ⟨result, next, out, run, forward, nextBound, grows, usage, size, parsedCredit,
        work, keyStored, outcome⟩ :=
        explicit_entry_refines input keyed nodes span key rest valid keyEq equals arena
      change pos.val ≤ next.at.val at forward
      change reader.at.val < pos.val at nonempty
      refine ⟨result, next, out, by rwa [exec, ite_eq_left explicit], by omega,
        nextBound, grows, usage, size, by
          change next.used.val + pos.val ≤ reader.used.val + next.at.val at parsedCredit
          omega, fun _ _ => by omega,
        (HasParameterWork.skipped nonempty.le).append work, ?_, ?_⟩
      · intro i node ok read
        rw [keyStored i node ok read]
        exact ⟨rfl, nonempty, forward⟩
      · rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, entry]
        exact outcome
    · have notEqual : tail.head? ≠ some '=' := by
        change bytes.map charOf = tail at keyTail
        rw [← keyTail]
        cases shape : bytes with
        | nil => simp
        | cons first rest =>
          intro head
          have eq : charOf first = charOf 61#u8 := by
            simpa only [List.map_cons, List.head?_cons, Option.some.injEq,
              show charOf 61#u8 = '=' by rfl] using head
          exact explicit (by simp [octet, shape, byte_char_injective eq])
      have entry := dictionary_entry_without_equals chars key tail parsed notEqual
      obtain ⟨result, next, out, run, forward, nextBound, grows, usage, size, parsedCredit,
        work, keyStored, outcome⟩ :=
        implicit_entry_refines input keyed nodes span key valid keyEq bounded arena
      change pos.val ≤ next.at.val at forward
      change reader.at.val < pos.val at nonempty
      refine ⟨result, next, out, by rwa [exec, ite_eq_right explicit], by omega,
        nextBound, grows, usage, size, by
          change next.used.val + pos.val ≤ reader.used.val + next.at.val + 1 at parsedCredit
          omega, fun _ _ => by omega,
        (HasParameterWork.skipped nonempty.le).append work, ?_, ?_⟩
      · intro i node ok read
        rw [keyStored i node ok read]
        exact ⟨rfl, nonempty, forward⟩
      · rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, entry]
        rw [keyTail] at outcome
        exact outcome

end HttpsigInterface
