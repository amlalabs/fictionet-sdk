module

public import HttpsigProofs.Lemmas.InnerList
import all FictionetProtoHttpsig.Groups.sf_Node_EMPTY
import all FictionetProtoHttpsig.Groups.sf_Node_new
import all FictionetProtoHttpsig.Groups.sf_Reader_dictionary_member
import all FictionetProtoHttpsig.Groups.sf_Reader_peek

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

def trueRoot : sf.Node :=
  ⟨.Item (.Boolean .True), sf.Span.EMPTY, sf.NONE, sf.NONE, sf.NONE⟩

/-- A newly read Dictionary member stores its key on the root of the member
    and has no sibling link until ordered-map insertion. -/
def DictionaryMemberRepresents (input : Slice U8) (used : Usize) (nodes : Slice sf.Node)
    (index : Usize) (entry : StructuredFields.Key × StructuredFields.Member) : Prop :=
  ∃ node, nodes.val[index.val]? = some node ∧ node.next = sf.NONE ∧
    KeySpanValid input node.key ∧ parameterKeyChars input node.key = entry.1 ∧
    MemberNodeRepresents input used nodes index node entry.2

abbrev DictionaryResult :=
  Result (core.result.Result Usize sf.Error × sf.Reader × Slice sf.Node)

private def SavedEntryKey (out : Slice sf.Node) (result : core.result.Result Usize sf.Error)
    (span : sf.Span) : Prop :=
  ∀ index node, result = .Ok index → out.val[index.val]? = some node → node.key = span

def attachKey (key : sf.Span) (index : Usize) (reader : sf.Reader) (nodes : Slice sf.Node) :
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

def readExplicitEntry (reader : sf.Reader) (input : Slice U8) (nodes : Slice sf.Node)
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

def readImplicitEntry (reader : sf.Reader) (input : Slice U8) (nodes : Slice sf.Node)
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

inductive ExplicitEntryScanRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (span : sf.Span) : core.result.Result Usize sf.Error → sf.Reader → Slice sf.Node → Nat → Prop where
  | read (run : readExplicitEntry reader input nodes span = .ok (result, next, out))
      (advance : start.val = reader.at.val + 1)
      (member : MemberScanRun input { reader with «at» := start } nodes result next nested scans) :
      ExplicitEntryScanRun input reader nodes span result next out scans

inductive ImplicitEntryScanRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (span : sf.Span) : core.result.Result Usize sf.Error → sf.Reader → Slice sf.Node → Nat → Prop where
  | capacity (run : readImplicitEntry reader input nodes span = .ok (.Err .Capacity, reader, nodes))
      (push : sf.Reader.push reader nodes trueRoot = .ok (.Err .Capacity, reader, nodes)) :
      ImplicitEntryScanRun input reader nodes span (.Err .Capacity) reader nodes 0
  | read (run : readImplicitEntry reader input nodes span = .ok (result, next, out))
      (push : sf.Reader.push reader nodes trueRoot = .ok (.Ok index, start, initial))
      (atStart : start.at = reader.at)
      (params : ParametersScanRun input start initial parsed next updated scans) :
      ImplicitEntryScanRun input reader nodes span result next out scans

/-- The translated Dictionary member always scans a key. After a successful
    key the equals test selects the member reader or the implicit true Item. -/
inductive DictionaryMemberScanRun (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node) :
    core.result.Result Usize sf.Error → sf.Reader → Slice sf.Node → Nat → Prop where
  | rejected (run : sf.Reader.dictionary_member reader input nodes = .ok (.Err .Syntax, reader, nodes))
      (key : KeyScanRun input reader (.Err .Syntax) reader scanned) :
      DictionaryMemberScanRun input reader nodes (.Err .Syntax) reader nodes scanned
  | explicitValue (run : sf.Reader.dictionary_member reader input nodes = .ok (result, next, out))
      (key : KeyScanRun input reader (.Ok span) keyed scanned) (advances : reader.at.val < keyed.at.val)
      (peek : sf.Reader.peek keyed input = .ok 61#u8)
      (entry : ExplicitEntryScanRun input keyed nodes span result next out valueScans) :
      DictionaryMemberScanRun input reader nodes result next out (scanned + 1 + valueScans)
  | implicitValue (run : sf.Reader.dictionary_member reader input nodes = .ok (result, next, out))
      (key : KeyScanRun input reader (.Ok span) keyed scanned) (advances : reader.at.val < keyed.at.val)
      (peek : sf.Reader.peek keyed input = .ok octet) (noEquals : octet ≠ 61#u8)
      (entry : ImplicitEntryScanRun input keyed nodes span result next out valueScans) :
      DictionaryMemberScanRun input reader nodes result next out (scanned + 1 + valueScans)

theorem dictionary_member_scan_run_erases
    (trace : DictionaryMemberScanRun input reader nodes result next out scans) :
    sf.Reader.dictionary_member reader input nodes = .ok (result, next, out) := by
  cases trace with
  | rejected run _ => exact run
  | explicitValue run _ _ _ _ => exact run
  | implicitValue run _ _ _ _ _ => exact run

theorem dictionary_member_scan_run_bound
    (trace : DictionaryMemberScanRun input reader nodes result next out scans) :
    reader.at.val ≤ next.at.val ∧
      (match result with
      | .Ok _ => scans + 8 ≤ 32 * (next.at.val - reader.at.val)
      | .Err _ => scans ≤ 32 * (next.at.val - reader.at.val) + 8) := by
  cases trace with
  | rejected _ key =>
    cases key
    simp
  | explicitValue _ key advances _ entry =>
    obtain ⟨_, keyBound⟩ := key.budget
    cases entry with
    | read _ advance member =>
      obtain ⟨forward, memberBound⟩ := member_scan_run_bound member
      dsimp only at forward memberBound
      refine ⟨by omega, ?_⟩
      cases result <;> simp only at memberBound ⊢ <;> omega
  | implicitValue _ key advances _ _ entry =>
    obtain ⟨_, keyBound⟩ := key.budget
    cases entry with
    | capacity _ _ => exact ⟨advances.le, by omega⟩
    | read _ _ atStart params =>
      obtain ⟨forward, paramsBound⟩ := parameters_scan_run_bound params
      rw [atStart] at forward paramsBound
      refine ⟨by omega, ?_⟩
      cases result <;> simp only <;> omega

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
      (∃ scans, ExplicitEntryScanRun input reader nodes span result next out scans) ∧
      SavedEntryKey out result span ∧
      DictionaryEntryOutcome input result reader next nodes out (do
        let (member, tail) ← StructuredFields.member (rest.map charOf)
        some ((key, member), tail)) := by
  obtain ⟨pos, inc, advanced, posBound, atPos⟩ := advance_input input reader.at 61#u8 rest equals
  let afterEquals := { reader with «at» := pos }
  obtain ⟨result, next, out, run, forward, bounded, grows, usage, size, parsedCredit, nestedWork, ⟨scans, innerTrace⟩, outcome⟩ :=
    member_refines_with_scans input afterEquals nodes posBound arena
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
  · have read : readExplicitEntry reader input nodes span = .ok (.Err .Capacity, next, out) := by
      simp [readExplicitEntry, inc, ← show afterEquals = { reader with «at» := pos } by rfl,
        run, branch_error, residual_error]
    exact ⟨.Err .Capacity, next, out, read, step, bounded, grows, usage, size, credit, work,
      ⟨scans, .read read advanced innerTrace⟩, fun _ _ impossible _ => by contradiction, .inl ⟨rfl, full⟩⟩
  · cases parsed : StructuredFields.member (rest.map charOf) with
    | none =>
      rw [parsed] at outcome
      subst result
      have read : readExplicitEntry reader input nodes span = .ok (.Err .Syntax, next, out) := by
        simp [readExplicitEntry, inc, ← show afterEquals = { reader with «at» := pos } by rfl,
          run, branch_error, residual_error]
      exact ⟨.Err .Syntax, next, out, read, step, bounded, grows, usage, size, credit, work,
        ⟨scans, .read read advanced innerTrace⟩, fun _ _ impossible _ => by contradiction, .inr rfl⟩
    | some pair =>
      obtain ⟨member, tail⟩ := pair
      rw [parsed] at outcome
      obtain ⟨rfl, rep, _, tailEq, frame⟩ := outcome
      obtain ⟨final, attached, finalSize, represented, preserved, keyStored⟩ :=
        attach_key_refines input next out reader.used span key member valid keyEq rep
      have read : readExplicitEntry reader input nodes span = .ok (.Ok reader.used, next, final) := by
        simp [readExplicitEntry, inc, ← show afterEquals = { reader with «at» := pos } by rfl,
          run, branch_ok, attached]
      exact ⟨.Ok reader.used, next, final, read, step, bounded, grows, by rwa [finalSize],
        finalSize.trans size, credit, work, ⟨scans, .read read advanced innerTrace⟩,
        keyStored, .inr ⟨rfl, represented, tailEq, preserved.trans frame⟩⟩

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
      (∃ scans, ImplicitEntryScanRun input reader nodes span result next out scans) ∧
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
    obtain ⟨scans, paramsTrace⟩ := parameters_scans trace
    rw [pushAt] at forward outcome parsedCredit
    rw [pushUsed] at parsedCredit
    have credit : next.used.val + reader.at.val ≤ reader.used.val + next.at.val + 1 := by omega
    have sameSize := size.trans pushedSize
    have work := HasParameterWork.parameters trace pushedSize
    rw [pushAt] at work
    have monotone : reader.used.val ≤ next.used.val := by omega
    rcases outcome with ⟨rfl, full⟩ | outcome
    · have exec : readImplicitEntry reader input nodes span = .ok (.Err .Capacity, next, out) := by
        simp [readImplicitEntry, emptyNode, pushRun, branch_ok, read, branch_error, residual_error]
      exact ⟨.Err .Capacity, next, out, exec, forward, bounded, monotone, usage, sameSize, credit,
        work, ⟨scans, .read exec pushRun pushAt paramsTrace⟩,
        fun _ _ impossible _ => by contradiction, .inl ⟨rfl, full.trans pushedSize⟩⟩
    · cases parsed : StructuredFields.parameters (chars.length + 1) [] chars with
      | none =>
        rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed] at outcome
        subst result
        have exec : readImplicitEntry reader input nodes span = .ok (.Err .Syntax, next, out) := by
          simp [readImplicitEntry, emptyNode, pushRun, branch_ok, read, branch_error, residual_error]
        refine ⟨.Err .Syntax, next, out, exec, forward, bounded, monotone, usage, sameSize, credit,
          work, ⟨scans, .read exec pushRun pushAt paramsTrace⟩, fun _ _ impossible _ => by contradiction, ?_⟩
        rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed]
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
        have exec : readImplicitEntry reader input nodes span = .ok (.Ok reader.used, next, final) := by
          simp [readImplicitEntry, emptyNode, pushRun, branch_ok, read, found, updated, attach]
        refine ⟨.Ok reader.used, next, final, exec, forward, bounded, monotone, by rwa [outSize],
          outSize.trans sameSize, credit, work, ⟨scans, .read exec pushRun pushAt paramsTrace⟩, keyStored, ?_⟩
        rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, parsed]
        exact .inr ⟨rfl, rep, tailEq, preserved.trans prefixEq⟩
  · rw [ite_eq_right room] at push
    have exec : readImplicitEntry reader input nodes span = .ok (.Err .Capacity, reader, nodes) := by
      simp [readImplicitEntry, emptyNode, push, branch_error, residual_error]
    exact ⟨.Err .Capacity, reader, nodes, exec, by rfl, cursor, by rfl, arena, rfl, by omega,
      HasParameterWork.skipped (by rfl), ⟨0, .capacity exec push⟩, fun _ _ impossible _ => by contradiction,
      .inl ⟨rfl, by omega⟩⟩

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
theorem dictionary_member_refines_with_scans (input : Slice U8) (reader : sf.Reader) (nodes : Slice sf.Node)
    (cursor : reader.at.val ≤ input.val.length) (arena : reader.used.val ≤ nodes.val.length) :
    ∃ result next out, sf.Reader.dictionary_member reader input nodes = .ok (result, next, out) ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      reader.used.val ≤ next.used.val ∧ next.used.val ≤ out.val.length ∧ out.val.length = nodes.val.length ∧
      next.used.val + reader.at.val ≤ reader.used.val + next.at.val ∧
      (∀ index, result = .Ok index → reader.at.val < next.at.val) ∧
      HasParameterWork input nodes.val.length reader.at.val next.at.val ∧
      (∃ scans, DictionaryMemberScanRun input reader nodes result next out scans) ∧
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
    obtain ⟨scanned, keyTrace⟩ := key_scan_run input reader reader refines
    have run : sf.Reader.dictionary_member reader input nodes = .ok (.Err .Syntax, reader, nodes) := by
      simp [sf.Reader.dictionary_member, refines, branch_error, residual_error]
    refine ⟨.Err .Syntax, reader, nodes, run, by rfl, cursor, by rfl, arena, rfl, by omega,
      fun _ mismatch => by contradiction, HasParameterWork.skipped (by rfl),
      ⟨scanned, .rejected run keyTrace⟩, fun _ _ mismatch _ => by contradiction, .inr ?_⟩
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
    obtain ⟨scanned, keyTrace⟩ := key_scan_run input reader keyed keyRun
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
        work, ⟨valueScans, valueTrace⟩, keyStored, outcome⟩ :=
        explicit_entry_refines input keyed nodes span key rest valid keyEq equals arena
      change pos.val ≤ next.at.val at forward
      change reader.at.val < pos.val at nonempty
      have execRun := (by rwa [exec, ite_eq_left explicit] :
        sf.Reader.dictionary_member reader input nodes = .ok (result, next, out))
      refine ⟨result, next, out, execRun, by omega,
        nextBound, grows, usage, size, by
          change next.used.val + pos.val ≤ reader.used.val + next.at.val at parsedCredit
          omega, fun _ _ => by omega,
        (HasParameterWork.skipped nonempty.le).append work,
        ⟨scanned + 1 + valueScans, .explicitValue execRun keyTrace nonempty (explicit ▸ peek) valueTrace⟩, ?_, ?_⟩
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
        work, ⟨valueScans, valueTrace⟩, keyStored, outcome⟩ :=
        implicit_entry_refines input keyed nodes span key valid keyEq bounded arena
      change pos.val ≤ next.at.val at forward
      change reader.at.val < pos.val at nonempty
      have execRun := (by rwa [exec, ite_eq_right explicit] :
        sf.Reader.dictionary_member reader input nodes = .ok (result, next, out))
      refine ⟨result, next, out, execRun, by omega,
        nextBound, grows, usage, size, by
          change next.used.val + pos.val ≤ reader.used.val + next.at.val + 1 at parsedCredit
          omega, fun _ _ => by omega,
        (HasParameterWork.skipped nonempty.le).append work,
        ⟨scanned + 1 + valueScans, .implicitValue execRun keyTrace nonempty peek explicit valueTrace⟩, ?_, ?_⟩
      · intro i node ok read
        rw [keyStored i node ok read]
        exact ⟨rfl, nonempty, forward⟩
      · rw [show (input.val.drop reader.at.val).map charOf = chars by rfl, entry]
        rw [keyTail] at outcome
        exact outcome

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
  obtain ⟨result, next, out, run, low, high, used, bound, size, credit, advances, search, _, key, agrees⟩ :=
    dictionary_member_refines_with_scans input reader nodes cursor arena
  exact ⟨result, next, out, run, low, high, used, bound, size, credit, advances, search, key, agrees⟩

end HttpsigInterface
