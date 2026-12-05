module

public import JsonProofs.Lemmas.IndexedAcceptance
public import JsonProofs.Lemmas.ParserStepReadiness
public import JsonProofs.Lemmas.ReplayBudgets
public import JsonProofs.Lemmas.ReplayChildPrefix
public import JsonProofs.Lemmas.ReplayGrammar
import all JsonProofs.Lemmas.IndexedWireAgreement
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.StringChunks

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private abbrev replayMode (canonical : Bool) : Spelling :=
  if canonical then .Canonical else .Alternate

/-- Pending children along the open ancestry. The count is exactly the
number of value slots still needed. Each frame carries the bounds for the
remaining grammar and the list of children already linked. -/
private def ReplayTails {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (canonical : Bool) (index : parse.Index capacity) (phase : parse.Phase) :
    List OpenContainer → List Token → Nat → Prop
  | [], tokens, count => tokens = [] ∧ count = 0
  | (owner, kind) :: ancestors, tokens, count =>
    ∃ rest previous pending innerCount outerCount,
      ChildList input index owner kind previous ∧ ReadsChildren kind phase tokens rest pending ∧
      PendingChildren (profileLimits limits capacity) canonical kind (ancestors.length + 1)
        previous pending innerCount ∧
      ReplayTails input limits canonical index .After ancestors rest outerCount ∧
      count = innerCount + outerCount

private theorem ReplayTails.rebase {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {index next : parse.Index capacity} {phase : parse.Phase}
    {path : List OpenContainer} {tokens : List Token} {count : Nat}
    (tail : ReplayTails input limits canonical index phase path tokens count)
    (preserved : ∀ entry ∈ path, ∀ children,
      ChildList input index entry.1 entry.2 children → ChildList input next entry.1 entry.2 children) :
    ReplayTails input limits canonical next phase path tokens count := by
  induction path generalizing phase tokens count with
  | nil => exact tail
  | cons entry ancestors ih =>
    obtain ⟨owner, kind⟩ := entry
    obtain ⟨rest, previous, pending, inner, outer, linked, read, budget, remaining, size⟩ := tail
    exact ⟨rest, previous, pending, inner, outer, preserved (owner, kind) (by simp) previous linked,
      read, budget, ih remaining (fun ancestor listed => preserved ancestor (List.mem_cons_of_mem _ listed)), size⟩

private theorem read_closer {input : Slice U8} {position : Usize} {canonical : Bool}
    {kind : ContainerKind} {body tail : List Char}
    (seen : TokenPrefix canonical body kind.closer tail) (wire : sourceSuffix input position = wireBytes body) :
    parse.byte input position = ok kind.closeByte ∧
      ∃ next, position + 1#usize = ok next ∧ sourceSuffix input next = wireBytes tail := by
  cases kind
  · exact delimiter_ready seen .arrayClose rfl wire
  · exact delimiter_ready seen .objectClose rfl wire

private theorem enter_replay_container {slot depth : Usize} {node : Node}
    {cursor : parse.Cursor} {kind : ContainerKind}
    (container : node.kind = kind.parserKind) (entered : parse.enter slot node depth = ok cursor) :
    cursor.parent = slot ∧ cursor.phase = .First ∧ cursor.depth.val = depth.val + 1 := by
  cases kind <;>
    simp only [ContainerKind.parserKind] at container <;>
    simp only [parse.enter, container] at entered <;>
    (obtain ⟨_, advances, returned⟩ := (bind_returns _ _ _).mp entered) <;>
    rw [← ok_injective returned] <;> exact ⟨rfl, rfl, advance_value advances⟩

private theorem enter_replay_scalar {slot depth : Usize} {node : Node} {cursor : parse.Cursor}
    (notObject : node.kind ≠ .Object) (notArray : node.kind ≠ .Array)
    (entered : parse.enter slot node depth = ok cursor) :
    cursor.parent = node.parent ∧ cursor.phase = .After ∧ cursor.depth = depth := by
  unfold parse.enter at entered
  cases kind : node.kind <;> simp only [kind] at entered <;> try contradiction
  all_goals rw [← ok_injective entered]; exact ⟨rfl, rfl, rfl⟩

private theorem selected_mode_is_canonical {canonical : Bool} (selected : canonical = true) :
    replayMode canonical = .Canonical := by
  subst canonical
  rfl

private theorem replay_steps {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {index : parse.Index capacity} {cursor : parse.Cursor} {path : List OpenContainer}
    {tokens : List Token} {source : List Char} {count : Nat}
    (members : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openSlots : OpenSlots index cursor.parent path)
    (depth : cursor.depth.val = path.length) (inside : cursor.position.val ≤ input.length)
    (budget : index.len.val + count ≤ capacity.val)
    (pending : ReplayTails input limits canonical index cursor.phase path tokens count)
    (lexed : LexedSource canonical source tokens) (wire : sourceSuffix input cursor.position = wireBytes source) :
    ∃ final ending steps, ParserSteps input limits (replayMode canonical) index cursor steps final ending ∧
      ending.parent = NO_NODE ∧ parse.skip input ending.position (replayMode canonical) = ok (.Ok (Slice.len input)) := by
  induction rank : tokens.length using Nat.strong_induction_on
    generalizing index cursor path tokens source count with
  | h remaining ih =>
    generalize atParent : cursor.parent = current at openSlots
    cases openSlots with
    | finished =>
      obtain ⟨noTokens, _⟩ := pending
      subst tokens
      exact ⟨index, cursor, 0, .stopped, atParent, lexed_end_ready lexed inside wire⟩
    | @opened _ row ancestors kind occupied found rowKind outside older =>
      have used : cursor.parent.val < index.len.val := atParent ▸ occupied
      have parentRead : readNode index cursor.parent = ok row := atParent ▸ found
      have pathHere : OpenSlots index cursor.parent ((current, kind) :: ancestors) :=
        atParent.symm ▸ .opened occupied found rowKind outside older
      have running := slot_not_sentinel_of_lt used
      let mode := replayMode canonical
      have advance {next : parse.Index capacity} {following : parse.Cursor}
          {nextPath : List OpenContainer} {nextTokens : List Token} {nextSource : List Char} {nextCount : Nat}
          (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next))
          (nextMembers : IndexMembers input next limits.object_members_max.val)
          (nextValid : CursorValid next limits.depth_max following) (path : OpenSlots next following.parent nextPath)
          (level : following.depth.val = nextPath.length) (room : next.len.val + nextCount ≤ capacity.val)
          (todo : ReplayTails input limits canonical next following.phase nextPath nextTokens nextCount)
          (rest : LexedSource canonical nextSource nextTokens)
          (bytes : sourceSuffix input following.position = wireBytes nextSource)
          (less : nextTokens.length < remaining) :
          ∃ final ending steps, ParserSteps input limits mode index cursor steps final ending ∧
            ending.parent = NO_NODE ∧ parse.skip input ending.position mode = ok (.Ok (Slice.len input)) := by
        have within := (step_position_progress inside step).2
        obtain ⟨final, ending, steps, trace, closed, trailing⟩ :=
          ih _ less nextMembers nextValid path level within room todo rest bytes rfl
        exact ⟨final, ending, steps + 1, .continued running step trace, closed, trailing⟩
      obtain ⟨rest, prior, children, remainingHere, remainingOuter, listed, reads, allowed, outer, total⟩ := pending
      rcases reads.decompose with ⟨before, close, noChildren⟩ |
        ⟨nextTokens, after, comma, followingGrammar⟩ |
        ⟨label, childValue, valueTokens, afterValue, laterChildren, work, permitted, start, childrenShape, readValue,
          followingGrammar⟩
      · subst children
        have spent : remainingHere = 0 := allowed.empty
        subst remainingHere
        subst tokens
        obtain ⟨position, body, tail, _, skipped, firstBytes, _, seen, later, _⟩ := lexed_next_ready lexed wire
        obtain ⟨closingByte, nextPosition, advanced, restBytes⟩ := read_closer seen firstBytes
        have positive : 0 < cursor.depth.val := by rw [depth]; simp
        obtain ⟨following, next, step, nextAt, nextParent, phase, nextDepth, length, closed⟩ :=
          step_close_ready skipped parentRead rowKind closingByte before advanced positive
        obtain ⟨maintained, nextValid, _, frame, _, _, _⟩ :=
          close_refines members valid running parentRead closed
        have nextPath : OpenSlots next following.parent ancestors := nextParent.symm ▸ outside.transport frame
        have level : following.depth.val = ancestors.length := by
          simp only [List.length_cons] at depth
          omega
        have todo := outer.rebase (next := next) (by
          intro entry present children linked
          have earlier := (older entry present).trans occupied
          exact linked.transport earlier frame (slot_not_sentinel_of_lt earlier))
        have room : next.len.val + remainingOuter ≤ capacity.val := by rw [length]; omega
        exact advance step maintained nextValid nextPath level room (phase.symm ▸ todo)
          later (nextAt ▸ restBytes) (by simp [← rank])
      · subst tokens
        obtain ⟨position, body, tail, _, skipped, firstBytes, _, seen, later, _⟩ := lexed_next_ready lexed wire
        obtain ⟨byte, nextPosition, nextByte, restBytes⟩ := delimiter_ready seen .comma rfl firstBytes
        let following := {cursor with position := nextPosition, phase := .Next}
        have step : parse.Index.step index input cursor limits mode = ok (.Ok following, index) :=
          step_comma_ready skipped parentRead rowKind byte after nextByte
        have nextPath : OpenSlots index following.parent ((current, kind) :: ancestors) := pathHere
        have nextValid : CursorValid index limits.depth_max following := valid
        have todo : ReplayTails input limits canonical index following.phase ((current, kind) :: ancestors)
            nextTokens count :=
          ⟨rest, prior, children, remainingHere, remainingOuter, listed, followingGrammar, allowed, outer, total⟩
        exact advance step members nextValid nextPath depth budget todo later restBytes (by simp [← rank])
      · subst tokens
        subst children
        obtain ⟨childCount, laterCount, counted, childFits, nameReady, follows⟩ := allowed.split
        have parentList : ChildList input index cursor.parent kind prior := atParent ▸ listed
        have space : index.len.val < capacity.val := by
          have positiveChild := fits_positive_count childFits
          omega
        have install {token : Token} {valueKind : Kind} {suffix : List Token}
            (opener : valueTokens = token :: suffix) (hasKind : tokenValueKind token = some valueKind) :
            ∃ (next : parse.Index capacity) (following : parse.Cursor) (node : Node)
                (nameSpan : Span) (child : Node) (tail : List Char),
              parse.Index.step index input cursor limits mode = ok (.Ok following, next) ∧
              next.len.val = index.len.val + 1 ∧ IndexMembers input next limits.object_members_max.val ∧
              CursorValid next limits.depth_max following ∧ MemberFrame index next cursor.parent ∧
              readNode next index.len = ok child ∧ index.len.val < next.len.val ∧
              child.parent = cursor.parent ∧ child.kind = valueKind ∧ child.first = NO_NODE ∧ node.kind = valueKind ∧
              parse.enter index.len {node with «name» := nameSpan, parent := cursor.parent} cursor.depth = ok following ∧
              sourceSuffix input following.position = wireBytes tail ∧ LexedSource canonical tail suffix ∧
              ReplayTails input limits canonical next .After ((current, kind) :: ancestors) afterValue
                (laterCount + remainingOuter) := by
          have tokenGrammar : Reads .value (token :: suffix) childValue afterValue work := opener ▸ readValue
          have localFits : Fits (profileLimits limits capacity) canonical cursor.depth.val childValue childCount := by
            rw [depth]
            exact childFits
          have tokenFits := read_value_token_fits tokenGrammar localFits
          have resolved : LexedSource canonical source (childHeader kind label ++ token :: suffix) := opener ▸ lexed
          obtain ⟨next, following, node, nameSpan, child, storedChildren, storedLabel, tail,
            step, size, maintained, nextValid, frame, childRead, childUsed, owner, childKind, empty,
            nodeKind, entered, afterBytes, afterTokens, resized, order, sameName⟩ :=
            replay_insert_child members valid used parentRead rowKind parentList space permitted
              resolved wire hasKind tokenFits nameReady
          have nextList : ChildList input next current kind storedChildren := atParent.symm ▸ resized
          have followingBudget := follows selected_mode_is_canonical sameName order
          have stillOuter := outer.rebase (next := next) (by
            intro entry present entries linked
            have earlier := older entry present
            have different : entry.1 ≠ cursor.parent := by
              intro equal
              rw [equal, atParent] at earlier
              exact (Nat.lt_irrefl _ earlier)
            exact linked.transport (earlier.trans occupied) frame different)
          exact ⟨next, following, node, nameSpan, child, tail, step, size, maintained, nextValid, frame,
            childRead, childUsed, owner, childKind, empty, nodeKind, entered, afterBytes, afterTokens,
            rest, storedChildren, laterChildren, laterCount, remainingOuter,
            nextList, followingGrammar, followingBudget, stillOuter, rfl⟩
        rcases reads_value_decompose readValue with
          ⟨token, valueKind, opener, hasKind, notObject, notArray⟩ |
          ⟨childKind, innerTokens, innerValues, opener, shape, innerGrammar⟩
        · obtain ⟨next, following, node, nameSpan, child, tail, step, size, maintained, nextValid, frame,
            _, _, _, _, _, nodeKind, entered, bytes, lexicalTail, todo⟩ := install opener hasKind
          obtain ⟨parent, phase, sameDepth⟩ := enter_replay_scalar
            (nodeKind.symm ▸ notObject) (nodeKind.symm ▸ notArray) entered
          change following.parent = cursor.parent at parent
          have nextPath : OpenSlots next following.parent ((current, kind) :: ancestors) :=
            parent.symm ▸ pathHere.transport frame
          have room : next.len.val + (laterCount + remainingOuter) ≤ capacity.val := by
            have paid := fits_positive_count childFits
            omega
          exact advance step maintained nextValid nextPath (sameDepth.symm ▸ depth) room
            (phase.symm ▸ todo) lexicalTail bytes (by
              rw [← rank, opener]
              simp only [List.length_append, List.length_cons]
              omega)
        · have hasKind : tokenValueKind childKind.opener = some childKind.parserKind := by cases childKind <;> rfl
          obtain ⟨next, following, node, nameSpan, child, tail, step, size, maintained, nextValid, frame,
            childRead, childUsed, owner, container, empty, nodeKind, entered, bytes, lexicalTail, todo⟩ :=
            install opener hasKind
          obtain ⟨parent, phase, deeper⟩ := enter_replay_container
            (node := {node with «name» := nameSpan, parent := cursor.parent}) nodeKind entered
          have nextPath : OpenSlots next following.parent ((index.len, childKind) :: (current, kind) :: ancestors) :=
            parent.symm ▸ .opened childUsed childRead container (owner ▸ pathHere.transport frame) pathHere.occupied
          have level : following.depth.val = ((index.len, childKind) :: (current, kind) :: ancestors).length := by
            rw [deeper, depth]
            simp
          rw [shape] at childFits
          obtain ⟨_, innerCount, allocated, innerBudget⟩ := PendingChildren.init childFits
          have room : next.len.val + (innerCount + (laterCount + remainingOuter)) ≤ capacity.val := by omega
          have pendingNext : ReplayTails input limits canonical next .First
              ((index.len, childKind) :: (current, kind) :: ancestors) innerTokens
                (innerCount + (laterCount + remainingOuter)) :=
            ⟨afterValue, [], innerValues, innerCount, laterCount + remainingOuter,
              ChildList.empty_at_opening childRead container empty, innerGrammar, innerBudget, todo, rfl⟩
          exact advance step maintained nextValid nextPath level room (phase.symm ▸ pendingNext)
            lexicalTail bytes (by
              rw [← rank, opener]
              simp only [List.length_append, List.length_cons]
              omega)

/-- Every independently accepted bounded JSON document has a successful
finite run of the translated public decoder in the selected mode. -/
theorem decode_acceptance_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {value : Value}
    (accepted : Accepts (profileLimits limits capacity) canonical (inputByteArray input) value) :
    ∃ document, decode_with capacity input limits (if canonical then .Canonical else .Alternate) =
      ok (.Ok document) := by
  obtain ⟨inputRoom, source, tokens, count, wire, lexed, grammar, bounded, fits⟩ := acceptance_source accepted
  obtain ⟨work, read⟩ := grammar
  let mode := replayMode canonical
  let empty : parse.Index capacity := ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩
  have startRoot {token : Token} {kind : Kind} {suffix : List Token}
      (opener : tokens = token :: suffix) (hasKind : tokenValueKind token = some kind) :
      ∃ (start : Usize) (node : Node) (index : parse.Index capacity) (cursor : parse.Cursor) (tail : List Char),
        parse.skip input 0#usize mode = ok (.Ok start) ∧
        parse.value input start 0#usize limits mode = ok (.Ok node) ∧ node.kind = kind ∧
        parse.Index.push empty node = ok (.Ok 0#usize, index) ∧ parse.enter 0#usize node 0#usize = ok cursor ∧
        readNode index 0#usize = ok node ∧ index.len.val = 1 ∧
        sourceSuffix input cursor.position = wireBytes tail ∧ LexedSource canonical tail suffix := by
    have sourceGrammar : Reads .value (token :: suffix) value [] work := opener ▸ read
    have tokenFits := read_value_token_fits (depth := 0#usize) sourceGrammar fits
    have sourceLexed : LexedSource canonical source (token :: suffix) := opener ▸ lexed
    obtain ⟨start, _, tail, _, skipped, firstBytes, _, seen, trailing, _⟩ := lexed_next_ready sourceLexed wire
    obtain ⟨node, parsed, opened, leftover⟩ := parse_value_prefix_ready seen hasKind tokenFits firstBytes
    have capacityRoom : empty.len.val < capacity.val := (fits_positive_count fits).trans_le bounded
    obtain ⟨index, saved, _, length, _⟩ := push_room empty node capacityRoom
    have reserved : parse.Index.push empty node = ok (.Ok 0#usize, index) := saved
    obtain ⟨_, _, _, stored, _⟩ := push_reads reserved
    obtain ⟨cursor, openedCursor, _⟩ := ok_value
      (enter_total (slot := 0#usize) parsed (by scalar_tac) node.name node.parent)
    have enters : parse.enter 0#usize node 0#usize = ok cursor := by cases node; exact openedCursor
    have ends := enter_position enters
    exact ⟨start, node, index, cursor, tail, skipped, parsed, opened, reserved, enters, stored, length,
      ends ▸ leftover, trailing⟩
  have finishRoot {start : Usize} {node : Node} {index : parse.Index capacity} {cursor : parse.Cursor}
      {path : List OpenContainer} {suffix : List Token} {tail : List Char} {need : Nat}
      (leading : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok node))
      (reserved : parse.Index.push empty node = ok (.Ok 0#usize, index))
      (entered : parse.enter 0#usize node 0#usize = ok cursor)
      (opened : OpenSlots index cursor.parent path) (depth : cursor.depth.val = path.length)
      (room : index.len.val + need ≤ capacity.val)
      (todo : ReplayTails input limits canonical index cursor.phase path suffix need)
      (bytes : sourceSuffix input cursor.position = wireBytes tail) (remaining : LexedSource canonical tail suffix) :
      ∃ document, decode_with capacity input limits mode = ok (.Ok document) := by
    obtain ⟨known, valid, inside⟩ := initialized_parser parsed reserved entered
    obtain ⟨final, _, _, trace, completed, trailing⟩ :=
      replay_steps known valid opened depth inside room todo remaining bytes
    exact ⟨⟨input, final, limits⟩, decode_trace_ready inputRoom leading parsed reserved entered trace completed trailing⟩
  rcases reads_value_decompose read with
    ⟨token, kind, opener, hasKind, notObject, notArray⟩ |
    ⟨kind, innerTokens, children, opener, shape, innerGrammar⟩
  · obtain ⟨start, node, index, cursor, tail, leading, parsed, nodeKind, reserved, entered, _, one, bytes, later⟩ :=
      startRoot opener hasKind
    have noParent := (value_empty_member_links parsed).2.2.2.2
    obtain ⟨parent, _, depth⟩ :=
      enter_replay_scalar (nodeKind.symm ▸ notObject) (nodeKind.symm ▸ notArray) entered
    have opened : OpenSlots index cursor.parent [] := (parent.trans noParent).symm ▸ .finished
    have room : index.len.val + 0 ≤ capacity.val := by
      have positive := fits_positive_count fits
      omega
    exact finishRoot leading parsed reserved entered opened (by rw [depth]; rfl) room ⟨rfl, rfl⟩ bytes later
  · have hasKind : tokenValueKind kind.opener = some kind.parserKind := by cases kind <;> rfl
    obtain ⟨start, node, index, cursor, tail, leading, parsed, nodeKind, reserved, entered, stored, one, bytes, later⟩ :=
      startRoot opener hasKind
    obtain ⟨empty, _, _, _, noParent⟩ := value_empty_member_links parsed
    obtain ⟨parent, phase, depth⟩ := enter_replay_container nodeKind entered
    have present : (0#usize).val < index.len.val := by scalar_tac
    have opened : OpenSlots index cursor.parent [(0#usize, kind)] :=
      parent.symm ▸ .opened present stored nodeKind (noParent.symm ▸ .finished) (by simp)
    rw [shape] at fits
    obtain ⟨_, childCount, counted, pendingChildren⟩ := PendingChildren.init fits
    have room : index.len.val + childCount ≤ capacity.val := by omega
    have todo : ReplayTails input limits canonical index .First [(0#usize, kind)] innerTokens childCount :=
      ⟨[], [], children, childCount, 0, ChildList.empty_at_opening stored nodeKind empty,
        innerGrammar, pendingChildren, ⟨rfl, rfl⟩, (Nat.add_zero _).symm⟩
    exact finishRoot leading parsed reserved entered opened (by rw [depth]; rfl) room (phase.symm ▸ todo) bytes later

theorem canonical_decode_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {value : Value} (accepted : Canonical (profileLimits limits capacity) (inputByteArray input) value) :
    ∃ document, decode_canonical capacity input limits = ok (.Ok document) ∧
      IndexedValue input document.index 0#usize value := by
  obtain ⟨document, decoded⟩ := decode_acceptance_complete accepted
  obtain ⟨returned, spec, found⟩ := canonical_decode_accepts decoded
  exact ⟨document, decoded, canonical_unique spec accepted ▸ found⟩

theorem general_decode_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {value : Value} (accepted : General (profileLimits limits capacity) (inputByteArray input) value) :
    ∃ document indexed, fictionet_proto_json.decode capacity input limits = ok (.Ok document) ∧
      IndexedValue input document.index 0#usize indexed ∧ Equivalent value indexed := by
  obtain ⟨document, decoded⟩ := decode_acceptance_complete accepted
  obtain ⟨returned, indexed, spec, found, agreement⟩ := general_decode_accepts decoded
  exact ⟨document, indexed, decoded, found, accepts_unique spec accepted ▸ agreement⟩

/-- A bounded wire is accepted by the translated canonical decoder with
the specified value exactly when the independent canonical profile accepts it. -/
theorem canonical_decode_iff {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {value : Value} :
    Canonical (profileLimits limits capacity) (inputByteArray input) value ↔
      ∃ document, decode_canonical capacity input limits = ok (.Ok document) ∧
        IndexedValue input document.index 0#usize value := by
  constructor
  · exact canonical_decode_complete
  · rintro ⟨document, decoded, meaning⟩
    obtain ⟨actual, accepted, indexed⟩ := canonical_decode_accepts decoded
    exact indexed.unique meaning ▸ accepted

/-- A bounded wire has an independent general-profile interpretation
exactly when the translated public general decoder succeeds. -/
theorem general_decode_iff {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits} :
    (∃ value, General (profileLimits limits capacity) (inputByteArray input) value) ↔
      ∃ document, fictionet_proto_json.decode capacity input limits = ok (.Ok document) := by
  constructor
  · rintro ⟨value, accepted⟩
    obtain ⟨document, _, decoded, _, _⟩ := general_decode_complete accepted
    exact ⟨document, decoded⟩
  · rintro ⟨document, decoded⟩
    obtain ⟨value, _, accepted, _, _⟩ := general_decode_accepts decoded
    exact ⟨value, accepted⟩

end JsonProtoSpec.Runtime
