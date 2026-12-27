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
private inductive ReplayTails {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (canonical : Bool) (index : parse.Index capacity) :
    parse.Phase → List OpenContainer → List Token → Nat → Prop where
  | nil {phase : parse.Phase} : ReplayTails input limits canonical index phase [] [] 0
  | cons {phase : parse.Phase} {owner : Usize} {kind : ContainerKind} {ancestors : List OpenContainer}
      {tokens rest : List Token} {previous : List ChildEntry} {pending : List (List Char × Value)}
      {innerCount outerCount : Nat}
      (linked : ChildList input index owner kind previous)
      (read : ReadsChildren kind phase tokens rest pending)
      (budget : PendingChildren (profileLimits limits capacity) canonical kind (ancestors.length + 1)
        previous pending innerCount)
      (remaining : ReplayTails input limits canonical index .After ancestors rest outerCount) :
      ReplayTails input limits canonical index phase ((owner, kind) :: ancestors) tokens (innerCount + outerCount)

private theorem ReplayTails.rebase {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {index next : parse.Index capacity} {phase : parse.Phase}
    {path : List OpenContainer} {tokens : List Token} {count : Nat}
    (tail : ReplayTails input limits canonical index phase path tokens count)
    (preserved : ∀ entry ∈ path, ∀ children,
      ChildList input index entry.1 entry.2 children → ChildList input next entry.1 entry.2 children) :
    ReplayTails input limits canonical next phase path tokens count := by
  induction tail with
  | nil => exact .nil
  | cons linked read budget _ ih =>
    exact .cons (preserved (_, _) (by simp) _ linked) read budget
      (ih (fun ancestor listed => preserved ancestor (List.mem_cons_of_mem _ listed)))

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
  rw [enter_eq_enter_parts] at entered
  cases enter_parts_ok_of_eval entered with
  | container _ _ _ depthVal cursorEq =>
    rw [cursorEq]
    exact ⟨rfl, rfl, depthVal⟩
  | scalar notObj notArr _ =>
    cases kind <;> simp [ContainerKind.parserKind] at container <;> contradiction

private theorem enter_replay_scalar {slot depth : Usize} {node : Node} {cursor : parse.Cursor}
    (notObject : node.kind ≠ .Object) (notArray : node.kind ≠ .Array)
    (entered : parse.enter slot node depth = ok cursor) :
    cursor.parent = node.parent ∧ cursor.phase = .After ∧ cursor.depth = depth := by
  rw [enter_eq_enter_parts, enter_parts_scalar_eq notObject notArray] at entered
  rw [← ok_injective entered]
  exact ⟨rfl, rfl, rfl⟩

private theorem selected_mode_is_canonical {canonical : Bool} (selected : canonical = true) :
    replayMode canonical = .Canonical := by
  subst canonical
  rfl

private structure ReplayDone {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (index : parse.Index capacity) (cursor : parse.Cursor) where
  final : parse.Index capacity
  ending : parse.Cursor
  steps : Nat
  trace : ParserSteps input limits mode index cursor steps final ending
  completed : ending.parent = NO_NODE
  trailing : parse.skip input ending.position mode = ok (.Ok (Slice.len input))

private structure ReplayInstall {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (canonical : Bool) (index : parse.Index capacity) (cursor : parse.Cursor)
    (current : Usize) (kind : ContainerKind) (ancestors : List OpenContainer)
    (valueKind : Kind) (suffix afterValue : List Token) (tailCount : Nat) where
  next : parse.Index capacity
  following : parse.Cursor
  node : Node
  nameSpan : Span
  child : Node
  tail : List Char
  step : parse.Index.step index input cursor limits (replayMode canonical) = ok (.Ok following, next)
  size : next.len.val = index.len.val + 1
  maintained : IndexMembers input next limits.object_members_max.val
  nextValid : CursorValid next limits.depth_max following
  frame : MemberFrame index next cursor.parent
  childRead : readNode next index.len = ok child
  childUsed : index.len.val < next.len.val
  owner : child.parent = cursor.parent
  childKind : child.kind = valueKind
  empty : child.first = NO_NODE
  nodeKind : node.kind = valueKind
  entered : parse.enter index.len {node with «name» := nameSpan, parent := cursor.parent} cursor.depth = ok following
  bytes : sourceSuffix input following.position = wireBytes tail
  lexicalTail : LexedSource canonical tail suffix
  todo : ReplayTails input limits canonical next .After ((current, kind) :: ancestors) afterValue tailCount

private theorem replay_steps {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {index : parse.Index capacity} {cursor : parse.Cursor} {path : List OpenContainer}
    {tokens : List Token} {source : List Char} {count : Nat}
    (members : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (openSlots : OpenSlots index cursor.parent path)
    (depth : cursor.depth.val = path.length) (inside : cursor.position.val ≤ input.length)
    (budget : index.len.val + count ≤ capacity.val)
    (pending : ReplayTails input limits canonical index cursor.phase path tokens count)
    (lexed : LexedSource canonical source tokens) (wire : sourceSuffix input cursor.position = wireBytes source) :
    Nonempty (ReplayDone input limits (replayMode canonical) index cursor) := by
  induction rank : tokens.length using Nat.strong_induction_on
    generalizing index cursor path tokens source count with
  | h remaining ih =>
    generalize atParent : cursor.parent = current at openSlots
    cases openSlots with
    | finished =>
      cases pending with
      | nil =>
        exact ⟨{
          final := index
          ending := cursor
          steps := 0
          trace := .stopped
          completed := atParent
          trailing := lexed_end_ready lexed inside wire
        }⟩
    | @opened _ row ancestors kind occupied found rowKind outside older =>
      have used : cursor.parent.val < index.len.val := atParent.symm ▸ occupied
      have parentRead : readNode index cursor.parent = ok row := atParent.symm ▸ found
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
          Nonempty (ReplayDone input limits mode index cursor) := by
        have within := (step_position_progress inside step).2
        obtain ⟨res⟩ := ih _ less nextMembers nextValid path level within room todo rest bytes rfl
        exact ⟨{
          final := res.final
          ending := res.ending
          steps := res.steps + 1
          trace := .continued running step res.trace
          completed := res.completed
          trailing := res.trailing
        }⟩
      cases pending with
      | @cons _ _ _ _ _ rest prior children remainingHere remainingOuter listed reads allowed outer =>
        cases reads.decompose with
        | close before close noChildren =>
          subst children
          have spent : remainingHere = 0 := allowed.empty
          subst remainingHere
          subst tokens
          obtain ⟨nxt⟩ := lexed_next_ready lexed wire
          obtain ⟨closingByte, nextPosition, advanced, restBytes⟩ := read_closer nxt.head nxt.wire
          have positive : 0 < cursor.depth.val := by rw [depth]; simp
          obtain ⟨sc⟩ := step_close_ready (limits := limits) nxt.skipped parentRead rowKind closingByte before advanced positive
          have cr := close_refines members valid running parentRead sc.close_eval
          have nextPath : OpenSlots sc.closed sc.following.parent ancestors :=
            sc.parent_eq.symm ▸ outside.transport cr.frame
          have level : sc.following.depth.val = ancestors.length := by
            simp only [List.length_cons] at depth
            have := sc.depth_eq
            omega
          have todo := outer.rebase (next := sc.closed) (by
            intro entry present children linked
            have earlier := (older entry present).trans occupied
            exact linked.transport earlier cr.frame (slot_not_sentinel_of_lt earlier))
          have room : sc.closed.len.val + remainingOuter ≤ capacity.val := by rw [sc.len_eq]; omega
          exact advance sc.stepped cr.members cr.cursor_valid nextPath level room (sc.phase_eq.symm ▸ todo)
            nxt.rest (by rw [sc.position_eq]; exact restBytes) (by simp [← rank])
        | comma nextTokens after comma followingGrammar =>
          subst tokens
          obtain ⟨nxt⟩ := lexed_next_ready lexed wire
          obtain ⟨byte, nextPosition, nextByte, restBytes⟩ := delimiter_ready nxt.head .comma rfl nxt.wire
          let following := {cursor with position := nextPosition, phase := .Next}
          have step : parse.Index.step index input cursor limits mode = ok (.Ok following, index) :=
            step_comma_ready nxt.skipped parentRead rowKind byte after nextByte
          have nextPath : OpenSlots index following.parent ((current, kind) :: ancestors) := pathHere
          have nextValid : CursorValid index limits.depth_max following := valid
          have todo : ReplayTails input limits canonical index following.phase ((current, kind) :: ancestors)
              nextTokens (remainingHere + remainingOuter) :=
            .cons listed followingGrammar allowed outer
          exact advance step members nextValid nextPath depth budget todo nxt.rest restBytes (by simp [← rank])
        | child label childValue valueTokens afterValue laterChildren work permitted start childrenShape readValue
            followingGrammar =>
          subst tokens
          subst children
          obtain ⟨sp⟩ := allowed.split
          have counted := sp.sum_eq
          have parentList : ChildList input index cursor.parent kind prior := atParent ▸ listed
          have space : index.len.val < capacity.val := by
            have positiveChild := fits_positive_count sp.child_fits
            omega
          have install {token : Token} {valueKind : Kind} {suffix : List Token}
              (opener : valueTokens = token :: suffix) (hasKind : tokenValueKind token = some valueKind) :
              Nonempty (ReplayInstall input limits canonical index cursor current kind ancestors valueKind suffix afterValue
                (sp.laterCount + remainingOuter)) := by
            have tokenGrammar : Reads .value (token :: suffix) childValue afterValue work := opener ▸ readValue
            have localFits : Fits (profileLimits limits capacity) canonical cursor.depth.val childValue sp.nextCount := by
              rw [depth]
              exact sp.child_fits
            have tokenFits := read_value_token_fits tokenGrammar localFits
            have resolved : LexedSource canonical source (childHeader kind label ++ token :: suffix) := opener ▸ lexed
            obtain ⟨ins⟩ := replay_insert_child members valid used parentRead rowKind parentList space permitted
              resolved wire hasKind tokenFits (fun h =>
                ⟨(sp.object_name h).fits, (sp.object_name h).room, (sp.object_name h).absent,
                  (sp.object_name h).ordered⟩)
            have nextList : ChildList input ins.next current kind ins.storedChildren := atParent.symm ▸ ins.child_list
            have followingBudget := sp.follows selected_mode_is_canonical ins.object_label ins.child_order
            have stillOuter := outer.rebase (next := ins.next) (by
              intro entry present entries linked
              have earlier := older entry present
              have different : entry.1 ≠ cursor.parent := by
                intro equal
                rw [equal, atParent] at earlier
                exact (Nat.lt_irrefl _ earlier)
              exact linked.transport (earlier.trans occupied) ins.frame different)
            exact ⟨{
              next := ins.next
              following := ins.following
              node := ins.node
              nameSpan := ins.nameSpan
              child := ins.row
              tail := ins.tail
              step := ins.stepped
              size := ins.len_val
              maintained := ins.members
              nextValid := ins.cursor_valid
              frame := ins.frame
              childRead := ins.row_read
              childUsed := ins.slot_occupied
              owner := ins.row_parent
              childKind := ins.row_kind
              empty := ins.row_first
              nodeKind := ins.node_kind
              entered := ins.entered
              bytes := ins.wire
              lexicalTail := ins.rest
              todo := .cons nextList followingGrammar followingBudget stillOuter
            }⟩
          cases reads_value_decompose readValue with
          | scalar token valueKind opener hasKind notObject notArray =>
            obtain ⟨ins⟩ := install opener hasKind
            obtain ⟨parent, phase, sameDepth⟩ := enter_replay_scalar
              (ins.nodeKind.symm ▸ notObject) (ins.nodeKind.symm ▸ notArray) ins.entered
            change ins.following.parent = cursor.parent at parent
            have nextPath : OpenSlots ins.next ins.following.parent ((current, kind) :: ancestors) :=
              parent.symm ▸ pathHere.transport ins.frame
            have room : ins.next.len.val + (sp.laterCount + remainingOuter) ≤ capacity.val := by
              have paid := fits_positive_count sp.child_fits
              have := ins.size
              omega
            exact advance ins.step ins.maintained ins.nextValid nextPath (sameDepth.symm ▸ depth) room
              (phase.symm ▸ ins.todo) ins.lexicalTail ins.bytes (by
                rw [← rank, opener]
                simp only [List.length_append, List.length_cons]
                omega)
          | container childKind innerTokens innerValues opener shape innerGrammar =>
            have hasKind : tokenValueKind childKind.opener = some childKind.parserKind := by cases childKind <;> rfl
            obtain ⟨ins⟩ := install opener hasKind
            obtain ⟨parent, phase, deeper⟩ := enter_replay_container
              (node := {ins.node with «name» := ins.nameSpan, parent := cursor.parent}) ins.nodeKind ins.entered
            have nextPath : OpenSlots ins.next ins.following.parent ((index.len, childKind) :: (current, kind) :: ancestors) :=
              parent.symm ▸ .opened ins.childUsed ins.childRead ins.childKind (ins.owner ▸ pathHere.transport ins.frame)
                pathHere.occupied
            have level : ins.following.depth.val = ((index.len, childKind) :: (current, kind) :: ancestors).length := by
              rw [deeper, depth]
              simp
            have childFits : Fits (profileLimits limits capacity) canonical (ancestors.length + 1)
                (containerValue childKind innerValues) sp.nextCount :=
              Eq.mp (congrArg (fun v => Fits (profileLimits limits capacity) canonical (ancestors.length + 1) v sp.nextCount) shape)
                sp.child_fits
            obtain ⟨_, innerCount, allocated, innerBudget⟩ := PendingChildren.init childFits
            have room : ins.next.len.val + (innerCount + (sp.laterCount + remainingOuter)) ≤ capacity.val := by
              have := ins.size
              omega
            have pendingNext : ReplayTails input limits canonical ins.next .First
                ((index.len, childKind) :: (current, kind) :: ancestors) innerTokens
                  (innerCount + (sp.laterCount + remainingOuter)) :=
              .cons (ChildList.empty_at_opening ins.childRead ins.childKind ins.empty)
                innerGrammar innerBudget ins.todo
            exact advance ins.step ins.maintained ins.nextValid nextPath level room (phase.symm ▸ pendingNext)
              ins.lexicalTail ins.bytes (by
                rw [← rank, opener]
                simp only [List.length_append, List.length_cons]
                omega)

private structure StartRootOk {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (canonical : Bool) (kind : Kind) (suffix : List Token) where
  start : Usize
  node : Node
  index : parse.Index capacity
  cursor : parse.Cursor
  tail : List Char
  leading : parse.skip input 0#usize (replayMode canonical) = ok (.Ok start)
  parsed : parse.value input start 0#usize limits (replayMode canonical) = ok (.Ok node)
  nodeKind : node.kind = kind
  reserved : parse.Index.push (emptyIndex capacity) node = ok (.Ok 0#usize, index)
  entered : parse.enter 0#usize node 0#usize = ok cursor
  stored : readNode index 0#usize = ok node
  one : index.len.val = 1
  bytes : sourceSuffix input cursor.position = wireBytes tail
  later : LexedSource canonical tail suffix

/-- Every independently accepted bounded JSON document has a successful
finite run of the translated public decoder in the selected mode. -/
theorem decode_acceptance_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {value : Value}
    (accepted : Accepts (profileLimits limits capacity) canonical (inputByteArray input) value) :
    ∃ document, decode_with capacity input limits (if canonical then .Canonical else .Alternate) =
      ok (.Ok document) := by
  obtain ⟨src⟩ := acceptance_source accepted
  obtain ⟨work, read⟩ := src.grammar
  let mode := replayMode canonical
  have startRoot {token : Token} {kind : Kind} {suffix : List Token}
      (opener : src.tokens = token :: suffix) (hasKind : tokenValueKind token = some kind) :
      Nonempty (StartRootOk (capacity := capacity) input limits canonical kind suffix) := by
    have sourceGrammar : Reads .value (token :: suffix) value [] work := opener ▸ read
    have tokenFits := read_value_token_fits (depth := 0#usize) sourceGrammar src.fits
    have sourceLexed : LexedSource canonical src.chars (token :: suffix) := opener ▸ src.lexed
    obtain ⟨nxt⟩ := lexed_next_ready sourceLexed src.source
    obtain ⟨node, parsed, opened, leftover⟩ := parse_value_prefix_ready nxt.head hasKind tokenFits nxt.wire
    have capacityRoom : (emptyIndex capacity).len.val < capacity.val := (fits_positive_count src.fits).trans_le src.bounded
    obtain ⟨pRoom⟩ := push_room (emptyIndex capacity) node capacityRoom
    have reserved : parse.Index.push (emptyIndex capacity) node = ok (.Ok 0#usize, pRoom.next) := pRoom.pushed
    have pr := push_reads reserved
    obtain ⟨cursor, openedCursor, _⟩ := ok_value
      (enter_total (slot := 0#usize) parsed (by scalar_tac) node.name node.parent)
    have enters : parse.enter 0#usize node 0#usize = ok cursor := by cases node; exact openedCursor
    have ends := enter_position enters
    exact ⟨{
      start := nxt.position
      node := node
      index := pRoom.next
      cursor := cursor
      tail := nxt.tail
      leading := nxt.skipped
      parsed := parsed
      nodeKind := opened
      reserved := reserved
      entered := enters
      stored := pr.read_new
      one := by simpa [emptyIndex] using pRoom.len_val
      bytes := ends ▸ leftover
      later := nxt.rest
    }⟩
  have finishRoot {start : Usize} {node : Node} {index : parse.Index capacity} {cursor : parse.Cursor}
      {path : List OpenContainer} {suffix : List Token} {tail : List Char} {need : Nat}
      (leading : parse.skip input 0#usize mode = ok (.Ok start))
      (parsed : parse.value input start 0#usize limits mode = ok (.Ok node))
      (reserved : parse.Index.push (emptyIndex capacity) node = ok (.Ok 0#usize, index))
      (entered : parse.enter 0#usize node 0#usize = ok cursor)
      (opened : OpenSlots index cursor.parent path) (depth : cursor.depth.val = path.length)
      (room : index.len.val + need ≤ capacity.val)
      (todo : ReplayTails input limits canonical index cursor.phase path suffix need)
      (bytes : sourceSuffix input cursor.position = wireBytes tail) (remaining : LexedSource canonical tail suffix) :
      ∃ document, decode_with capacity input limits mode = ok (.Ok document) := by
    obtain ⟨known, valid, inside⟩ := initialized_parser parsed reserved entered
    obtain ⟨done⟩ := replay_steps known valid opened depth inside room todo remaining bytes
    exact ⟨Document.mk input done.final limits,
      decode_trace_ready src.input_room leading parsed reserved entered done.trace done.completed done.trailing⟩
  cases reads_value_decompose read with
  | scalar token kind opener hasKind notObject notArray =>
    obtain ⟨sr⟩ := startRoot opener hasKind
    have noParent := (value_empty_member_links sr.parsed).parent
    obtain ⟨parent, _, depth⟩ :=
      enter_replay_scalar (sr.nodeKind.symm ▸ notObject) (sr.nodeKind.symm ▸ notArray) sr.entered
    have opened : OpenSlots sr.index sr.cursor.parent [] := (parent.trans noParent).symm ▸ .finished
    have room : sr.index.len.val + 0 ≤ capacity.val := by
      have positive := fits_positive_count src.fits
      have bounded := src.bounded
      have := sr.one
      omega
    exact finishRoot sr.leading sr.parsed sr.reserved sr.entered opened (by rw [depth]; rfl) room
      .nil sr.bytes sr.later
  | container kind innerTokens children opener shape innerGrammar =>
    have hasKind : tokenValueKind kind.opener = some kind.parserKind := by cases kind <;> rfl
    obtain ⟨sr⟩ := startRoot opener hasKind
    have emptyLinks := value_empty_member_links sr.parsed
    obtain ⟨parent, phase, depth⟩ := enter_replay_container sr.nodeKind sr.entered
    have present : (0#usize).val < sr.index.len.val := by have := sr.one; change 0 < sr.index.len.val; omega
    have opened : OpenSlots sr.index sr.cursor.parent [(0#usize, kind)] :=
      parent.symm ▸ .opened present sr.stored sr.nodeKind (emptyLinks.parent.symm ▸ .finished) (by simp)
    have fits : Fits (profileLimits limits capacity) canonical 0 (containerValue kind children) src.count :=
      Eq.mp (congrArg (fun v => Fits (profileLimits limits capacity) canonical 0 v src.count) shape) src.fits
    obtain ⟨_, childCount, counted, pendingChildren⟩ := PendingChildren.init fits
    have room : sr.index.len.val + childCount ≤ capacity.val := by
      have bounded := src.bounded
      have := sr.one
      omega
    have todo : ReplayTails input limits canonical sr.index .First [(0#usize, kind)] innerTokens (childCount + 0) :=
      .cons (ChildList.empty_at_opening sr.stored sr.nodeKind emptyLinks.first)
        innerGrammar pendingChildren .nil
    exact finishRoot sr.leading sr.parsed sr.reserved sr.entered opened (by rw [depth]; rfl)
      (by simpa using room) (phase.symm ▸ todo) sr.bytes sr.later

theorem canonical_decode_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {value : Value} (accepted : Canonical (profileLimits limits capacity) (inputByteArray input) value) :
    ∃ document, decode_canonical capacity input limits = ok (.Ok document) ∧
      IndexedValue input document.index 0#usize value := by
  obtain ⟨document, decoded⟩ := decode_acceptance_complete accepted
  have decodedC := (decode_canonical_eq_decode_with capacity input limits).trans decoded
  obtain ⟨returned, spec, found⟩ := canonical_decode_accepts decodedC
  exact ⟨document, decodedC, canonical_unique spec accepted ▸ found⟩

structure GeneralDecodeComplete {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (value : Value) (document : fictionet_proto_json.Document capacity) (indexed : Value) : Prop where
  decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)
  found : IndexedValue input document.index 0#usize indexed
  agreement : Equivalent value indexed

theorem GeneralDecodeComplete.to_conj {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {value indexed : Value}
    {document : fictionet_proto_json.Document capacity}
    (h : GeneralDecodeComplete input limits value document indexed) :
    fictionet_proto_json.decode capacity input limits = ok (.Ok document) ∧
      IndexedValue input document.index 0#usize indexed ∧ Equivalent value indexed :=
  ⟨h.decoded, h.found, h.agreement⟩

theorem general_decode_complete_ok {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {value : Value} (accepted : General (profileLimits limits capacity) (inputByteArray input) value) :
    ∃ (document : fictionet_proto_json.Document capacity) (indexed : Value),
      GeneralDecodeComplete input limits value document indexed := by
  obtain ⟨document, decoded⟩ := decode_acceptance_complete accepted
  have decodedG := (decode_eq_decode_with capacity input limits).trans decoded
  obtain ⟨returned, indexed, h⟩ := general_decode_accepts_ok decodedG
  exact ⟨document, indexed, {
    decoded := decodedG
    found := h.found
    agreement := accepts_unique h.accepted accepted ▸ h.agreement
  }⟩

theorem general_decode_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {value : Value} (accepted : General (profileLimits limits capacity) (inputByteArray input) value) :
    ∃ (document : fictionet_proto_json.Document capacity) (indexed : Value),
      fictionet_proto_json.decode capacity input limits = ok (.Ok document) ∧
      IndexedValue input document.index 0#usize indexed ∧ Equivalent value indexed := by
  obtain ⟨document, indexed, h⟩ := general_decode_complete_ok accepted
  exact ⟨document, indexed, h.to_conj⟩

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
    obtain ⟨document, _, h⟩ := general_decode_complete_ok accepted
    exact ⟨document, h.decoded⟩
  · rintro ⟨document, decoded⟩
    obtain ⟨value, _, h⟩ := general_decode_accepts_ok decoded
    exact ⟨value, h.accepted⟩

end JsonProtoSpec.Runtime
