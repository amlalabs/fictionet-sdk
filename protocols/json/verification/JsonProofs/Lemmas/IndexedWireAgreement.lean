module

public import JsonProofs.Lemmas.IndexedGrammarTail
public import JsonProofs.Lemmas.GeneralWireTrace
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private inductive OpenSlots {capacity : Usize} (index : parse.Index capacity) :
    Usize → List OpenContainer → Prop where
  | finished : OpenSlots index NO_NODE []
  | opened {kind : ContainerKind} (used : slot.val < index.len.val)
      (read : readNode index slot = ok row) (container : row.kind = kind.parserKind)
      (outside : OpenSlots index row.parent ancestors)
      (earlier : ∀ entry ∈ ancestors, entry.1.val < slot.val) :
      OpenSlots index slot ((slot, kind) :: ancestors)

private theorem OpenSlots.occupied {capacity : Usize} {index : parse.Index capacity}
    (openSlots : OpenSlots index current path) (entry : OpenContainer) (listed : entry ∈ path) :
    entry.1.val < index.len.val := by
  induction openSlots with
  | finished => simp at listed
  | opened used _ _ _ _ ih =>
    rcases List.mem_cons.mp listed with same | later
    · exact same.symm ▸ used
    · exact ih later

private theorem OpenSlots.transport {capacity : Usize} {index next : parse.Index capacity} {edited : Usize}
    (openSlots : OpenSlots index current path) (frame : MemberFrame index next edited) :
    OpenSlots next current path := by
  induction openSlots with
  | finished => exact .finished
  | opened used read kind _ earlier ih =>
    obtain ⟨fr⟩ := frame.read _ _ used read
    exact .opened (used.trans_le frame.length) fr.read (fr.same_opening.kind.trans kind) (fr.same_parent ▸ ih) earlier

private def StableRows {capacity : Usize} (index final : parse.Index capacity) : Prop :=
  ∀ slot row, slot.val < index.len.val → readNode index slot = ok row →
    ∃ actual, readNode final slot = ok actual ∧ SameOpening row actual

private theorem StableRows.prepend {capacity : Usize} {index next final : parse.Index capacity}
    {edited : Usize} (tail : StableRows next final) (frame : MemberFrame index next edited) :
    StableRows index final := by
  intro slot row used read
  obtain ⟨fr⟩ := frame.read slot row used read
  obtain ⟨actual, ending, unchanged⟩ := tail slot fr.changed (used.trans_le frame.length) fr.read
  exact ⟨actual, ending, fr.same_opening.trans unchanged⟩

private def ClosedLists {capacity : Usize} (input : Slice U8) (index final : parse.Index capacity)
    (path : List OpenContainer) : Prop :=
  ∀ owner kind children, owner.val < index.len.val → owner ∉ path.map Prod.fst →
    ChildList input index owner kind children → ChildList input final owner kind children

private theorem ClosedLists.prepend {capacity : Usize} {input : Slice U8}
    {index next final : parse.Index capacity} {edited : Usize} {path nextPath : List OpenContainer}
    (tail : ClosedLists input next final nextPath) (frame : MemberFrame index next edited)
    (staysOut : ∀ owner, owner.val < index.len.val → owner ∉ path.map Prod.fst →
      owner ≠ edited ∧ owner ∉ nextPath.map Prod.fst) :
    ClosedLists input index final path := by
  intro owner kind children used outside linked
  obtain ⟨different, stillOutside⟩ := staysOut owner used outside
  exact tail owner kind children (used.trans_le frame.length) stillOutside (linked.transport used frame different)

private theorem ChildList.kind_of_read {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {kind : ContainerKind} {children : List ChildEntry}
    (list : ChildList input index owner kind children) (read : readNode index owner = ok row) :
    row.kind = kind.parserKind := by
  cases list with
  | array before kind _ _ | object before kind _ _ =>
    exact ok_injective (before.symm.trans read) ▸ kind

private theorem ContainerKind.kind_injective {left right : ContainerKind}
    (kind : left.parserKind = right.parserKind) : left = right := by
  cases left <;> cases right <;> simp_all [ContainerKind.parserKind]

private theorem PrefixTokens.header {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {position start : Usize} {span : Span} {header : List Token}
    {kind : ContainerKind} {label : List Char}
    (named : PrefixTokens input limits mode parent position start span header)
    (container : parent.kind = kind.parserKind)
    (nameRead : kind = .object → ∃ first, span.start + 1#usize = ok first ∧ NameScalars input first label) :
    header = childHeader kind label := by
  cases named with
  | array isArray _ =>
    have same : kind = .array := ContainerKind.kind_injective (container.symm.trans isArray)
    subst kind
    rfl
  | object isObject _ advance decoded =>
    have same : kind = .object := ContainerKind.kind_injective (container.symm.trans isObject)
    subst kind
    obtain ⟨_, atLabel, parsed⟩ := nameRead rfl
    have sameStart := ok_injective (advance.symm.trans atLabel)
    cases sameStart
    rw [decoded.unique parsed]
    rfl

private inductive OpeningEntered (input : Slice U8) (node actual : Node) (token : Token)
    (slot : Usize) (following : parse.Cursor) : Prop where
  | scalar (parent_eq : following.parent = actual.parent) (phase_eq : following.phase = .After)
      (value : Value) (meaning : ScalarMeaning input node value)
      (grammar : ∀ tail, Reads .value (token :: tail) value tail 1) :
      OpeningEntered input node actual token slot following
  | container (kind : ContainerKind) (kind_eq : actual.kind = kind.parserKind)
      (parent_eq : following.parent = slot) (phase_eq : following.phase = .First)
      (opener_eq : token = kind.opener) :
      OpeningEntered input node actual token slot following

private theorem OpeningToken.entered {input : Slice U8} {node actual : Node} {token : Token}
    {slot depth : Usize} {following : parse.Cursor}
    (opening : OpeningToken input node token) (same : SameOpening node actual)
    (entered : parse.enter slot actual depth = ok following) :
    OpeningEntered input node actual token slot following := by
  have scalar {value : Value} (meaning : ScalarMeaning input node value)
      (read : ∀ tail, Reads .value (token :: tail) value tail 1) :
      OpeningEntered input node actual token slot following := by
    have ⟨noObject, noArray⟩ := (meaning.transport same).noncontainer
    rw [enter_eq_enter_parts, enter_parts_scalar_eq noObject noArray] at entered
    rw [← ok_injective entered]
    exact .scalar rfl rfl value meaning read
  cases opening with
  | @container kind container =>
    have actualKind := same.kind.trans container
    rw [enter_eq_enter_parts] at entered
    cases enter_parts_ok_of_eval entered with
    | container _ _ _ _ cursorEq =>
      rw [cursorEq]
      exact .container kind actualKind rfl rfl rfl
    | scalar notObj notArr _ =>
      cases kind <;> simp [ContainerKind.parserKind] at actualKind <;> contradiction
  | null meaning => exact scalar meaning fun _ => .null
  | boolean meaning => exact scalar meaning fun _ => .boolean
  | number meaning => exact scalar meaning fun _ => .number
  | string meaning => exact scalar meaning fun _ => .string

private theorem TokensFrom.agreement {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {index final : parse.Index capacity} {cursor ending : parse.Cursor} {tokens : List Token}
    (trace : TokensFrom input limits mode index cursor final ending tokens)
    (finished : ending.parent = NO_NODE) (before : IndexMembers input index limits.object_members_max.val)
    (openSlots : OpenSlots index cursor.parent path) :
    IndexedGrammarTail input index final mode cursor.phase path tokens ∧
      StableRows index final ∧ ClosedLists input index final path := by
  induction trace generalizing path with
  | @stopped index cursor =>
    generalize same : cursor.parent = current at openSlots
    cases openSlots with
    | finished => exact ⟨.nil, fun _ row _ read => ⟨row, read, .refl _⟩, fun _ _ _ _ _ links => links⟩
    | opened used _ _ _ _ => exact ((slot_not_sentinel_of_lt used) (same.symm.trans finished)).elim
  | @continued index cursor next following head final ending tokens running stepped step tail ih =>
    generalize atParent : cursor.parent = current at openSlots
    cases openSlots with
    | finished => exact (running atParent).elim
    | @opened _ row ancestors kind occupied read rowKind outside older =>
      have currentPath : OpenSlots index cursor.parent ((current, kind) :: ancestors) :=
        atParent.symm ▸ .opened occupied read rowKind outside older
      have used : cursor.parent.val < index.len.val := atParent ▸ occupied
      have currentRead : readNode index cursor.parent = ok row := atParent ▸ read
      cases step with
      | close _ parentRead parentKind _ _ frame allowed outer resume maintained =>
        have sameRow := ok_injective (currentRead.symm.trans parentRead)
        cases sameRow
        have sameKind := ContainerKind.kind_injective (rowKind.symm.trans parentKind)
        cases sameKind
        obtain ⟨rest, stable, frozen⟩ :=
          ih finished maintained (outer.symm ▸ outside.transport frame)
        rw [resume] at rest
        have parentClosed : current ∉ ancestors.map Prod.fst := by
          intro listed
          obtain ⟨entry, found, sameSlot⟩ := List.mem_map.mp listed
          have bound := older entry found
          rw [sameSlot] at bound
          exact (Nat.lt_irrefl _ bound)
        refine ⟨.cons (ReadsChildren.close kind allowed tokens) .nil ?_ ?_,
          stable.prepend frame, frozen.prepend frame ?_⟩
        · intro previous list
          have stays := list.transport occupied frame (slot_not_sentinel_of_lt occupied)
          exact ⟨previous, frozen current kind previous (occupied.trans_le frame.length) parentClosed stays,
            by simpa only [List.append_nil] using ChildOrder.refl mode kind previous⟩
        · apply rest.rebase
          intro entry listed children links
          have earlier := older entry listed
          have present := earlier.trans occupied
          exact links.transport present frame (slot_not_sentinel_of_lt present)
        · intro owner present absent
          exact ⟨slot_not_sentinel_of_lt present, fun later => absent (List.mem_cons_of_mem _ later)⟩
      | comma _ _ _ unchanged sameParent after nextPhase =>
        subst next
        obtain ⟨rest, stable, frozen⟩ := ih finished before (sameParent.symm ▸ currentPath)
        rw [nextPhase] at rest
        rw [after]
        exact ⟨rest.comma, stable, frozen⟩
      | @child position parent start nameSpan header node token newSlot storedRow _ parentRead named _
          opening _ allowed maintained frame entered newUsed stored owner sameOpening insertion fresh empty =>
        have sameRow := ok_injective (currentRead.symm.trans parentRead)
        cases sameRow
        obtain ⟨cl⟩ := insertion.lists before maintained used (used.trans_le frame.length)
        have sameKind : kind = cl.kind :=
          ContainerKind.kind_injective (rowKind.symm.trans (cl.old_list.kind_of_read currentRead))
        subst kind
        have cursorPath : OpenSlots index cursor.parent ((cursor.parent, cl.kind) :: ancestors) := by
          simpa only [atParent] using currentPath
        have headerEq := named.header rowKind cl.object_name
        have previousPath := cursorPath.transport frame
        have outerPreserved : ∀ entry ∈ ancestors, ∀ children,
            ChildList input index entry.1 entry.2 children → ChildList input next entry.1 entry.2 children := by
          intro entry listed children links
          have earlier := older entry listed
          exact links.transport (earlier.trans occupied) frame (fun same => by rw [same, atParent] at earlier; omega)
        have sameForEnter : SameOpening node {node with «name» := nameSpan, parent := cursor.parent} :=
          ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
        have appendChild {value indexed : Value} {work : Nat} {rest : List Token}
            (grammar : Reads .value (token :: tokens) value rest work)
            (valueIndexed : IndexedValue input final newSlot indexed) (agreement : ValueAgreement mode value indexed)
            (grammarTail : IndexedGrammarTail input next final mode .After ((cursor.parent, cl.kind) :: ancestors) rest) :
            IndexedGrammarTail input index final mode cursor.phase ((cursor.parent, cl.kind) :: ancestors)
              ((header ++ [token]) ++ tokens) := by
          rw [headerEq, List.append_assoc, List.singleton_append]
          exact grammarTail.child allowed grammar ⟨rfl, indexed, valueIndexed, agreement⟩
            cl.old_list cl.new_list cl.order outerPreserved
        cases opening.entered sameForEnter entered with
        | scalar parent resume value scalar grammar =>
          change following.parent = cursor.parent at parent
          obtain ⟨rest, stable, frozen⟩ :=
            ih (path := (cursor.parent, cl.kind) :: ancestors) finished maintained (parent.symm ▸ previousPath)
          rw [resume] at rest
          obtain ⟨actual, found, later⟩ := stable newSlot storedRow newUsed stored
          refine ⟨?_, stable.prepend frame, frozen.prepend frame ?_⟩
          · simpa only [atParent] using appendChild (grammar tokens)
              (.scalar found (scalar.transport (sameOpening.trans later))) (scalar.agreement mode) rest
          · intro position _ absent
            exact ⟨fun same => absent (by simp [same, atParent]), by simpa only [atParent] using absent⟩
        | container newKind parsedKind parent phase opener =>
          have parentPath : OpenSlots next storedRow.parent ((cursor.parent, cl.kind) :: ancestors) :=
            Eq.mp (congrArg (fun p => OpenSlots next p ((cursor.parent, cl.kind) :: ancestors)) owner.symm) previousPath
          have newPath : OpenSlots next following.parent ((newSlot, newKind) :: (cursor.parent, cl.kind) :: ancestors) :=
            parent.symm ▸ .opened newUsed stored (sameOpening.kind.trans parsedKind) parentPath (by
              intro entry listed
              rw [fresh]
              exact cursorPath.occupied entry listed)
          obtain ⟨rest, stable, frozen⟩ := ih finished maintained newPath
          rw [phase] at rest
          obtain ⟨ent⟩ := rest.entered
            (ChildList.empty_at_opening stored (sameOpening.kind.trans parsedKind) empty)
          refine ⟨?_, stable.prepend frame, frozen.prepend frame ?_⟩
          · simpa only [atParent] using
              appendChild (opener.symm ▸ ent.read) ent.indexed_value ent.agreement ent.outer
          · intro position present absent
            refine ⟨fun same => absent (by simp [same, atParent]), ?_⟩
            intro listed
            rcases List.mem_cons.mp listed with same | later
            · rw [same, fresh] at present
              exact (Nat.lt_irrefl _ present)
            · exact absent (by simpa only [atParent] using later)

/-- Every value read from the wire is realized by the returned index. Array
order is preserved in both modes, and canonical mode preserves object order. -/
theorem DocumentTokens.indexed_value {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {final : parse.Index capacity}
    {tokens : List Token} {value : Value}
    (observed : DocumentTokens input limits mode final tokens)
    (grammar : JsonProtoSpec.Document tokens value) :
    ∃ indexed, IndexedValue input final 0#usize indexed ∧ ValueAgreement mode value indexed := by
  have grammar' : JsonProtoSpec.Document (observed.token :: observed.rest) value :=
    observed.tokens_eq ▸ grammar
  obtain ⟨before, _, _⟩ := initialized_parser observed.parsed observed.pushed observed.entered
  have pr := push_reads observed.pushed
  have slotEq : observed.slot = 0#usize := pr.slot_eq
  have count : observed.index.len.val = 1 := by simpa [emptyIndex] using pr.len_val
  have used : (0#usize).val < observed.index.len.val := by change 0 < observed.index.len.val; omega
  have stored : readNode observed.index 0#usize = ok observed.node := slotEq ▸ pr.read_new
  have emptyLinks := value_empty_member_links observed.parsed
  cases observed.opened.entered (.refl observed.node) observed.entered with
  | scalar parent _ scalarValue meaning scalar =>
    have path : OpenSlots observed.index observed.cursor.parent [] :=
      (parent.trans emptyLinks.parent).symm ▸ .finished
    obtain ⟨rest, stable, _⟩ := observed.observed.agreement observed.completed before path
    have restEmpty : observed.rest = [] := by
      generalize hR : observed.rest = r at rest
      cases rest
      rfl
    have grammar0 : JsonProtoSpec.Document [observed.token] value := by
      rw [← restEmpty]
      exact grammar'
    have same := document_unique
      (⟨1, scalar []⟩ : JsonProtoSpec.Document [observed.token] scalarValue) grammar0
    subst value
    obtain ⟨actual, found, sameOpening⟩ := stable 0#usize observed.node used stored
    exact ⟨scalarValue, .scalar found (meaning.transport sameOpening), meaning.agreement mode⟩
  | container kind container parent phase opener =>
    have path : OpenSlots observed.index observed.cursor.parent [(0#usize, kind)] :=
      parent.symm ▸ .opened used stored container (emptyLinks.parent.symm ▸ .finished) (by simp)
    obtain ⟨rest, _, _⟩ := observed.observed.agreement observed.completed before path
    rw [phase] at rest
    obtain ⟨ent⟩ := rest.entered (ChildList.empty_at_opening stored container emptyLinks.first)
    have tailEmpty : ent.rest = [] := by
      have hOuter := ent.outer
      generalize hT : ent.rest = er at hOuter
      cases hOuter
      rfl
    have read0 : Reads .value (kind.opener :: observed.rest) ent.value [] ent.work := by
      have hRead := ent.read
      rw [tailEmpty] at hRead
      exact hRead
    have same := document_unique
      (⟨ent.work, opener.symm ▸ read0⟩ : JsonProtoSpec.Document (observed.token :: observed.rest) ent.value)
      grammar'
    exact ⟨ent.indexed, ent.indexed_value, same ▸ ent.agreement⟩

structure CanonicalDecodeIndexAgreement {capacity : Usize} (input : Slice U8)
    (document : fictionet_proto_json.Document capacity) where
  text : String
  tokens : List Token
  value : Value
  utf8 : String.fromUTF8? (inputByteArray input) = some text
  lexed : canonicalTokens text.toList = some tokens
  grammar : JsonProtoSpec.Document tokens value
  indexed : IndexedValue input document.index 0#usize value

/-- The value in a returned canonical index is the unique value of the
independent grammar on the original bytes. -/
theorem canonical_decode_index_agreement {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decode : decode_canonical capacity input limits = ok (.Ok document)) :
    Nonempty (CanonicalDecodeIndexAgreement input document) := by
  obtain ⟨wg⟩ := canonical_decode_wire_grammar decode
  obtain ⟨indexed, found, agreement⟩ := wg.observed.indexed_value wg.grammar
  exact ⟨{
    text := wg.text
    tokens := wg.tokens
    value := wg.value
    utf8 := wg.utf8
    lexed := wg.lexed
    grammar := wg.grammar
    indexed := (agreement.canonical rfl).symm ▸ found
  }⟩

structure GeneralDecodeIndexAgreement {capacity : Usize} (input : Slice U8)
    (document : fictionet_proto_json.Document capacity) where
  text : String
  tokens : List Token
  wire : Value
  indexed : Value
  utf8 : String.fromUTF8? (inputByteArray input) = some text
  lexed : generalTokens text.toList = some tokens
  grammar : JsonProtoSpec.Document tokens wire
  found : IndexedValue input document.index 0#usize indexed
  agreement : Equivalent wire indexed

/-- The general decoder preserves the independent wire value up to
recursive object member permutations. -/
theorem general_decode_index_agreement {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {document : fictionet_proto_json.Document capacity}
    (decode : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    Nonempty (GeneralDecodeIndexAgreement input document) := by
  obtain ⟨wg⟩ := general_decode_wire_grammar decode
  obtain ⟨indexed, found, agreement⟩ := wg.observed.indexed_value wg.grammar
  exact ⟨{
    text := wg.text
    tokens := wg.tokens
    wire := wg.value
    indexed := indexed
    utf8 := wg.utf8
    lexed := wg.lexed
    grammar := wg.grammar
    found := found
    agreement := agreement.equivalent
  }⟩

end JsonProtoSpec.Runtime
