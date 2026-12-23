module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.ParserMembers
public import JsonProofs.Lemmas.GeneralNumberNormalization

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The semantic value of a scalar index row. Numbers use the profile's
exact decimal grammar and strings use the translated scalar sequence. -/
inductive ScalarMeaning (input : Slice U8) (node : Node) : JsonProtoSpec.Value → Prop where
  | null (kind : node.kind = .Null) : ScalarMeaning input node .null
  | false (kind : node.kind = .False) : ScalarMeaning input node (.boolean false)
  | true (kind : node.kind = .True) : ScalarMeaning input node (.boolean true)
  | number (kind : node.kind = .Number)
      (read : generalNumber (numberSpanChars input node.span.start.val node.span.end.val) = some value) :
      ScalarMeaning input node (.number value)
  | string (kind : node.kind = .String) (advance : node.span.start + 1#usize = ok first)
      (read : NameScalars input first chars) : ScalarMeaning input node (.string chars)

theorem ScalarMeaning.unique {input : Slice U8} {node : Node}
    (left : ScalarMeaning input node value) (right : ScalarMeaning input node other) : value = other := by
  cases left <;> cases right <;> try (solve | rfl | grind)
  case string.string =>
    have starts {first second : Usize} (one : node.span.start + 1#usize = ok first)
        (two : node.span.start + 1#usize = ok second) : first = second :=
      ok_injective (one.symm.trans two)
    grind [NameScalars.unique]

theorem ScalarMeaning.noncontainer {input : Slice U8} {node : Node}
    (meaning : ScalarMeaning input node value) : node.kind ≠ .Object ∧ node.kind ≠ .Array := by
  cases meaning <;> simp_all

theorem OpeningOrigin.scalar_meaning {input : Slice U8} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (origin : OpeningOrigin input limits mode node) (noObject : node.kind ≠ .Object)
    (noArray : node.kind ≠ .Array) : ∃ value, ScalarMeaning input node value := by
  obtain ⟨depth, parsed, vo⟩ := origin.value
  have valueEnd := value_end_read vo.read
  rw [vo.kind, vo.ending noObject noArray] at valueEnd
  cases kind : node.kind <;> try contradiction
  case Null => exact ⟨.null, .null kind⟩
  case False => exact ⟨.boolean false, .false kind⟩
  case True => exact ⟨.boolean true, .true kind⟩
  case Number =>
    rw [kind] at valueEnd
    obtain ⟨number, scanned, ending⟩ := number_value_scan valueEnd
    have meaning := scan_general_number_span scanned
    rw [ending] at meaning
    cases magnitude : number.magnitude <;> rw [magnitude] at meaning
    · exact ⟨.number .zero, .number kind meaning⟩
    · obtain ⟨digits, _, read⟩ := meaning
      exact ⟨_, .number kind read⟩
  case String =>
    rw [kind, value_end_string_eq] at valueEnd
    obtain ⟨spelling, ⟨body⟩, _⟩ := (string_progress valueEnd).2.2
    obtain ⟨nb⟩ := body.name_budget
    exact ⟨.string nb.chars, .string kind nb.advance nb.names⟩

/-- Semantic tree over a finite returned index. The child and member
relations determine sibling order, and each recursive child is occupied
and was allocated after its container. -/
inductive IndexedValue {capacity : Usize} (input : Slice U8) (index : parse.Index capacity) :
    Usize → JsonProtoSpec.Value → Prop where
  | scalar (read : readNode index slot = ok node) (meaning : ScalarMeaning input node value) :
      IndexedValue input index slot value
  | array (read : readNode index slot = ok node) (kind : node.kind = .Array)
      (chain : SiblingChain index node.first children)
      (owned : ∀ child ∈ children, OwnedChild index slot child)
      (decoded : List.Forall₂ (IndexedValue input index) children items) :
      IndexedValue input index slot (.array items)
  | object (read : readNode index slot = ok node) (kind : node.kind = .Object)
      (chain : MemberChain input index node.first children)
      (owned : ∀ child ∈ children, OwnedChild index slot child.1)
      (names : members.map Prod.fst = children.map Prod.snd)
      (decoded : List.Forall₂ (IndexedValue input index) (children.map Prod.fst) (members.map Prod.snd)) :
      IndexedValue input index slot (.object members)

private theorem relate_list {α β : Type} {rel : α → β → Prop} {items : List α}
    (total : ∀ item ∈ items, ∃ value, rel item value) : ∃ values, List.Forall₂ rel items values := by
  induction items with
  | nil => exact ⟨[], .nil⟩
  | cons head tail ih =>
    obtain ⟨value, parsed⟩ := total head (by simp)
    obtain ⟨values, later⟩ := ih (fun item listed => total item (List.mem_cons_of_mem _ listed))
    exact ⟨value :: values, .cons parsed later⟩

private theorem relate_named_list {α β κ : Type} {rel : α → β → Prop} {items : List (α × κ)}
    (total : ∀ item ∈ items, ∃ value, rel item.1 value) : ∃ values : List (κ × β),
    values.map Prod.fst = items.map Prod.snd ∧ List.Forall₂ rel (items.map Prod.fst) (values.map Prod.snd) := by
  induction items with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons head tail ih =>
    obtain ⟨value, parsed⟩ := total head (by simp)
    obtain ⟨values, names, later⟩ := ih (fun item listed => total item (List.mem_cons_of_mem _ listed))
    exact ⟨(head.2, value) :: values, by simp [names], .cons parsed later⟩

private theorem paired_lists_equal {α β : Type} {left right : List (α × β)}
    (keys : left.map Prod.fst = right.map Prod.fst) (values : left.map Prod.snd = right.map Prod.snd) :
    left = right := by
  induction left generalizing right with
  | nil => simpa using keys
  | cons head tail ih =>
    cases right with
    | nil => simp at keys
    | cons other rest =>
      simp only [List.map_cons, List.cons.injEq] at keys values
      rw [Prod.ext keys.1 values.1, ih keys.2 values.2]

private theorem related_list_unique {α β : Type} {rel : α → β → Prop} {items : List α}
    {left right : List β} (first : List.Forall₂ rel items left) (second : List.Forall₂ rel items right)
    (unique : ∀ item ∈ items, ∀ a b, rel item a → rel item b → a = b) : left = right := by
  induction first generalizing right with
  | nil => cases second; rfl
  | cons atHead atTail ih =>
    cases second with
    | cons otherHead otherTail =>
      rw [unique _ (by simp) _ _ atHead otherHead,
        ih otherTail (fun item listed => unique item (List.mem_cons_of_mem _ listed))]

theorem IndexedValue.exists_of_origins {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (members : IndexMembers input index limits.object_members_max.val) (origins : IndexOrigins input index limits mode)
    (slot : Usize) (occupied : slot.val < index.len.val) (read : readNode index slot = ok node) :
    ∃ value, IndexedValue input index slot value := by
  induction rank : index.len.val - slot.val using Nat.strong_induction_on generalizing slot node with
  | h remaining ih =>
    have shape := (members.2 slot node occupied read).2.2
    by_cases object : node.kind = .Object
    · simp only [ContainerMembers, object] at shape
      obtain ⟨children, known, _⟩ := shape
      have existsMembers : ∃ values : List (List Char × Value), values.map Prod.fst = children.map Prod.snd ∧
          List.Forall₂ (IndexedValue input index) (children.map Prod.fst) (values.map Prod.snd) := by
        apply relate_named_list
        intro child present
        obtain ⟨oi⟩ := (known.owned child present).info
        have smaller : index.len.val - child.1.val < remaining := by
          have := oi.after_owner; have := oi.occupied; omega
        exact ih _ smaller child.1 oi.occupied oi.read rfl
      obtain ⟨values, names, decoded⟩ := existsMembers
      exact ⟨.object values, .object read object known.chain known.owned names decoded⟩
    by_cases array : node.kind = .Array
    · simp only [ContainerMembers, array] at shape
      obtain ⟨shape⟩ := shape
      have existsItems : ∃ values, List.Forall₂ (IndexedValue input index) shape.slots values := by
        apply relate_list
        intro child present
        obtain ⟨oi⟩ := (shape.owned child present).info
        have smaller : index.len.val - child.val < remaining := by
          have := oi.after_owner; have := oi.occupied; omega
        exact ih _ smaller child oi.occupied oi.read rfl
      obtain ⟨values, decoded⟩ := existsItems
      exact ⟨.array values, .array read array shape.chain shape.owned decoded⟩
    · obtain ⟨value, meaning⟩ := (origins slot node occupied read).1.scalar_meaning object array
      exact ⟨value, .scalar read meaning⟩

theorem IndexedValue.unique {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {slot : Usize} (left : IndexedValue input index slot value) (right : IndexedValue input index slot other) :
    value = other := by
  induction rank : index.len.val - slot.val using Nat.strong_induction_on generalizing slot value other with
  | h remaining ih =>
    cases left with
    | scalar read scalar =>
      cases right with
      | scalar found otherScalar => exact scalar.unique (ok_injective (found.symm.trans read) ▸ otherScalar)
      | array found kind _ _ _ => exact (scalar.noncontainer.2 (ok_injective (found.symm.trans read) ▸ kind)).elim
      | object found kind _ _ _ _ => exact (scalar.noncontainer.1 (ok_injective (found.symm.trans read) ▸ kind)).elim
    | array read kind chain owned decoded =>
      cases right with
      | scalar found scalar => exact (scalar.noncontainer.2 (ok_injective (read.symm.trans found) ▸ kind)).elim
      | object found otherKind _ _ _ _ =>
        have same := ok_injective (found.symm.trans read)
        have impossible : Kind.Array = Kind.Object := kind.symm.trans (same ▸ otherKind)
        cases impossible
      | array found _ otherChain _ otherDecoded =>
        have same := ok_injective (found.symm.trans read)
        subst_vars
        have slots := chain.unique otherChain
        subst_vars
        congr 1
        apply related_list_unique decoded otherDecoded
        intro child member a b pa pb
        have after := (owned child member).after_owner
        have within := (owned child member).occupied
        exact ih _ (by omega) pa pb rfl
    | object read kind chain owned names decoded =>
      cases right with
      | scalar found scalar => exact (scalar.noncontainer.1 (ok_injective (read.symm.trans found) ▸ kind)).elim
      | array found otherKind _ _ _ =>
        have same := ok_injective (found.symm.trans read)
        have impossible : Kind.Object = Kind.Array := kind.symm.trans (same ▸ otherKind)
        cases impossible
      | object found _ otherChain _ otherNames otherDecoded =>
        have same := ok_injective (found.symm.trans read)
        subst_vars
        have slots := chain.unique otherChain
        subst_vars
        congr 1
        apply paired_lists_equal (names.trans otherNames.symm)
        apply related_list_unique decoded otherDecoded
        intro child member a b pa pb
        obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
        have after := (owned entry listed).after_owner
        have within := (owned entry listed).occupied
        exact ih _ (by omega) pa pb rfl

/-- Each successful Rust decode determines exactly one semantic tree over
its returned index, with exact decimals and decoded scalar names. -/
theorem decoded_value_unique {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ value, IndexedValue input document.index 0#usize value ∧
      ∀ other, IndexedValue input document.index 0#usize other → value = other := by
  have members := document_members decoded
  have origins := document_opening_origins decoded
  have occupied : (0#usize).val < document.index.len.val := (document_node_bound decoded).1
  obtain ⟨_, read⟩ := node_room (index := document.index) (occupied.trans_le members.1)
  obtain ⟨value, meaning⟩ := IndexedValue.exists_of_origins members origins 0#usize occupied read
  exact ⟨value, meaning, fun _ other => meaning.unique other⟩

theorem canonical_decoded_value_unique {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ value, IndexedValue input document.index 0#usize value ∧
      ∀ other, IndexedValue input document.index 0#usize other → value = other :=
  decoded_value_unique ((decode_canonical_eq_decode_with capacity input limits).symm.trans decoded)

/-- Two successful interpretations of the same canonical input under the
same configuration agree on the entire returned semantic value. -/
theorem canonical_decoder_unambiguous {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {first second : fictionet_proto_json.Document capacity}
    (left : decode_canonical capacity input limits = ok (.Ok first))
    (right : decode_canonical capacity input limits = ok (.Ok second))
    (leftValue : IndexedValue input first.index 0#usize value)
    (rightValue : IndexedValue input second.index 0#usize other) : value = other := by
  have same := core.result.Result.Ok.inj (ok_injective (left.symm.trans right))
  subst second
  exact leftValue.unique rightValue

/-- A complete scalar read produces its exact indexed value through the
public decoder. Only one slot is used, in either parser mode. -/
theorem decode_scalar_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {start : Usize} {node : Node}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (leading : parse.skip input 0#usize mode = ok (.Ok start))
    (parsed : parse.value input start 0#usize limits mode = ok (.Ok node))
    (trailing : parse.skip input node.span.end mode = ok (.Ok (Slice.len input)))
    (meaning : ScalarMeaning input node value) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_with capacity input limits mode = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize value := by
  obtain ⟨pRoom⟩ := push_room (emptyIndex capacity) node nodeRoom
  have reservation : parse.Index.push (emptyIndex capacity) node = ok (.Ok 0#usize, pRoom.next) := pRoom.pushed
  have pr := push_reads reservation
  obtain ⟨noObject, noArray⟩ := meaning.noncontainer
  have parent := (value_empty_member_links parsed).parent
  let terminal : parse.Cursor := parse.Cursor.mk NO_NODE node.span.end 0#usize .After
  have enters : parse.enter 0#usize node 0#usize = ok terminal := by
    rw [enter_eq_enter_parts, enter_parts_scalar_eq noObject noArray, parent]
  have fin : parse.finish input pRoom.next terminal.position mode = ok (.Ok pRoom.next) :=
    (finish_ok_iff input pRoom.next pRoom.next terminal.position mode).mpr ⟨rfl, trailing⟩
  have loopTrace : DecodeLoopTrace input limits mode pRoom.next terminal (.Ok pRoom.next) :=
    .done rfl fin
  have completed : parse.decode capacity input limits mode = ok (.Ok pRoom.next) :=
    decode_eq_of_root_trace inputRoom leading parsed reservation enters loopTrace
  refine ⟨Document.mk input pRoom.next limits, ?_, by simpa [emptyIndex] using pr.len_val,
    .scalar pr.read_new meaning⟩
  exact (decode_with_ok_iff capacity input limits mode (Document.mk input pRoom.next limits)).mpr
    ⟨pRoom.next, completed, rfl⟩

end JsonProtoSpec.Runtime
