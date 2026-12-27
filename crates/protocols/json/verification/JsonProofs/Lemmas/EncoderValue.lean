module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.EncoderParsedOpening
public import JsonProofs.Lemmas.OrderedRender
import all JsonProofs.Lemmas.EncoderParsedOpening
import all JsonProofs.Lemmas.Interface

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private def utf8 (text : List Char) : List UInt8 := text.flatMap String.utf8EncodeChar

private def octets (bytes : List U8) : List UInt8 := bytes.map (fun byte => UInt8.ofNat byte.val)

private theorem utf8_append (a b : List Char) : utf8 (a ++ b) = utf8 a ++ utf8 b := List.flatMap_append

private theorem octets_append (a b : List U8) : octets (a ++ b) = octets a ++ octets b := List.map_append

/-- A fragment covers one node and its descendants, ending before the
separator and the next sibling. -/
private inductive Fragment {capacity : Usize} (index : parse.Index capacity) (opening : Node → List U8)
    (slot : Usize) (text : List Char) : Prop where
  | mk (node : Node) (inner : List U8) (children : List Usize)
      (read : readNode index slot = ok node)
      (tree : EncoderForest index opening node.first slot inner children)
      (rendered : octets (opening node ++ inner ++ closeBytes node.kind) = utf8 text) :
      Fragment index opening slot text

private theorem forest_of_fragments {capacity : Usize} {index : parse.Index capacity} {opening : Node → List U8}
    {owner first : Usize} (chain : SiblingChain index first slots) (owned : ∀ child ∈ slots, OwnedChild index owner child)
    (fragments : List.Forall₂ (Fragment index opening) slots texts) :
    ∃ payload visited, EncoderForest index opening first owner payload visited ∧
      octets payload = utf8 (List.intercalate [','] texts) := by
  induction chain generalizing texts with
  | empty => cases fragments; exact ⟨[], [], .empty _, rfl⟩
  | @child slot node slots present lookup tail ih =>
    cases fragments with
    | cons fragment rest =>
      rename_i text texts
      obtain ⟨oi⟩ := (owned slot (by simp)).info
      have same := ok_injective (oi.read.symm.trans lookup)
      have ownerLink : node.parent = owner := (congrArg Node.parent same.symm).trans oi.parent
      cases fragment with
      | mk row inner children read tree rendered =>
        have sameRow := ok_injective (read.symm.trans lookup)
        subst row
        obtain ⟨later, siblings, forest, remainder⟩ := ih (fun child found =>
          owned child (List.mem_cons_of_mem _ found)) rest
        refine ⟨_, _, .cons present lookup ownerLink tree forest, ?_⟩
        rw [octets_append, octets_append, rendered, remainder]
        cases texts with
        | nil =>
          cases rest
          have terminal : node.next = NO_NODE := tail.first_eq
          simp [terminal, utf8, octets]
        | cons next texts =>
          have another : node.next ≠ NO_NODE := by
            cases slots with
            | nil => cases rest
            | cons child others =>
              have starts : node.next = child := tail.first_eq
              exact starts ▸ slot_not_sentinel_of_lt (owned child (by simp)).occupied
          rw [ite_eq_right another, List.intercalate_cons_cons, utf8_append, utf8_append]
          rfl

private theorem align_items {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {rel : Usize → List Char → Prop}
    (matched : List.Forall₂ (IndexedValue input index) slots items)
    (fragment : ∀ slot ∈ slots, ∀ item, IndexedValue input index slot item → rel slot (renderValue item)) :
    List.Forall₂ rel slots (items.map renderValue) := by
  induction matched with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (fragment _ (by simp) _ head) (ih (fun slot inside => fragment slot (List.mem_cons_of_mem _ inside)))

private theorem align_members {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {rel : Usize → List Char → Prop} {entries : List (Usize × List Char)} {members : List (List Char × Value)}
    (labels : members.map Prod.fst = entries.map Prod.snd)
    (matched : List.Forall₂ (IndexedValue input index) (entries.map Prod.fst) (members.map Prod.snd))
    (fragment : ∀ entry ∈ entries, ∀ value, IndexedValue input index entry.1 value →
      rel entry.1 (renderMember (entry.2, value))) :
    List.Forall₂ rel (entries.map Prod.fst) (members.map renderMember) := by
  induction entries generalizing members with
  | nil =>
    have empty : members = [] := by simpa using labels
    subst members
    exact .nil
  | cons entry tail ih =>
    cases members with
    | nil => simp at labels
    | cons member remaining =>
      obtain ⟨key, value⟩ := member
      simp only [List.map_cons, List.cons.injEq] at labels
      cases matched with
      | cons head remainder =>
        have first := fragment entry (by simp) value head
        have beyond := ih labels.2 remainder (fun entry inside =>
          fragment entry (List.mem_cons_of_mem _ inside))
        rw [labels.1]
        exact .cons first beyond

private theorem chosen_name {input : Slice U8} {node : Node} {opening : OpeningDescription}
    (one : NodeOpening input node opening.label opening.value opening.bytes)
    (named : node.name.start ≠ node.name.end) (advance : node.name.start + 1#usize = ok first)
    (decoded : NameScalars input first key) : opening.label = some key := by
  cases selected : opening.label with
  | none => exact (named (one.nameless.mp selected).symm).elim
  | some actual =>
    obtain ⟨another, step, other⟩ := one.decodedName actual selected
    have same := ok_injective (step.symm.trans advance)
    subst another
    rw [other.unique decoded]

private theorem render_array_open (opening : ValueOpening) (kind : opening.kind = .Array) :
    opening.render = ['['] := by
  cases opening <;> simp [ValueOpening.kind] at kind
  case array => rfl
  case boolean boolean => cases boolean <;> cases kind

private theorem render_object_open (opening : ValueOpening) (kind : opening.kind = .Object) :
    opening.render = ['{'] := by
  cases opening <;> simp [ValueOpening.kind] at kind
  case object => rfl
  case boolean boolean => cases boolean <;> cases kind

private theorem render_indexed_fragment {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (members : IndexMembers input index limits.object_members_max.val) (origins : IndexOrigins input index limits mode)
    (opening : Node → OpeningDescription)
    (checked : ∀ slot node, slot.val < index.len.val → readNode index slot = ok node →
      NodeOpening input node (opening node).label (opening node).value (opening node).bytes)
    {slot : Usize} {node : Node} (used : slot.val < index.len.val) (read : readNode index slot = ok node)
    (meaning : IndexedValue input index slot value) :
    Fragment index (fun row => (opening row).bytes) slot
      (renderMemberPrefix (opening node).label ++ renderValue value) := by
  induction rank : index.len.val - slot.val using Nat.strong_induction_on generalizing slot node value with
  | h remaining ih =>
    have localOpening := checked slot node used read
    cases meaning with
    | scalar found atom =>
      have same := ok_injective (found.symm.trans read)
      have atom : ScalarMeaning input node value := same ▸ atom
      have ⟨noObject, noArray⟩ := atom.noncontainer
      have childless := (origins slot node used read).1.childless noObject noArray
      have closed : closeBytes node.kind = [] := by
        cases kind : node.kind <;> simp_all [closeBytes]
      refine .mk node [] [] read (childless ▸ .empty _) ?_
      simpa [closed, octets, utf8] using localOpening.scalar_rendered atom
    | array found kind chain owned decoded =>
      have same := ok_injective (found.symm.trans read)
      have kind : node.kind = .Array := same ▸ kind
      have chain : SiblingChain index node.first _ := same ▸ chain
      have rendered := align_items (rel := Fragment index (fun row => (opening row).bytes)) decoded (by
        intro child contained item childMeaning
        obtain ⟨oi⟩ := (owned child contained).info
        have smaller : index.len.val - child.val < remaining := by
          have := oi.after_owner; have := oi.occupied; omega
        have fragment := ih _ smaller oi.occupied oi.read childMeaning rfl
        have placement := (origins child oi.node oi.occupied oi.read).2
        have notObject : node.kind ≠ .Object := by simp [kind]
        have naming := placement.child node (oi.parent.symm ▸ read)
        have empty : oi.node.name.start = oi.node.name.end := Classical.not_not.mp (notObject ∘ naming.mp)
        have label := (checked child oi.node oi.occupied oi.read).nameless.mpr empty.symm
        simpa [label, renderMemberPrefix] using fragment)
      obtain ⟨inner, opened, forest, bytes⟩ := forest_of_fragments chain owned rendered
      refine .mk node inner opened read forest ?_
      have openByte := render_array_open (opening node).value (localOpening.kind.trans kind)
      have head : octets (opening node).bytes = utf8 (renderMemberPrefix (opening node).label ++ (opening node).value.render) :=
        localOpening.rendered
      rw [octets_append, octets_append, head, bytes, kind, openByte, render_array_ordered]
      simp only [utf8, List.flatMap_append, List.append_assoc, closeBytes]
      rfl

    | object found kind chain owned labels decoded =>
      rename_i stored entries values
      have same := ok_injective (found.symm.trans read)
      have kind : node.kind = .Object := same ▸ kind
      have chain : MemberChain input index node.first _ := same ▸ chain
      have rendered := align_members (rel := Fragment index (fun row => (opening row).bytes)) labels decoded (by
        intro entry member value childMeaning
        obtain ⟨oi⟩ := (owned entry member).info
        have smaller : index.len.val - entry.1.val < remaining := by
          have := oi.after_owner; have := oi.occupied; omega
        have fragment := ih _ smaller oi.occupied oi.read childMeaning rfl
        have placement := (origins entry.1 oi.node oi.occupied oi.read).2
        have named := (placement.child node (oi.parent.symm ▸ read)).mpr kind
        obtain ⟨ml⟩ := chain.lookup member
        have same := ok_injective (ml.read.symm.trans oi.read)
        have label := chosen_name (checked entry.1 oi.node oi.occupied oi.read) named (same ▸ ml.advance) ml.decoded
        simpa [label, renderMemberPrefix, renderMember, List.append_assoc] using fragment)
      obtain ⟨inner, opened, forest, bytes⟩ := forest_of_fragments chain.sibling_chain (by
        intro child contained
        obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp contained
        exact owned entry listed) rendered
      have model := (members.2 slot node used read).2.2
      simp only [ContainerMembers, kind] at model
      obtain ⟨_, object, _⟩ := model
      have order : (values.map Prod.fst).Pairwise NameBefore := by
        rw [labels, chain.unique object.chain]
        exact object.ordered
      refine .mk node inner opened read forest ?_
      have openByte := render_object_open (opening node).value (localOpening.kind.trans kind)
      have head : octets (opening node).bytes = utf8 (renderMemberPrefix (opening node).label ++ (opening node).value.render) :=
        localOpening.rendered
      rw [octets_append, octets_append, head, bytes, kind, openByte, render_object_ordered order]
      simp only [utf8, List.flatMap_append, List.append_assoc, closeBytes]
      rfl

private theorem EncoderWalk.payload_unique {capacity : Usize} {index : parse.Index capacity}
    {opening : Node → List U8} {slot : Usize} {phase : encode.Visit}
    (left : EncoderWalk index opening slot phase payload opened)
    (right : EncoderWalk index opening slot phase other others) : payload = other := by
  induction left generalizing other others with
  | done =>
    cases right with
    | done => rfl
    | enter present _ _ => exact (present rfl).elim
    | leave present _ _ => exact (present rfl).elim
  | enter present read _ ih =>
    cases right with
    | done => exact (present rfl).elim
    | enter _ found rest =>
      have same := ok_injective (read.symm.trans found)
      subst_vars
      rw [ih rest]
  | leave present read _ ih =>
    cases right with
    | done => exact (present rfl).elim
    | leave _ found rest =>
      have same := ok_injective (read.symm.trans found)
      subst_vars
      rw [ih rest]

/-- Canonically encoding an accepted document writes the independent
recursive renderer's exact bytes for its decoded semantic value. -/
theorem encode_indexed_value {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (meaning : IndexedValue input document.index 0#usize value) :
    ∃ payload, payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length → DocumentEmits document output payload := by
  have members := document_members decoded
  have origins := document_opening_origins decoded
  have occupied : (0#usize).val < document.index.len.val := (document_node_bound decoded).1
  obtain ⟨root, read⟩ := node_room (index := document.index) (occupied.trans_le members.1)
  obtain ⟨parentless, siblingless⟩ := members.root_links occupied read
  obtain ⟨oe⟩ := encode_decoded_document_openings decoded
  have rootOrigin := (origins 0#usize root occupied read).2
  have label := (oe.node_openings 0#usize root occupied read).nameless.mpr (rootOrigin.root parentless).symm
  cases render_indexed_fragment members origins oe.opening oe.node_openings occupied read meaning with
  | mk node inner children lookup descendants rendered =>
    have same := ok_injective (lookup.symm.trans read)
    subst node
    have rootPresent := slot_not_sentinel_of_lt occupied
    have forest : EncoderForest document.index (fun row => (oe.opening row).bytes) 0#usize NO_NODE
        ((oe.opening root).bytes ++ inner ++ closeBytes root.kind) (0#usize :: children) := by
      have finish : EncoderForest document.index (fun row => (oe.opening row).bytes) root.next NO_NODE [] [] := by
        rw [siblingless]
        exact .empty _
      simpa [siblingless] using EncoderForest.cons rootPresent read parentless descendants finish
    have samePayload := oe.walk.payload_unique forest.root_walk
    refine ⟨oe.payload, ?_, oe.emits⟩
    rw [samePayload]
    simpa [label, renderMemberPrefix, octets, utf8] using rendered

structure EncodedDecodedValue {capacity : Usize} (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity) (value : Value) (payload : List U8) : Prop where
  meaning : IndexedValue input document.index 0#usize value
  rendered : payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar
  emits : ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
    payload.length ≤ output.length → DocumentEmits document output payload

/-- The encoder for any successful public decode emits the canonical
rendering of the unique indexed value when the bytes fit. -/
theorem encode_decoded_value {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    ∃ value payload, EncodedDecodedValue input limits document value payload := by
  obtain ⟨value, meaning, _⟩ := decoded_value_unique decoded
  obtain ⟨payload, rendered, emitted⟩ := encode_indexed_value decoded meaning
  exact ⟨value, payload, { meaning := meaning, rendered := rendered, emits := emitted }⟩

end JsonProtoSpec.Runtime
