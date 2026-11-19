module

public import JoseJsonChainSplice
public import JoseJsonLexemes
public import JsonProtoSpec.MemberInvariant

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec (NameBefore NameScalars)
open JsonProtoSpec.Runtime (MemberChain index_lookup_value node_room push_reads lookup_set_same slot_not_sentinel_of_lt
  lastMemberSlot child_predecessor_split ordered_member_insertion)
open JoseJsonLexemes (ValidOrigins IndexWrites NameRead)

variable {capacity : Usize} {index after : parse.Index capacity}
  {source : Slice U8} {limits : Limits}

/-- Decoded names go with their original occupied node and source span. -/
def NamedAt (source : Slice U8) (index : parse.Index capacity)
    (member : Usize × List Char) : Prop :=
  ∃ node start, Array.index_usize index.nodes member.1 = ok node ∧
    node.name.start + 1#usize = ok start ∧ NameScalars source start member.2

private theorem names_on_chain {cursor members}
    (chain : MemberChain source index cursor members) :
    ∀ member ∈ members, NamedAt source index member := by
  induction chain with
  | empty => simp
  | child _ read opens key _ ih =>
    intro member present
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, _, read, opens, key⟩
    · exact ih member later

private theorem Chain.with_names {occupied parent cursor children members}
    (chain : Chain index occupied parent cursor children) (alignment : members.map Prod.fst = children)
    (names : ∀ member ∈ members, NamedAt source index member) :
    MemberChain source index cursor members := by
  induction chain generalizing members with
  | nil =>
    cases members with
    | nil => exact .empty
    | cons => simp at alignment
  | cons present _ _ read _ _ ih =>
    cases members with
    | nil => simp at alignment
    | cons head tail =>
      obtain ⟨readIndex, later⟩ := List.cons.inj alignment
      obtain ⟨stored, start, lookup, opens, key⟩ := names head (by simp)
      rw [readIndex] at lookup
      cases ok_injective (lookup.symm.trans read)
      obtain ⟨slot, text⟩ := head
      dsimp at readIndex
      subst slot
      exact .child present read opens key (ih later (fun m h => names m (List.mem_cons_of_mem _ h)))

/-- Objects follow decoded Unicode scalar order. Arrays retain the order
in which the parser reads their elements and occupies their slots. -/
def Ordered (source : Slice U8) (index : parse.Index capacity) (occupied : Usize) : Prop :=
  ∀ p parent children, p.val < occupied.val → Array.index_usize index.nodes p = ok parent →
    ParentChain index occupied p parent children →
    (parent.kind = .Object → ∃ members, members.map Prod.fst = children ∧
      MemberChain source index parent.first members ∧ (members.map Prod.snd).Pairwise NameBefore) ∧
    (parent.kind = .Array → children.Pairwise (fun earlier later => earlier.val < later.val))

private theorem lookup_occupied (index : parse.Index capacity) (i : Usize)
    (inside : i.val < index.len.val) (fits : index.len.val ≤ capacity.val) :
    ∃ node, Array.index_usize index.nodes i = ok node :=
  node_room (inside.trans_le fits)

private theorem lookup_from_list {i : Usize} {node : Node}
    (stored : index.nodes.val[i.val]? = some node) :
    Array.index_usize index.nodes i = ok node := by
  simp [Array.index_usize, Array.getElem?_Usize_eq, stored]

/-- A close or a reservation can preserve the fields used by all existing
chains while writing the remaining fields of an occupied node. -/
private structure ChainFields (before after : Node) : Prop where
  parent : after.parent = before.parent
  first : after.first = before.first
  next : after.next = before.next
  last : after.last = before.last
  members : after.members = before.members
  kind : after.kind = before.kind
  memberName : after.name = before.name

private theorem ChainFields.refl (node : Node) : ChainFields node node :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def KeepsNodes (index after : parse.Index capacity) : Prop :=
  ∀ i node, i.val < index.len.val → Array.index_usize index.nodes i = ok node →
    ∃ replacement, Array.index_usize after.nodes i = ok replacement ∧ ChainFields node replacement

private theorem parent_chain_transport {p : Usize} {parent replacement : Node} {children : List Usize}
    (chain : ParentChain index index.len p parent children) (fits : index.len.val ≤ capacity.val)
    (keeps : KeepsNodes index after) (fields : ChainFields parent replacement) :
    ParentChain after index.len p replacement children := by
  constructor
  · rw [fields.first]
    exact chain.chain.transport (fun i node _ inside read =>
      let ⟨next, stored, retained⟩ := keeps i node inside read
      ⟨next, inside, stored, retained.parent, retained.next⟩)
  · simpa only [fields.last] using chain.last
  · simpa only [fields.members] using chain.count
  · intro i actual inside read
    obtain ⟨before, oldRead⟩ := lookup_occupied index i inside fits
    obtain ⟨replacement, stored, same⟩ := keeps i before inside oldRead
    cases ok_injective (stored.symm.trans read)
    simpa only [same.parent] using chain.exactChildren i before inside oldRead

private theorem complete_transport (complete : Complete index index.len)
    (fits : index.len.val ≤ capacity.val) (keeps : KeepsNodes index after) :
    Complete after index.len := by
  intro p actual inside read
  obtain ⟨parent, oldRead⟩ := lookup_occupied index p inside fits
  obtain ⟨replacement, stored, fields⟩ := keeps p parent inside oldRead
  cases ok_injective (stored.symm.trans read)
  obtain ⟨children, chain⟩ := complete p parent inside oldRead
  exact ⟨children, parent_chain_transport chain fits keeps fields⟩

private theorem ordered_transport (complete : Complete index index.len)
    (ordered : Ordered source index index.len) (fits : index.len.val ≤ capacity.val)
    (keeps : KeepsNodes index after) :
    Ordered source after index.len := by
  intro p actual children inside read chain
  obtain ⟨parent, oldRead⟩ := lookup_occupied index p inside fits
  obtain ⟨replacement, saved, fields⟩ := keeps p parent inside oldRead
  cases ok_injective (saved.symm.trans read)
  obtain ⟨oldChildren, oldChain⟩ := complete p parent inside oldRead
  have same := (parent_chain_transport oldChain fits keeps fields).chain.unique chain.chain
  subst oldChildren
  have oldOrder := ordered p parent children inside oldRead oldChain
  constructor
  · intro object
    obtain ⟨members, alignment, named, sorted⟩ := oldOrder.1 (fields.kind.symm.trans object)
    refine ⟨members, alignment, chain.chain.with_names alignment ?_, sorted⟩
    intro entry present
    have inChain : entry.1 ∈ children := alignment ▸ List.mem_map_of_mem present
    obtain ⟨_, occupied, _⟩ := oldChain.chain.member inChain
    obtain ⟨node, start, loaded, reads, spelling⟩ := names_on_chain named entry present
    obtain ⟨now, retained, same⟩ := keeps entry.1 node occupied loaded
    exact ⟨now, start, retained, by simpa only [same.memberName] using reads, spelling⟩
  · exact fun array => oldOrder.2 (fields.kind.symm.trans array)

private theorem keeps_set_end {p : Usize} {node : Node} (ending : Usize)
    (read : Array.index_usize index.nodes p = ok node) :
    let updated := { node with span := { node.span with «end» := ending } }
    KeepsNodes index { index with nodes := index.nodes.set p updated } := by
  dsimp only
  intro i current _ loaded
  by_cases same : i = p
  · subst i
    cases ok_injective (loaded.symm.trans read)
    exact ⟨_, lookup_set_same read _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨current, JsonProtoSpec.Runtime.lookup_set_other loaded (Ne.symm same) _, .refl current⟩

private theorem keeps_push {node : Node} {slot : Usize}
    (pushed : parse.Index.push index node = ok (.Ok slot, after)) :
    KeepsNodes index after := by
  obtain ⟨_, _, _, _, preserved⟩ := push_reads pushed
  intro i current inside read
  exact ⟨current, preserved i current inside read, .refl current⟩

private theorem empty_parent_chain {occupied p : Usize} {parent : Node}
    (first : parent.first = NO_NODE) (last : parent.last = NO_NODE) (count : parent.members = 0#usize)
    (noChild : ∀ i node, i.val < occupied.val → Array.index_usize index.nodes i = ok node →
      node.parent ≠ p) :
    ParentChain index occupied p parent [] :=
  ⟨first.symm ▸ .nil, last, by simp [count], fun i node inside read => by
    simp [noChild i node inside read]⟩

private theorem initial_chains {start : Usize} {node : Node} {slot : Usize}
    (read : parse.value source start 0#usize limits .Alternate = ok (.Ok node))
    (pushed : parse.Index.push ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩ node =
      ok (.Ok slot, index)) :
    Complete index index.len ∧ Ordered source index index.len := by
  obtain ⟨_, _, noParent, first, last, _, members⟩ := JoseJsonLexemes.value_initial read
  obtain ⟨slotZero, count, _, nodeAtZero, _⟩ := push_reads pushed
  have slotVal : slot.val = 0 := by simp [slotZero]
  change index.len.val = 0 + 1 at count
  have readOnly (i : Usize) (inside : i.val < index.len.val) : i = slot :=
    UScalar.eq_of_val_eq (by omega)
  constructor
  · intro p parent inside loaded
    have same := readOnly p inside
    subst p
    cases ok_injective (loaded.symm.trans nodeAtZero)
    refine ⟨[], empty_parent_chain first last members ?_⟩
    intro i child occupied found
    have same := readOnly i occupied
    subst i
    cases ok_injective (found.symm.trans nodeAtZero)
    exact noParent ▸ (slot_not_sentinel_of_lt inside).symm
  · intro p parent children inside loaded chain
    have same := readOnly p inside
    subst p
    cases ok_injective (loaded.symm.trans nodeAtZero)
    have empty : children = [] := chain.chain.unique (first.symm ▸ .nil)
    subst children
    exact ⟨fun _ => ⟨[], rfl, first.symm ▸ .empty, by simp⟩, fun _ => by simp⟩

private theorem no_early_child (valid : ValidOrigins source limits index)
    (fresh : index.len ≠ NO_NODE) {p : Usize} {node : Node}
    (inside : p.val < index.len.val) (read : Array.index_usize index.nodes p = ok node) :
    node.parent ≠ index.len := by
  have saved := index_lookup_value read
  by_cases root : p.val = 0
  · rw [(valid.root node (by omega) (by simpa only [root] using saved)).1]
    exact fresh.symm
  · have earlier := (valid.parent p.val node inside root saved).1
    intro same
    rw [same] at earlier
    omega

private theorem getLastD_map (members : List (Usize × List Char)) :
    (members.map Prod.fst).getLastD NO_NODE = (members.getLast?.map Prod.fst).getD NO_NODE := by
  rw [List.getLastD_eq_getLast?, List.getLast?_map]

private structure Insertion (source : Slice U8) (index : parse.Index capacity) (parent : Node)
    (children : List Usize) (previous slot : Usize) where
  before : List Usize
  remaining : List Usize
  split : children = before ++ remaining
  predecessor : previous = before.getLastD NO_NODE
  ordered : parent.kind = .Object →
    ∃ members : List (Usize × List Char), members.map Prod.fst = before ++ slot :: remaining ∧
      (members.map Prod.snd).Pairwise NameBefore ∧ ∀ entry ∈ members, NamedAt source index entry
  appends : parent.kind ≠ .Object → before = children ∧ remaining = []

private theorem non_object_predecessor {parent : Node} {memberName : Span}
    (object : parent.kind ≠ .Object) :
    parse.child_predecessor source index parent memberName .Alternate = ok (.Ok parent.last) := by
  rw [parse.child_predecessor.eq_def]
  split
  · rfl
  · cases kind : parent.kind <;> simp_all

private theorem select_insertion {parentIndex slot previous : Usize} {parent child : Node}
    {children : List Usize} (chain : ParentChain index slot parentIndex parent children)
    (objectOrder : parent.kind = .Object →
      ∃ members, members.map Prod.fst = children ∧ MemberChain source index parent.first members ∧
        (members.map Prod.snd).Pairwise NameBefore)
    (newChild : Array.index_usize index.nodes slot = ok child)
    (memberRead : NameRead source limits parent.kind child.name)
    (selected : parse.child_predecessor source index parent child.name .Alternate = ok (.Ok previous)) :
    Nonempty (Insertion source index parent children previous slot) := by
  by_cases object : parent.kind = .Object
  · obtain ⟨members, aligned, named, sorted⟩ := objectOrder object
    obtain ⟨first, key, opens, spelling, _⟩ := JoseJsonNames.parsed_name_spelling (memberRead.1 object)
    have last : parent.last = lastMemberSlot NO_NODE members := by
      rw [chain.last, ← aligned, getLastD_map]
      rfl
    obtain ⟨before, remaining, divided, previousAt, low, high, _⟩ :=
      child_predecessor_split object named last sorted opens spelling selected
    have inserted := ordered_member_insertion (slot := slot) (divided ▸ sorted) low high
    refine ⟨⟨before.map Prod.fst, remaining.map Prod.fst, ?_, ?_, ?_,
      fun notObject => (notObject object).elim⟩⟩
    · rw [← aligned, divided, List.map_append]
    · rw [getLastD_map]
      exact previousAt
    · intro _
      refine ⟨before ++ (slot, key) :: remaining, by simp, inserted, ?_⟩
      intro entry present
      simp only [List.mem_append, List.mem_cons] at present
      rcases present with preceding | rfl | following
      · exact names_on_chain named entry (divided ▸ List.mem_append_left _ preceding)
      · exact ⟨child, first, newChild, opens, spelling⟩
      · exact names_on_chain named entry (divided ▸ List.mem_append_right _ following)
  · have previousAt : previous = parent.last :=
      core.result.Result.Ok.inj (ok_injective (selected.symm.trans (non_object_predecessor object)))
    exact ⟨⟨children, [], by simp, previousAt.trans chain.last,
      fun impossible => (object impossible).elim, fun _ => ⟨rfl, rfl⟩⟩⟩

private theorem origin_after_link
    (shape : after.nodes.val.map JoseJsonLexemes.origin = index.nodes.val.map JoseJsonLexemes.origin)
    {p : Usize} {node : Node} (read : Array.index_usize index.nodes p = ok node) :
    ∃ next, Array.index_usize after.nodes p = ok next ∧
      JoseJsonLexemes.origin next = JoseJsonLexemes.origin node := by
  obtain ⟨next, saved, same⟩ := JoseJsonLexemes.unchanged_lookup shape (index_lookup_value read)
  exact ⟨next, lookup_from_list saved, same⟩

private theorem named_after_link
    (shape : after.nodes.val.map JoseJsonLexemes.origin = index.nodes.val.map JoseJsonLexemes.origin)
    {entry : Usize × List Char} (named : NamedAt source index entry) :
    NamedAt source after entry := by
  obtain ⟨node, start, read, opens, spelling⟩ := named
  obtain ⟨next, saved, same⟩ := origin_after_link shape read
  have nameEq : next.name = node.name := congrArg JoseJsonLexemes.NodeOrigin.name same
  exact ⟨next, start, saved, by simpa only [nameEq] using opens, spelling⟩

private theorem old_kind_after_link
    (shape : after.nodes.val.map JoseJsonLexemes.origin = index.nodes.val.map JoseJsonLexemes.origin)
    {p : Usize} {old new : Node} (read : Array.index_usize index.nodes p = ok old)
    (stored : Array.index_usize after.nodes p = ok new) : new.kind = old.kind := by
  obtain ⟨next, saved, same⟩ := origin_after_link shape read
  cases ok_injective (saved.symm.trans stored)
  exact congrArg JoseJsonLexemes.NodeOrigin.kind same

private theorem child_chains {cursor following : parse.Cursor} {position : Usize}
    (valid : ValidOrigins source limits index) (occupied : cursor.parent.val < index.len.val)
    (complete : Complete index index.len) (ordered : Ordered source index index.len)
    (added : parse.Index.child index source cursor position limits .Alternate = ok (.Ok following, after)) :
    Complete after after.len ∧ Ordered source after after.len := by
  obtain ⟨parent, start, memberName, node, slot, pending, previous, loaded, prefixRead,
    valueRead, push, selected, linked, _⟩ := JsonProtoSpec.Runtime.child_stages added
  obtain ⟨rfl, grows, fitsPending, childRead, preserved⟩ := push_reads push
  have keeps := keeps_push push
  have parentRead := preserved cursor.parent parent occupied loaded
  have completePending := complete_transport complete valid.fits keeps
  have orderedPending := ordered_transport complete ordered valid.fits keeps
  obtain ⟨children, chain⟩ := completePending cursor.parent parent occupied parentRead
  have parentOrder := orderedPending cursor.parent parent children occupied parentRead chain
  obtain ⟨plan⟩ := select_insertion chain parentOrder.1
    childRead (JoseJsonLexemes.child_name_read prefixRead) selected
  have fresh := slot_not_sentinel_of_lt (slot := index.len) (bound := pending.len) (by omega)
  have noOldChild : ∀ i old, i.val < index.len.val → Array.index_usize pending.nodes i = ok old →
      old.parent ≠ index.len := by
    intro i old inside found
    obtain ⟨before, read⟩ := lookup_occupied index i inside valid.fits
    obtain ⟨next, saved, fields⟩ := keeps i before inside read
    cases ok_injective (saved.symm.trans found)
    rw [fields.parent]
    exact no_early_child valid fresh inside read
  obtain ⟨_, _, _, first, last, _, count⟩ := JoseJsonLexemes.value_initial valueRead
  have spliced := link_preserves completePending occupied parentRead childRead rfl first last
    (by simp [count]) grows noOldChild (plan.split ▸ chain) (plan.predecessor ▸ linked)
  obtain ⟨completeAfter, ⟨updated, saved, target⟩, ⟨leaf, leafSaved, emptyLeaf⟩, otherChains⟩ := spliced
  have shape := JoseJsonLexemes.link_origins linked
  have countAfter := JsonProtoSpec.Runtime.link_preserves_length linked
  refine ⟨completeAfter, ?_⟩
  intro p current newChildren inside read newChain
  by_cases targetSlot : p = cursor.parent
  · subst p
    cases ok_injective (saved.symm.trans read)
    have childrenEq := newChain.chain.unique target.chain
    have kind := old_kind_after_link shape parentRead saved
    constructor
    · intro object
      obtain ⟨members, aligned, sorted, named⟩ := plan.ordered (kind.symm.trans object)
      have aligned := aligned.trans childrenEq.symm
      exact ⟨members, aligned,
        newChain.chain.with_names aligned (fun entry seen => named_after_link shape (named entry seen)),
        sorted⟩
    · intro array
      have oldArray := kind.symm.trans array
      obtain ⟨preceding, rest⟩ := plan.appends (by simp [oldArray])
      rw [childrenEq, preceding, rest]
      apply List.pairwise_append.mpr
      refine ⟨parentOrder.2 oldArray, by simp, ?_⟩
      intro earlier inChain later terminal
      have equal : later = index.len := List.mem_singleton.mp terminal
      subst later
      exact (chain.chain.member inChain).2.1
  by_cases newSlot : p = index.len
  · subst p
    cases ok_injective (leafSaved.symm.trans read)
    have empty := newChain.chain.unique emptyLeaf.chain
    subst newChildren
    exact ⟨fun _ => ⟨[], rfl, newChain.chain.with_names rfl (by simp), by simp⟩,
      fun _ => by simp⟩
  · have oldInside : p.val < index.len.val := by
      have different : p.val ≠ index.len.val := fun same => newSlot (UScalar.eq_of_val_eq same)
      rw [countAfter, grows] at inside
      omega
    obtain ⟨before, oldRead⟩ := lookup_occupied pending p (by omega) fitsPending
    obtain ⟨oldChildren, oldChain⟩ := completePending p before oldInside oldRead
    obtain ⟨now, currentRead, currentChain⟩ :=
      otherChains p before oldChildren targetSlot oldInside oldRead oldChain
    cases ok_injective (currentRead.symm.trans read)
    have same := newChain.chain.unique currentChain.chain
    subst newChildren
    have kind := old_kind_after_link shape oldRead currentRead
    have oldOrder := orderedPending p before oldChildren oldInside oldRead oldChain
    constructor
    · intro object
      obtain ⟨members, aligned, named, sorted⟩ := oldOrder.1 (kind.symm.trans object)
      exact ⟨members, aligned, newChain.chain.with_names aligned (fun entry seen =>
        named_after_link shape (names_on_chain named entry seen)), sorted⟩
    · exact fun array => oldOrder.2 (kind.symm.trans array)

theorem index_chains (history : IndexWrites source limits index) :
    index.len.val ≤ capacity.val ∧ Complete index index.len ∧ Ordered source index index.len := by
  induction history with
  | root read push =>
    exact ⟨(JoseJsonLexemes.append_result push).2.2.2, initial_chains read push⟩
  | close history _ stored closed ih =>
    obtain ⟨ending, rfl, _⟩ := JoseJsonLexemes.close_updates stored closed
    have keeps := keeps_set_end ending (lookup_from_list stored)
    have complete := complete_transport ih.2.1 ih.1 keeps
    have ordered := ordered_transport ih.2.1 ih.2.2 ih.1 keeps
    exact ⟨ih.1, complete, ordered⟩
  | child history valid occupied added ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, push, _, linked, _⟩ :=
      JsonProtoSpec.Runtime.child_stages added
    exact ⟨by rw [JsonProtoSpec.Runtime.link_preserves_length linked]; exact (JoseJsonLexemes.append_result push).2.2.2,
      child_chains valid occupied ih.2.1 ih.2.2 added⟩

/-- Every successful shared general-mode JSON decode gives a finite,
complete child chain for each occupied node. -/
theorem decoded_complete {document : Document capacity}
    (decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document)) :
    Complete document.index document.index.len :=
  (index_chains (JoseJsonLexemes.decoded_index_writes decoded)).2.1

/-- Each object's complete chain is strictly ordered by the decoded
member names, even when the input's member order differs. -/
theorem decoded_object_order {document : Document capacity} {p : Usize} {parent : Node}
    {children : List Usize}
    (decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document))
    (parentRead : Array.index_usize document.index.nodes p = ok parent)
    (occupied : p.val < document.index.len.val) (object : parent.kind = .Object)
    (chain : ParentChain document.index document.index.len p parent children) :
    ∃ members, members.map Prod.fst = children ∧ MemberChain source document.index parent.first members ∧
      (members.map Prod.snd).Pairwise NameBefore :=
  ((index_chains (JoseJsonLexemes.decoded_index_writes decoded)).2.2 _ _ _ occupied parentRead chain).1 object

/-- Array child slots are in parse order, including arrays nested in objects. -/
theorem decoded_array_order {document : Document capacity} {p : Usize} {parent : Node}
    {children : List Usize}
    (decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document))
    (parentRead : Array.index_usize document.index.nodes p = ok parent)
    (occupied : p.val < document.index.len.val) (array : parent.kind = .Array)
    (chain : ParentChain document.index document.index.len p parent children) :
    children.Pairwise (fun earlier later => earlier.val < later.val) :=
  ((index_chains (JoseJsonLexemes.decoded_index_writes decoded)).2.2 _ _ _ occupied parentRead chain).2 array

end JoseCodec.JsonChains
