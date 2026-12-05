module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.IndexFootprint
public import JsonProofs.Lemmas.ScalarRoundtrip
import all JsonProofs.Lemmas.Interface

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The profile reads its bounds from the translated parser configuration
and from the fixed capacity of the returned index. -/
def profileLimits (limits : fictionet_proto_json.Limits) (capacity : Usize) : JsonProtoSpec.Limits :=
  { inputBytesMax := limits.input_bytes_max.val
    depthMax := limits.depth_max.val
    objectMembersMax := limits.object_members_max.val
    stringBytesMax := limits.string_bytes_max.val
    valueNodesMax := capacity.val }

private theorem name_fits {capacity : Usize} {index : parse.Index capacity}
    {input : Slice U8} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {owner : Usize} {parent : Node} {names : List (Usize × List Char)}
    (origins : IndexOrigins input index limits mode)
    (parentRead : readNode index owner = ok parent) (object : parent.kind = .Object)
    (chain : MemberChain input index parent.first names)
    (owned : ∀ entry ∈ names, OwnedChild index owner entry.1)
    (entry : Usize × List Char) (listed : entry ∈ names) :
    FitsString (profileLimits limits capacity) entry.2 := by
  obtain ⟨slot, key⟩ := entry
  obtain ⟨ml⟩ := chain.lookup listed
  obtain ⟨oi⟩ := (owned (slot, key) listed).info
  have same := ok_injective (oi.read.symm.trans ml.read)
  have mlNode : ml.node = oi.node := same.symm
  obtain ⟨origin, placement⟩ := origins slot ml.node oi.occupied ml.read
  have isMember : ml.node.name.start ≠ ml.node.name.end :=
    (placement.child parent ((mlNode ▸ oi.parent).symm ▸ parentRead)).mpr object
  rcases origin.nameSpan with empty | ⟨_, nameRead⟩
  · exact (isMember empty).elim
  · obtain ⟨_, ⟨quoted⟩, _⟩ := (string_progress nameRead).2.2
    have sameStart := ok_injective (ml.advance.symm.trans quoted.advance)
    obtain ⟨chars, nameScalars, exactCodes, interoperable⟩ := quoted.body.name_scalars
    have sameName := ml.decoded.unique (sameStart ▸ nameScalars)
    subst chars
    exact ⟨(quoted.body.decoded_bytes exactCodes).le.trans quoted.fits, interoperable⟩

private theorem scalar_fits {capacity : Usize} {input : Slice U8} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (origin : OpeningOrigin input limits mode node)
    (meaning : ScalarMeaning input node value) (canonical : Bool) (depth : Nat) :
    Fits (profileLimits limits capacity) canonical depth value 1 := by
  cases value with
  | null => exact .null
  | boolean _ => exact .boolean
  | number _ => exact .number
  | string _ =>
    obtain ⟨interoperable, room⟩ := decoded_string_within origin meaning
    exact .string ⟨room, interoperable⟩
  | array _ => cases meaning
  | object _ => cases meaning

/-- Every returned object satisfies the configured member bound, has names
in canonical scalar order, and charges the configured decoded-byte budget
to each of its names, in either decoding mode. -/
theorem indexed_object_member_limits {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {slot : Usize} {members : List (List Char × Value)}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (occupied : slot.val < document.index.len.val)
    (indexed : IndexedValue input document.index slot (.object members)) :
    members.length ≤ limits.object_members_max.val ∧
      (members.map Prod.fst).Pairwise NameBefore ∧
      ∀ member ∈ members, FitsString (profileLimits limits capacity) member.1 := by
  cases indexed with
  | scalar _ meaning => cases meaning
  | object stored kind chain owned names _ =>
    have invariant := ((document_members decoded).2 slot _ occupied stored).2.2
    simp only [ContainerMembers, kind] at invariant
    obtain ⟨others, model, room⟩ := invariant
    have same := chain.unique model.chain
    subst others
    have size := congrArg List.length names
    simp only [List.length_map] at size
    refine ⟨size.trans_le room, names ▸ model.ordered, ?_⟩
    intro member listed
    have hasName : member.1 ∈ members.map Prod.fst := List.mem_map.mpr ⟨member, listed, rfl⟩
    rw [names] at hasName
    obtain ⟨entry, entryListed, equal⟩ := List.mem_map.mp hasName
    exact equal ▸ name_fits (document_opening_origins decoded) stored kind chain owned entry entryListed

/-- A translated scalar root fits the independent profile at its exact
one-node cost, including the scanner's decoded string length and scalar
interoperability requirements. -/
theorem indexed_scalar_root_within {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {node : Node}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (stored : readNode document.index 0#usize = ok node)
    (meaning : ScalarMeaning input node value) (canonical : Bool) :
    Within (profileLimits limits capacity) canonical value := by
  obtain ⟨occupied, bounded⟩ := document_node_bound decoded
  have origin := (document_opening_origins decoded 0#usize node occupied stored).1
  exact ⟨1, by change 1 ≤ capacity.val; omega, scalar_fits origin meaning canonical 0⟩

private theorem ParentPath.unique_depth {capacity : Usize} {index : parse.Index capacity}
    {slot : Usize} (left : ParentPath index slot depth) (right : ParentPath index slot other) :
    depth = other := by
  induction left generalizing other with
  | completed =>
    cases right with
    | completed => rfl
    | opened occupied _ _ _ => exact (slot_not_sentinel_of_lt occupied rfl).elim
  | opened occupied stored _ _ ih =>
    cases right with
    | completed => exact (slot_not_sentinel_of_lt occupied rfl).elim
    | opened _ loaded _ ancestors =>
      have same := ok_injective (stored.symm.trans loaded)
      cases same
      rw [ih ancestors]

private theorem fits_items_of_reads {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {slots : List Usize} {items : List Value} {limits : JsonProtoSpec.Limits}
    (reads : List.Forall₂ (IndexedValue input index) slots items)
    (distinct : slots.Nodup) (owned : ∀ slot ∈ slots, OwnedChild index owner slot)
    (build : ∀ slot ∈ slots, ∀ value, IndexedValue input index slot value →
      ∃ opened, SubtreeSlots index slot opened ∧ Fits limits canonical depth value opened.length) :
    ∃ opened, ForestSlots index slots opened ∧ FitsItems limits canonical depth items opened.length := by
  induction reads with
  | nil => exact ⟨[], ForestSlots.nil index, .nil⟩
  | @cons slot value slots items read reads ih =>
    obtain ⟨opened, head, fits⟩ := build slot (by simp) value read
    obtain ⟨rest, tail, fitRest⟩ := ih (List.nodup_cons.mp distinct).2
      (fun item listed => owned item (List.mem_cons_of_mem _ listed))
      (fun item listed => build item (List.mem_cons_of_mem _ listed))
    exact ⟨opened ++ rest, ForestSlots.cons distinct owned head tail,
      by simpa only [List.length_append] using FitsItems.cons fits fitRest⟩

private theorem fits_members_of_reads {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {slots : List Usize} {members : List (List Char × Value)} {limits : JsonProtoSpec.Limits}
    (reads : List.Forall₂ (IndexedValue input index) slots (members.map Prod.snd))
    (names : ∀ member ∈ members, FitsString limits member.1)
    (distinct : slots.Nodup) (owned : ∀ slot ∈ slots, OwnedChild index owner slot)
    (build : ∀ slot ∈ slots, ∀ value, IndexedValue input index slot value →
      ∃ opened, SubtreeSlots index slot opened ∧ Fits limits canonical depth value opened.length) :
    ∃ opened, ForestSlots index slots opened ∧ FitsMembers limits canonical depth members opened.length := by
  induction members generalizing slots with
  | nil =>
    cases reads
    exact ⟨[], ForestSlots.nil index, .nil⟩
  | cons member members ih =>
    obtain ⟨key, value⟩ := member
    cases reads with
    | @cons slot _ slots _ read reads =>
      obtain ⟨opened, head, fits⟩ := build slot (by simp) value read
      obtain ⟨rest, tail, fitRest⟩ := ih reads (fun entry listed => names entry (by simp [listed]))
        (List.nodup_cons.mp distinct).2
        (fun item listed => owned item (List.mem_cons_of_mem _ listed))
        (fun item listed => build item (List.mem_cons_of_mem _ listed))
      exact ⟨opened ++ rest, ForestSlots.cons distinct owned head tail,
        by simpa only [List.length_append] using FitsMembers.cons (names (key, value) (by simp)) fits fitRest⟩

private theorem indexed_slot_fits {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) (canonical : Bool)
    (slot : Usize) (depth : Nat) (node : Node)
    (occupied : slot.val < document.index.len.val)
    (stored : readNode document.index slot = ok node)
    (ancestors : ParentPath document.index node.parent depth)
    (indexed : IndexedValue input document.index slot value) :
    ∃ opened, SubtreeSlots document.index slot opened ∧
      Fits (profileLimits limits capacity) canonical depth value opened.length := by
  have origins := document_opening_origins decoded
  have depths := document_index_depth decoded
  induction remaining : document.index.len.val - slot.val using Nat.strong_induction_on
      generalizing slot depth node value with
  | h remaining ih =>
    subst remaining
    have descend (container : node.kind = .Object ∨ node.kind = .Array) (child : Usize) {value' : Value}
        (owned : OwnedChild document.index slot child) (meaning : IndexedValue input document.index child value') :
        ∃ opened, SubtreeSlots document.index child opened ∧
          Fits (profileLimits limits capacity) canonical (depth + 1) value' opened.length := by
      obtain ⟨oi⟩ := owned.info
      have parentPath : ParentPath document.index oi.node.parent (depth + 1) :=
        oi.parent.symm ▸ ParentPath.opened occupied stored container ancestors
      exact ih _ (by have := oi.after_owner; have := oi.occupied; omega) child (depth + 1) oi.node oi.occupied oi.read parentPath meaning rfl
    cases indexed with
    | scalar loaded meaning =>
      have same := ok_injective (loaded.symm.trans stored)
      cases same
      exact ⟨[slot], SubtreeSlots.leaf occupied, scalar_fits (origins _ _ occupied loaded).1 meaning canonical depth⟩
    | array loaded kind chain owned reads =>
      have same := ok_injective (loaded.symm.trans stored)
      cases same
      have container : node.kind = .Object ∨ node.kind = .Array := Or.inr kind
      obtain ⟨actualDepth, actualPath, room⟩ := depths _ _ occupied loaded container
      have equalDepth := actualPath.unique_depth ancestors
      obtain ⟨ac⟩ := document_array_children_ordered decoded occupied loaded kind
      have same := ac.chain.unique chain
      have ordered := same ▸ ac.ordered
      have distinct := ordered.imp (S := fun a b => a ≠ b) (fun before same => by cases same; exact Nat.lt_irrefl _ before)
      obtain ⟨opened, forest, fitsChildren⟩ := fits_items_of_reads reads distinct owned
        (fun child listed _ childRead => descend container child (owned child listed) childRead)
      exact ⟨slot :: opened, SubtreeSlots.tree occupied forest owned, .array (equalDepth ▸ room) fitsChildren⟩
    | object loaded kind chain owned names reads =>
      rename_i children members
      have same := ok_injective (loaded.symm.trans stored)
      cases same
      have container : node.kind = .Object ∨ node.kind = .Array := Or.inl kind
      obtain ⟨actualDepth, actualPath, room⟩ := depths _ _ occupied loaded container
      have equalDepth := actualPath.unique_depth ancestors
      obtain ⟨membersFit, order, namesFit⟩ :=
        indexed_object_member_limits decoded occupied (.object loaded kind chain owned names reads)
      have childOwned (child : Usize) (listed : child ∈ children.map Prod.fst) :
          OwnedChild document.index slot child := by
        obtain ⟨entry, entryListed, rfl⟩ := List.mem_map.mp listed
        exact owned entry entryListed
      obtain ⟨opened, forest, fitsChildren⟩ := fits_members_of_reads reads namesFit chain.distinct_slots childOwned
        (fun child listed _ childRead => descend container child (childOwned child listed) childRead)
      exact ⟨slot :: opened, SubtreeSlots.tree occupied forest childOwned,
        .object (equalDepth ▸ room) membersFit (ordered_names_distinct order)
        (fun _ => order) fitsChildren⟩

/-- Every returned indexed value satisfies the complete bounded profile.
Its grammar node count is backed by distinct occupied rows, and its
object names are in canonical scalar order in either decode mode. -/
theorem indexed_root_within {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (indexed : IndexedValue input document.index 0#usize value) (canonical : Bool) :
    Within (profileLimits limits capacity) canonical value := by
  obtain ⟨occupied, bound⟩ := document_node_bound decoded
  have present : (0#usize).val < document.index.len.val := occupied
  obtain ⟨node, stored⟩ := node_room (index := document.index) (present.trans_le bound)
  have parent := ((document_members decoded).root_links present stored).1
  obtain ⟨opened, footprint, fits⟩ :=
    indexed_slot_fits decoded canonical 0#usize 0 node present stored (parent ▸ .completed) indexed
  exact ⟨opened.length, footprint.length_le.trans bound, fits⟩

/-- The recursive profile rules hold at the root with the grammar's
node count. -/
theorem indexed_root_fits {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (indexed : IndexedValue input document.index 0#usize value) (canonical : Bool) :
    ∃ count, Fits (profileLimits limits capacity) canonical 0 value count := by
  obtain ⟨count, _, fits⟩ := indexed_root_within decoded indexed canonical
  exact ⟨count, fits⟩

end JsonProtoSpec.Runtime
