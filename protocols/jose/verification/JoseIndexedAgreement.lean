module

public import FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_member_loop
public import JoseAsciiAgreement
public import JoseBuffers
public import JoseProtoSpec

@[expose] public section

/-!
The indexed JOSE adapter reads the fixed array and sibling links of a JSON
snapshot. Applying these theorems directly to input bytes needs a refinement
of shared JSON `decode` and JOSE `indexed.object`. That refinement must identify
the occupied nodes, their complete sibling chains, and the in-bounds spans
and meanings of the original JSON tokens. The comparison theorems also need
the adapter's ASCII decoder to agree with JSON unescaping for ASCII queries.
-/

open JoseCodec (ok_of_spec)

open Aeneas Aeneas.Std Result

namespace JoseIndexedAgreement

open fictionet_proto_jose
open fictionet_proto_json (Node)

open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

/-- Lookup in the occupied prefix of the fixed node array. -/
def nodeAt {capacity : Usize} (doc : indexed.IndexedObject capacity) (index : Usize) :
    Option Node :=
  if index.val < doc.count.val then doc.nodes.val[index.val]? else none

theorem translated_node {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (index : Usize) :
    doc.node index = ok (nodeAt doc index) := by
  unfold indexed.IndexedObject.node nodeAt
  by_cases inside : index.val < doc.count.val
  · have arrayBound : index.val < capacity.val := Nat.lt_of_lt_of_le inside countFits
    simp [UScalar.le_equiv, Nat.not_le.mpr inside, inside, Array.index_usize,
      arrayBound]
  · simp [UScalar.le_equiv, Nat.le_of_not_gt inside, inside]

/-- The kinds consumed by the JOSE projection. -/
def joseKind : fictionet_proto_json.Kind → json.Kind
  | .String => .String
  | .Number => .Number
  | .Array => .Array
  | _ => .Other

theorem translated_kind {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (index : Usize) :
    kind doc index = ok ((nodeAt doc index).elim .Other (joseKind ∘ Node.kind)) := by
  unfold kind
  rw [translated_node doc countFits]
  cases nodeAt doc index with
  | none => simp
  | some node =>
    cases h : node.kind <;> simp [Node.impl.kind, h, joseKind]

theorem translated_span {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (index : Usize) :
    span doc index = ok ((nodeAt doc index).elim
      ⟨0#usize, 0#usize⟩ (fun node => ⟨node.span.start, node.span.end⟩)) := by
  unfold span
  rw [translated_node doc countFits]
  cases nodeAt doc index <;> simp [Node.impl.span]

/-- A complete enumeration of the sibling links beginning at a cursor. -/
inductive SiblingChain {capacity : Usize} (doc : indexed.IndexedObject capacity) :
    Option Usize → List (Usize × Node) → Prop where
  | nil : SiblingChain doc none []
  | cons {index node next tail}
      (head : nodeAt doc index = some node)
      (link : Node.next_sibling node = ok next)
      (rest : SiblingChain doc next tail) :
      SiblingChain doc (some index) ((index, node) :: tail)

def isString (node : Node) : Bool :=
  match node.kind with
  | .String => true
  | _ => false

/-- Loop entries through the first non-string or the final empty cursor. -/
def stringsChecks : List (Usize × Node) → Nat
  | [] => 1
  | (_, node) :: tail => if isString node then 1 + stringsChecks tail else 1

theorem translated_strings_loop {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) {cursor children}
    (chain : SiblingChain doc cursor children) :
    strings_loop cursor doc = ok (children.all (isString ∘ Prod.snd)) ∧
      stringsChecks children ≤ children.length + 1 := by
  induction chain with
  | nil => simp [strings_loop, stringsChecks]
  | @cons index node next tail head link rest ih =>
    rw [strings_loop, translated_node doc countFits, head]
    cases h : node.kind <;>
      simp [Node.impl.kind, h, link, ih.1, stringsChecks, isString]
    omega

theorem translated_strings {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (index : Usize) {node cursor children}
    (found : nodeAt doc index = some node) (first : Node.first_child node = ok cursor)
    (chain : SiblingChain doc cursor children) :
    strings doc index = ok (children.all (isString ∘ Prod.snd)) ∧
      stringsChecks children ≤ children.length + 1 := by
  obtain ⟨run, work⟩ := translated_strings_loop doc countFits chain
  exact ⟨by simp [strings, translated_node doc countFits, found, first, run], work⟩

/-- The original byte spelling between the quotes of a JSON string. -/
def quotedInterior (source : Slice U8) (span : fictionet_proto_json.Span) : List U8 :=
  source.val.slice (span.start.val + 1) (span.end.val - 1)

/-- Read an in-bounds quoted string without its delimiters. -/
theorem read_quoted_interior (source : Slice U8) (span : fictionet_proto_json.Span)
    (quoted : span.start.val + 2 ≤ span.end.val)
    (inSource : span.end.val ≤ source.val.length) :
    ∃ start finish interior,
      span.start + 1#usize = ok start ∧
      span.end - 1#usize = ok finish ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, finish⟩ source = ok interior ∧
      interior.val = quotedInterior source span := by
  obtain ⟨start, add, startVal⟩ := ok_of_spec
    (Usize.add_spec (x := span.start) (y := 1#usize) (by
      have := Slice.length_ineq source
      scalar_tac))
  obtain ⟨finish, sub, finishVal, _⟩ := ok_of_spec
    (Usize.sub_spec (x := span.end) (y := 1#usize) (by scalar_tac))
  change start.val = span.start.val + 1 at startVal
  change finish.val = span.end.val - 1 at finishVal
  obtain ⟨interior, read, view, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start, finish⟩ source
      (by change start ≤ finish; rw [UScalar.le_equiv]; omega)
      (by change finish.val ≤ source.val.length; omega))
  refine ⟨start, finish, interior, add, sub, read, ?_⟩
  simpa [quotedInterior, startVal, finishVal] using view

/-- The byte spans and comparisons needed to interpret an indexed member list.
The comparison premise applies to a single query, so an ASCII query can be
compared against an object that also contains non-ASCII names. -/
structure MemberNames (source query : Slice U8) (decoded : Node → List U8)
    (children : List (Usize × Node)) : Prop where
  spans : ∀ entry ∈ children,
    entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧
      entry.2.name.end.val ≤ source.val.length
  compares : ∀ entry ∈ children, ∀ interior : Slice U8,
    interior.val = quotedInterior source entry.2.name →
      indexed.ascii_eq interior query = ok (decide (decoded entry.2 = query.val))

theorem MemberNames.of_decoded {source query : Slice U8} {decoded : Node → List U8}
    {children : List (Usize × Node)} (ascii : JoseAsciiAgreement.IsAscii query.val)
    (spans : ∀ entry ∈ children,
      entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧
        entry.2.name.end.val ≤ source.val.length)
    (spellings : ∀ entry ∈ children,
      JoseAsciiAgreement.DecodedSpelling (quotedInterior source entry.2.name) (decoded entry.2)) :
    MemberNames source query decoded children := by
  refine ⟨spans, ?_⟩
  intro entry present interior view
  have spelled : JoseAsciiAgreement.DecodedSpelling interior.val (decoded entry.2) := by
    simpa only [view] using spellings entry present
  exact spelled.compares ascii

theorem translated_member_loop {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8)
    (decoded : Node → List U8) {cursor children}
    (chain : SiblingChain doc cursor children) (names : MemberNames source query decoded children) :
    member_loop cursor doc source query =
      ok ((children.find? fun entry => decide (decoded entry.2 = query.val)).map Prod.fst) := by
  induction chain with
  | nil => simp [member_loop]
  | @cons index node next tail head link rest ih =>
    have present : (index, node) ∈ (index, node) :: tail := by simp
    obtain ⟨quoted, inSource⟩ := names.spans _ present
    obtain ⟨start, finish, interior, add, sub, read, view⟩ :=
      read_quoted_interior source node.name quoted inSource
    have different : node.name.start ≠ node.name.end := by
      intro equal
      change node.name.start.val + 2 ≤ node.name.end.val at quoted
      rw [equal] at quoted
      omega
    have nameRun : Node.impl.name node = ok (some node.name) := by
      simp [Node.impl.name, different]
    have tailNames : MemberNames source query decoded tail :=
      ⟨fun entry mem => names.spans entry (List.mem_cons_of_mem _ mem),
       fun entry mem => names.compares entry (List.mem_cons_of_mem _ mem)⟩
    rw [member_loop, translated_node doc countFits, head]
    have compareRun := names.compares (index, node) present interior view
    by_cases equal : decoded node = query.val
    · simp [nameRun, add, sub, Slice.index_SliceIndexRangeUsizeSliceInst, read, compareRun, equal]
    · simp [nameRun, add, sub, Slice.index_SliceIndexRangeUsizeSliceInst, read, compareRun,
        equal, link, ih tailNames]

theorem translated_member {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8)
    (decoded : Node → List U8) {root cursor children}
    (found : nodeAt doc 0#usize = some root) (first : Node.first_child root = ok cursor)
    (chain : SiblingChain doc cursor children) (names : MemberNames source query decoded children) :
    member doc source query =
      ok ((children.find? fun entry => decide (decoded entry.2 = query.val)).map Prod.fst) := by
  simp [member, translated_node doc countFits, found, first,
    translated_member_loop doc countFits source query decoded chain names]

/-- The translated member search agrees with JOSE lookup on the projection
of the root's decoded names and indexed values. -/
theorem member_lookup {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8)
    (decoded : Node → List U8) (value : Usize → JoseProtoSpec.Value) {root cursor children}
    (found : nodeAt doc 0#usize = some root) (first : Node.first_child root = ok cursor)
    (chain : SiblingChain doc cursor children) (names : MemberNames source query decoded children) :
    ∃ handle, member doc source query = ok handle ∧
      handle.map value = JoseProtoSpec.lookup query.val
        (children.map fun entry => (decoded entry.2, value entry.1)) := by
  refine ⟨_, translated_member doc countFits source query decoded found first chain names, ?_⟩
  clear chain names
  induction children with
  | nil => rfl
  | cons entry tail ih =>
    by_cases equal : decoded entry.2 = query.val <;>
      simp [JoseProtoSpec.lookup, equal, ih]

theorem translated_string_eq {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8) (index : Usize)
    {node} (found : nodeAt doc index = some node) (kindString : node.kind = .String)
    (quoted : node.span.start.val + 2 ≤ node.span.end.val)
    (inSource : node.span.end.val ≤ source.val.length)
    (decoded : List U8)
    (compares : ∀ interior : Slice U8, interior.val = quotedInterior source node.span →
      indexed.ascii_eq interior query = ok (decide (decoded = query.val))) :
    string_eq doc source index query = ok (decide (decoded = query.val)) := by
  obtain ⟨start, finish, interior, add, sub, read, view⟩ :=
    read_quoted_interior source node.span quoted inSource
  simp [string_eq, translated_node doc countFits, found, Node.impl.kind, kindString,
    Node.impl.span, add, sub, Slice.index_SliceIndexRangeUsizeSliceInst, read,
    compares interior view]

/-- Copy a valid JSON string into the JWK workspace using its unescaped
ASCII bytes. The caller retains the part of the output beyond the text. -/
theorem translated_copy_string {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source : Slice U8) (index : Usize)
    {node} (found : nodeAt doc index = some node) (kindString : node.kind = .String)
    (quoted : node.span.start.val + 2 ≤ node.span.end.val)
    (inSource : node.span.end.val ≤ source.val.length) (text : List U8)
    (spelling : JoseAsciiAgreement.AsciiSpelling (quotedInterior source node.span) 0 text)
    (output : Slice U8) (room : text.length ≤ output.val.length) :
    ∃ ending result, copy_string doc source index output = ok (.Ok ending, result) ∧
      ending.val = text.length ∧ result.val = text ++ output.val.drop ending.val := by
  obtain ⟨start, finish, interior, add, sub, read, view⟩ :=
    read_quoted_interior source node.span quoted inSource
  obtain ⟨ending, result, copied, length, suffix⟩ :=
    JoseAsciiAgreement.translated_copy_ascii (input := interior) (by simpa [view] using spelling)
      output room
  refine ⟨ending, result, ?_, length, suffix⟩
  simp [copy_string, translated_node doc countFits, found, Node.impl.kind, kindString,
    Node.impl.span, add, sub, Slice.index_SliceIndexRangeUsizeSliceInst, read, copied]

end JoseIndexedAgreement
