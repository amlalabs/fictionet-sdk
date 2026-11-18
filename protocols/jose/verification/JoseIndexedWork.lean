module

public import JoseIndexedAgreement
public import JoseAsciiAgreement

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_jose
open fictionet_proto_json (Node)
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

namespace JoseIndexedAgreement

private theorem SiblingChain.unique {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {cursor lhs rhs} (left : SiblingChain doc cursor lhs) (right : SiblingChain doc cursor rhs) :
    lhs = rhs := by
  induction left generalizing rhs with
  | nil => cases right; rfl
  | @cons index node next tail head link rest ih =>
    cases right with
    | cons otherHead otherLink otherRest =>
      have sameNode := Option.some.inj (head.symm.trans otherHead)
      subst sameNode
      have sameNext := Result.ok_injective (link.symm.trans otherLink)
      subst sameNext
      rw [ih otherRest]

private theorem SiblingChain.suffix {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {cursor children} (chain : SiblingChain doc cursor children) {index : Usize}
    (present : index.val ∈ children.map (fun entry => entry.1.val)) :
    ∃ suffix, SiblingChain doc (some index) suffix ∧ suffix.length ≤ children.length := by
  induction chain with
  | nil => simp at present
  | @cons first node next tail head link rest ih =>
    simp only [List.map_cons, List.mem_cons] at present
    rcases present with same | later
    · have equal : index = first := UScalar.eq_of_val_eq same
      subst index
      exact ⟨_, .cons head link rest, le_rfl⟩
    · obtain ⟨suffix, suffixChain, bound⟩ := ih later
      exact ⟨suffix, suffixChain, by simp; omega⟩

/-- A complete sibling walk has no repeated node index. A repeated index
would have both the original remaining walk and a strictly shorter one. -/
theorem SiblingChain.nodup_indices {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {cursor children} (chain : SiblingChain doc cursor children) :
    (children.map (fun entry => entry.1.val)).Nodup := by
  induction chain with
  | nil => simp
  | @cons index node next tail head link rest ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro present
    obtain ⟨suffix, fromAgain, bound⟩ := rest.suffix present
    have same := (SiblingChain.cons head link rest).unique fromAgain
    rw [← same] at bound
    simp at bound

private theorem SiblingChain.indices_lt_count {capacity : Usize}
    {doc : indexed.IndexedObject capacity} {cursor children}
    (chain : SiblingChain doc cursor children) {index : Nat}
    (present : index ∈ children.map (fun entry => entry.1.val)) :
    index < doc.count.val := by
  induction chain with
  | nil => simp at present
  | @cons first node next tail head link rest ih =>
    simp only [List.map_cons, List.mem_cons] at present
    rcases present with same | later
    · subst index
      by_contra outside
      simp [nodeAt, outside] at head
    · exact ih later

/-- Every node reached by a complete sibling walk occupies a distinct slot. -/
theorem SiblingChain.length_le_count {capacity : Usize}
    {doc : indexed.IndexedObject capacity} {cursor children}
    (chain : SiblingChain doc cursor children) : children.length ≤ doc.count.val := by
  have subset : (children.map (fun entry => entry.1.val)).toFinset ⊆
      Finset.range doc.count.val := by
    intro index present
    exact Finset.mem_range.mpr (chain.indices_lt_count (List.mem_toFinset.mp present))
  simpa [List.toFinset_card_of_nodup chain.nodup_indices] using Finset.card_le_card subset

theorem SiblingChain.length_le_capacity {capacity : Usize}
    {doc : indexed.IndexedObject capacity} {cursor children}
    (chain : SiblingChain doc cursor children) (countFits : doc.count.val ≤ capacity.val) :
    children.length ≤ capacity.val :=
  chain.length_le_count.trans countFits

theorem translated_strings_loop_work {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) {cursor children}
    (chain : SiblingChain doc cursor children) :
    strings_loop cursor doc = ok (children.all (isString ∘ Prod.snd)) ∧
      stringsChecks children ≤ doc.count.val + 1 := by
  obtain ⟨run, work⟩ := translated_strings_loop doc countFits chain
  exact ⟨run, work.trans (Nat.add_le_add_right chain.length_le_count 1)⟩

/-- Entries into the translated comparator, stopping at the first failed
comparison or the end of either slice. -/
inductive AsciiChecks (input query : Slice U8) : Usize → Usize → Nat → Prop where
  | endOfInput {cursor pos} (done : input.len ≤ cursor) : AsciiChecks input query cursor pos 1
  | endOfQuery {cursor} (more : cursor < input.len) : AsciiChecks input query cursor query.len 1
  | rejected {cursor pos} (more : cursor < input.len) (room : pos < query.len)
      (read : indexed.ascii_byte input cursor = ok (.Err Error.Json)) :
      AsciiChecks input query cursor pos 1
  | mismatch {cursor pos next octet expected} (more : cursor < input.len) (room : pos < query.len)
      (read : indexed.ascii_byte input cursor = ok (.Ok (next, octet)))
      (load : query.index_usize pos = ok expected) (different : octet ≠ expected) :
      AsciiChecks input query cursor pos 1
  | equal {cursor pos next octet posNext checks} (more : cursor < input.len) (room : pos < query.len)
      (read : indexed.ascii_byte input cursor = ok (.Ok (next, octet)))
      (load : query.index_usize pos = ok octet) (advance : pos + 1#usize = ok posNext)
      (rest : AsciiChecks input query next posNext checks) :
      AsciiChecks input query cursor pos (checks + 1)

private theorem spelling_checks {input query : Slice U8} {cursor decoded limit}
    (spelling : JoseAsciiAgreement.Spelling input cursor decoded limit)
    (pos : Usize) (posFits : pos.val ≤ query.val.length) :
    ∃ checks, AsciiChecks input query cursor pos checks ∧ checks ≤ limit := by
  induction spelling generalizing pos with
  | @endOfInput cursor done =>
    exact ⟨1, .endOfInput (by scalar_tac), le_rfl⟩
  | @rejected cursor room read =>
    have more : cursor < input.len := by scalar_tac
    by_cases full : pos = query.len
    · subst pos
      exact ⟨1, .endOfQuery more, le_rfl⟩
    · exact ⟨1, .rejected more (lt_of_le_of_ne (by scalar_tac) full) read, le_rfl⟩
  | @byte cursor next octet tail limit forward fits read rest ih =>
    have more : cursor < input.len := by scalar_tac
    by_cases full : pos = query.len
    · subst pos
      exact ⟨1, .endOfQuery more, by omega⟩
    · have room : pos < query.len := lt_of_le_of_ne (by scalar_tac) full
      have remaining : pos.val < query.val.length := by scalar_tac
      have load : query.index_usize pos = ok query.val[pos.val] := by
        rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem remaining]
      by_cases equal : octet = query.val[pos.val]
      · obtain ⟨posNext, advance, posVal⟩ := JoseCodec.ok_of_spec
          (Usize.add_spec (x := pos) (y := 1#usize) (by
            have := Slice.length_ineq query
            scalar_tac))
        obtain ⟨checks, run, bound⟩ := ih posNext (by scalar_tac)
        rw [← equal] at load
        exact ⟨checks + 1, .equal more room read load advance run, by omega⟩
      · exact ⟨1, .mismatch more room read load equal, by omega⟩

/-- One entry per visited member, plus the comparator entries for each name
that is tested. The terminal empty cursor accounts for one entry. -/
inductive MemberChecks {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source query : Slice U8) : Option Usize → Option Usize → Nat → Prop where
  | endOfChain : MemberChecks doc source query none none 1
  | found {index node start finish interior checks}
      (head : nodeAt doc index = some node) (nameRun : Node.impl.name node = ok (some node.name))
      (add : node.name.start + 1#usize = ok start) (sub : node.name.end - 1#usize = ok finish)
      (read : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, finish⟩ source = ok interior)
      (test : indexed.ascii_eq interior query = ok true)
      (compare : AsciiChecks interior query 0#usize 0#usize checks) :
      MemberChecks doc source query (some index) (some index) (1 + checks)
  | next {index node next start finish interior compared result remaining}
      (head : nodeAt doc index = some node) (nameRun : Node.impl.name node = ok (some node.name))
      (add : node.name.start + 1#usize = ok start) (sub : node.name.end - 1#usize = ok finish)
      (read : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, finish⟩ source = ok interior)
      (test : indexed.ascii_eq interior query = ok false)
      (compare : AsciiChecks interior query 0#usize 0#usize compared)
      (link : Node.next_sibling node = ok next)
      (rest : MemberChecks doc source query next result remaining) :
      MemberChecks doc source query (some index) result (1 + compared + remaining)

theorem MemberChecks.realizes {capacity : Usize} {doc : indexed.IndexedObject capacity}
    (countFits : doc.count.val ≤ capacity.val) {source query cursor result checks}
    (run : MemberChecks doc source query cursor result checks) :
    member_loop cursor doc source query = ok result := by
  induction run with
  | endOfChain => simp [member_loop]
  | found head nameRun add sub read test _ =>
    rw [member_loop, translated_node doc countFits, head]
    simp [nameRun, add, sub, Slice.index_SliceIndexRangeUsizeSliceInst, read, test]
  | next head nameRun add sub read test _ link _ ih =>
    rw [member_loop, translated_node doc countFits, head]
    simp [nameRun, add, sub, Slice.index_SliceIndexRangeUsizeSliceInst, read, test, link, ih]

private def nameWidth (entry : Usize × Node) : Nat :=
  entry.2.name.end.val - entry.2.name.start.val

/-- Every name has an in-bounds quoted interior and a complete comparison
spelling. The spelling can end with a rejected non-ASCII scalar. -/
structure MemberSpellings (source : Slice U8) (children : List (Usize × Node)) : Prop where
  spans : ∀ entry ∈ children,
    entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧
      entry.2.name.end.val ≤ source.val.length
  spells : ∀ entry ∈ children, ∀ interior : Slice U8,
    interior.val = quotedInterior source entry.2.name →
      ∃ decoded limit, JoseAsciiAgreement.Spelling interior 0#usize decoded limit

theorem MemberSpellings.of_source {source : Slice U8} {children : List (Usize × Node)}
    (spans : ∀ entry ∈ children,
      entry.2.name.start.val + 2 ≤ entry.2.name.end.val ∧
        entry.2.name.end.val ≤ source.val.length)
    (spellings : ∀ entry ∈ children,
      (∃ decoded, JoseAsciiAgreement.AsciiSpelling (quotedInterior source entry.2.name) 0 decoded) ∨
      (∃ checks, JoseAsciiAgreement.NonAsciiSpelling (quotedInterior source entry.2.name) 0 checks)) :
    MemberSpellings source children := by
  refine ⟨spans, ?_⟩
  intro entry present interior view
  rcases spellings entry present with ⟨decoded, ascii⟩ | ⟨checks, nonAscii⟩
  · rw [← view] at ascii
    exact ⟨some decoded, decoded.length + 1, ascii.realizes (cursor := 0#usize)⟩
  · rw [← view] at nonAscii
    exact ⟨none, checks, nonAscii.realizes (cursor := 0#usize)⟩

private theorem member_checks {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (source query : Slice U8) {cursor children}
    (chain : SiblingChain doc cursor children) (names : MemberSpellings source children) :
    ∃ result checks, MemberChecks doc source query cursor result checks ∧
      checks ≤ (children.map nameWidth).sum + 1 := by
  induction chain with
  | nil => exact ⟨none, 1, .endOfChain, by simp⟩
  | @cons index node next tail head link rest ih =>
    have present : (index, node) ∈ (index, node) :: tail := by simp
    obtain ⟨quoted, inSource⟩ := names.spans _ present
    change node.name.start.val + 2 ≤ node.name.end.val at quoted
    obtain ⟨start, finish, interior, add, sub, read, view⟩ :=
      read_quoted_interior source node.name quoted inSource
    have different : node.name.start ≠ node.name.end := by
      intro equal
      rw [equal] at quoted
      omega
    have nameRun : Node.impl.name node = ok (some node.name) := by
      simp [Node.impl.name, different]
    obtain ⟨decoded, limit, spelling⟩ := names.spells _ present interior view
    obtain ⟨compareRun, compareLimit⟩ :=
      JoseAsciiAgreement.translated_ascii_eq (expected := query) spelling
    obtain ⟨compared, compare, bounded⟩ := spelling_checks (query := query) spelling 0#usize (by simp)
    have interiorWidth : interior.val.length ≤ node.name.end.val - node.name.start.val - 2 := by
      rw [view, quotedInterior, List.slice_length]
      omega
    by_cases matched : decoded = some query.val
    · have test : indexed.ascii_eq interior query = ok true := by simpa [matched] using compareRun
      refine ⟨some index, 1 + compared, .found head nameRun add sub read test compare, ?_⟩
      simp [nameWidth]
      omega
    · have test : indexed.ascii_eq interior query = ok false := by simpa [matched] using compareRun
      have tailNames : MemberSpellings source tail :=
        ⟨fun entry mem => names.spans entry (List.mem_cons_of_mem _ mem),
         fun entry mem => names.spells entry (List.mem_cons_of_mem _ mem)⟩
      obtain ⟨result, remaining, run, bound⟩ := ih tailNames
      refine ⟨result, 1 + compared + remaining,
        .next head nameRun add sub read test compare link run, ?_⟩
      simp [nameWidth]
      omega

/-- The source spans of sibling names are pairwise disjoint. -/
def DisjointNames (children : List (Usize × Node)) : Prop :=
  children.Pairwise fun lhs rhs =>
    lhs.2.name.end.val ≤ rhs.2.name.start.val ∨ rhs.2.name.end.val ≤ lhs.2.name.start.val

private def nameOffsets (entry : Usize × Node) : List Nat :=
  List.range' entry.2.name.start.val (nameWidth entry)

private theorem mem_nameOffsets {entry : Usize × Node} {pos : Nat}
    (present : pos ∈ nameOffsets entry) :
    entry.2.name.start.val ≤ pos ∧ pos < entry.2.name.end.val := by
  simp only [nameOffsets, nameWidth, List.mem_range'_1] at present
  omega

private theorem DisjointNames.nodup_offsets {children} (disjoint : DisjointNames children) :
    (children.flatMap nameOffsets).Nodup := by
  unfold DisjointNames at disjoint
  induction disjoint with
  | nil => simp
  | @cons entry tail separated _ ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range', ih, ?_⟩
    intro pos present other later same
    subst other
    obtain ⟨item, itemPresent, itemOffset⟩ := List.mem_flatMap.mp later
    have posBounds := mem_nameOffsets present
    have itemBounds := mem_nameOffsets itemOffset
    rcases separated item itemPresent with before | after <;> omega

private theorem DisjointNames.total_width {source : Slice U8} {children}
    (disjoint : DisjointNames children) (names : MemberSpellings source children) :
    (children.map nameWidth).sum ≤ source.val.length := by
  have subset : (children.flatMap nameOffsets).toFinset ⊆ Finset.range source.val.length := by
    intro pos present
    obtain ⟨entry, inChildren, inName⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp present)
    exact Finset.mem_range.mpr ((mem_nameOffsets inName).2.trans_le (names.spans entry inChildren).2)
  simpa [List.toFinset_card_of_nodup disjoint.nodup_offsets, List.length_flatMap, nameOffsets]
    using Finset.card_le_card subset

/-- The translated walk, including its ASCII comparator entries, costs at
most the source byte length plus one when sibling names are nonoverlapping. -/
theorem translated_member_loop_work {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8) {cursor children}
    (chain : SiblingChain doc cursor children) (names : MemberSpellings source children)
    (disjoint : DisjointNames children) :
    ∃ result checks, member_loop cursor doc source query = ok result ∧
      MemberChecks doc source query cursor result checks ∧ checks ≤ source.val.length + 1 := by
  obtain ⟨result, checks, run, work⟩ := member_checks doc source query chain names
  have width := disjoint.total_width names
  exact ⟨result, checks, run.realizes countFits, run, by omega⟩

/-- Configured node capacity bounds the lookup even when the names' source
spans may overlap. -/
theorem translated_member_loop_capacity_work {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) (source query : Slice U8) {cursor children}
    (chain : SiblingChain doc cursor children) (names : MemberSpellings source children) :
    ∃ result checks, member_loop cursor doc source query = ok result ∧
      MemberChecks doc source query cursor result checks ∧
      checks ≤ capacity.val * source.val.length + 1 := by
  obtain ⟨result, checks, run, work⟩ := member_checks doc source query chain names
  have width : (children.map nameWidth).sum ≤ children.length * source.val.length := by
    have fits : ∀ entry ∈ children, nameWidth entry ≤ source.val.length := by
      intro entry present
      have := (names.spans entry present).2
      simp [nameWidth]
      omega
    clear chain names work
    induction children with
    | nil => simp
    | cons entry tail ih =>
      have head := fits entry (by simp)
      have tailBound := ih (fun item mem => fits item (List.mem_cons_of_mem _ mem))
      simp [Nat.succ_mul]
      omega
  have capacityWidth := Nat.mul_le_mul_right source.val.length (chain.length_le_capacity countFits)
  exact ⟨result, checks, run.realizes countFits, run, by omega⟩

end JoseIndexedAgreement
