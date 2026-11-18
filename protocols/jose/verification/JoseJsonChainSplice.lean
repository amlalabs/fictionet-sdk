module

public import JsonProtoSpec.IndexLink

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime (index_lookup_value lookup_set_other lookup_set_same link_refines linkedNodes ok_value)

/-- A complete walk from a first-child or next-sibling pointer to the sentinel. -/
inductive Chain {capacity : Usize} (index : parse.Index capacity) (occupied parent : Usize) :
    Usize → List Usize → Prop where
  | nil : Chain index occupied parent NO_NODE []
  | cons {current : Usize} {node : Node} {tail : List Usize}
      (present : current ≠ NO_NODE) (inside : current.val < occupied.val)
      (distinct : current ≠ parent) (read : Array.index_usize index.nodes current = ok node)
      (belongs : node.parent = parent) (rest : Chain index occupied parent node.next tail) :
      Chain index occupied parent current (current :: tail)

structure ParentChain {capacity : Usize} (index : parse.Index capacity) (occupied parent : Usize)
    (container : Node) (children : List Usize) : Prop where
  chain : Chain index occupied parent container.first children
  last : container.last = children.getLastD NO_NODE
  count : children.length = container.members.val
  exactChildren : ∀ i node, i.val < occupied.val → Array.index_usize index.nodes i = ok node →
    (i ∈ children ↔ node.parent = parent)

/-- Each occupied node records the entire chain of children pointing back to it. -/
def Complete {capacity : Usize} (index : parse.Index capacity) (occupied : Usize) : Prop :=
  ∀ p container, p.val < occupied.val → Array.index_usize index.nodes p = ok container →
    ∃ children, ParentChain index occupied p container children

variable {capacity : Usize} {index result : parse.Index capacity} {occupied parent : Usize}

theorem Chain.first {cursor children} (chain : Chain index occupied parent cursor children) :
    cursor = children.headD NO_NODE := by
  cases chain <;> rfl

theorem Chain.member {cursor children} (chain : Chain index occupied parent cursor children)
    {i : Usize} (member : i ∈ children) :
    i ≠ NO_NODE ∧ i.val < occupied.val ∧ i ≠ parent ∧
      ∃ node, Array.index_usize index.nodes i = ok node ∧ node.parent = parent := by
  induction chain with
  | nil => simp at member
  | @cons current node tail present inside distinct read belongs rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨present, inside, distinct, node, read, belongs⟩
    · exact ih later

theorem Chain.unique {cursor left right} (one : Chain index occupied parent cursor left)
    (two : Chain index occupied parent cursor right) : left = right := by
  induction one generalizing right with
  | nil => cases two with
    | nil => rfl
    | cons present => exact (present rfl).elim
  | cons present _ _ read _ _ ih =>
    cases two with
    | nil => exact (present rfl).elim
    | cons _ _ _ otherRead _ rest =>
      cases ok_injective (read.symm.trans otherRead)
      rw [ih rest]

private theorem Chain.following {cursor children} (chain : Chain index occupied parent cursor children)
    {i : Usize} (member : i ∈ children) :
    ∃ preceding rest, children = preceding ++ i :: rest ∧
      Chain index occupied parent i (i :: rest) := by
  induction chain with
  | nil => simp at member
  | @cons current node tail present inside distinct read belongs rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨[], _, rfl, .cons present inside distinct read belongs rest⟩
    · obtain ⟨preceding, following, split, walk⟩ := ih later
      exact ⟨current :: preceding, following, by simp [split], walk⟩

theorem Chain.nodup {cursor children} (chain : Chain index occupied parent cursor children) :
    children.Nodup := by
  induction chain with
  | nil => simp
  | cons present inside distinct read belongs rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro repeated
    obtain ⟨preceding, following, split, walk⟩ := rest.following repeated
    have same := congrArg List.length ((Chain.cons present inside distinct read belongs rest).unique walk)
    have smaller := congrArg List.length split
    simp only [List.length_append, List.length_cons] at same smaller
    omega

theorem Chain.transport {afterOccupied cursor children}
    (chain : Chain index occupied parent cursor children)
    (move : ∀ i node, i ∈ children → i.val < occupied.val →
      Array.index_usize index.nodes i = ok node → ∃ newNode,
        i.val < afterOccupied.val ∧ Array.index_usize result.nodes i = ok newNode ∧
        newNode.parent = node.parent ∧ newNode.next = node.next) :
    Chain result afterOccupied parent cursor children := by
  induction chain with
  | nil => exact .nil
  | @cons current node tail present inside distinct read belongs rest ih =>
    obtain ⟨newNode, newInside, newRead, sameParent, sameNext⟩ :=
      move current node (by simp) inside read
    refine .cons present newInside distinct newRead (sameParent.trans belongs) ?_
    rw [sameNext]
    exact ih (fun i oldNode member => move i oldNode (List.mem_cons_of_mem _ member))

private theorem Chain.dropPrefix {cursor : Usize} {preceding following : List Usize}
    (chain : Chain index occupied parent cursor (preceding ++ following)) :
    Chain index occupied parent (following.headD NO_NODE) following := by
  induction preceding generalizing cursor with
  | nil =>
    change Chain index occupied parent cursor following at chain
    rw [← chain.first]
    exact chain
  | cons _ _ ih =>
    cases chain with
    | cons _ _ _ _ _ rest => exact ih rest

private theorem Chain.predecessor {cursor : Usize} {preceding following : List Usize}
    (chain : Chain index occupied parent cursor (preceding ++ following)) (nonempty : preceding ≠ []) :
    let previous := preceding.getLastD NO_NODE
    previous ≠ NO_NODE ∧ previous.val < occupied.val ∧ previous ≠ parent ∧
      ∃ node, Array.index_usize index.nodes previous = ok node ∧
        node.parent = parent ∧ node.next = following.headD NO_NODE := by
  induction preceding generalizing cursor with
  | nil => contradiction
  | cons a preceding ih =>
    cases chain with
    | cons present inside distinct read belongs rest =>
      cases preceding with
      | nil => exact ⟨present, inside, distinct, _, read, belongs, rest.first⟩
      | cons b preceding =>
        simpa using ih rest (by simp)

private theorem Chain.insert {cursor child newOccupied : Usize} {preceding following : List Usize}
    (chain : Chain index occupied parent cursor (preceding ++ following))
    (fresh : child ≠ NO_NODE) (increased : child.val < newOccupied.val)
    (different : child ≠ parent)
    (inserted : ∃ node, Array.index_usize result.nodes child = ok node ∧ node.parent = parent ∧
      node.next = following.headD NO_NODE)
    (move : ∀ i node, i.val < occupied.val → Array.index_usize index.nodes i = ok node →
      ∃ updated, i.val < newOccupied.val ∧ Array.index_usize result.nodes i = ok updated ∧
        updated.parent = node.parent ∧
        updated.next = if preceding ≠ [] ∧ i = preceding.getLastD NO_NODE then child else node.next) :
    Chain result newOccupied parent (if preceding = [] then child else cursor) (preceding ++ child :: following) := by
  obtain ⟨member, childRead, belongs, childNext⟩ := inserted
  induction preceding generalizing cursor with
  | nil =>
    change Chain index occupied parent cursor following at chain
    simp only [List.nil_append, ↓reduceIte]
    refine .cons fresh increased different childRead belongs ?_
    rw [childNext, ← chain.first]
    apply chain.transport
    intro i node _ inside read
    simpa using move i node inside read
  | cons a preceding ih =>
    have nodup := chain.nodup
    cases chain with
    | @cons _ node _ present inside distinct read belongs rest =>
      obtain ⟨updated, newInside, newRead, sameParent, updatedNext⟩ := move a node inside read
      simp only [List.cons_ne_nil, ↓reduceIte, List.cons_append]
      refine .cons present newInside distinct newRead (sameParent.trans belongs) ?_
      cases preceding with
      | nil =>
        change Chain index occupied parent node.next following at rest
        have outside : a ∉ following := (List.nodup_cons.mp nodup).1
        have next : updated.next = child := by simpa using updatedNext
        rw [next]
        refine .cons fresh increased different childRead (by assumption) ?_
        rw [childNext, ← rest.first]
        apply rest.transport
        intro i oldNode member oldInside oldRead
        have distinct : i ≠ a := fun same => outside (same ▸ member)
        simpa [distinct] using move i oldNode oldInside oldRead
      | cons b preceding =>
        have previousIn : (b :: preceding).getLastD NO_NODE ∈ (b :: preceding) ++ following :=
          List.mem_append_left _ (by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (h := by simp)]; simp)
        have different : a ≠ (b :: preceding).getLastD NO_NODE := fun same =>
          (List.nodup_cons.mp nodup).1 (same ▸ previousIn)
        have test : ¬ ((a :: b :: preceding) ≠ [] ∧
            a = (a :: b :: preceding).getLastD NO_NODE) := fun h => different h.2
        have next : updated.next = node.next := by rwa [ite_eq_right test] at updatedNext
        rw [next]
        apply ih rest
        intro i oldNode oldInside oldRead
        simpa using move i oldNode oldInside oldRead

set_option maxHeartbeats 800000 in
private theorem linkedNodes_reads {nodes : Array Node capacity} {parent child successor count : Usize}
    {container member : Node}
    (parentRead : Array.index_usize nodes parent = ok container)
    (childRead : Array.index_usize nodes child = ok member) (distinct : child ≠ parent) :
    let nodes' := linkedNodes nodes parent child successor container member count
    Array.index_usize nodes' parent =
        ok { container with last := if successor = NO_NODE then child else container.last, members := count } ∧
      Array.index_usize nodes' child = ok { member with next := successor } ∧
      ∀ i node, i ≠ parent → i ≠ child → Array.index_usize nodes i = ok node →
        Array.index_usize nodes' i = ok node := by
  dsimp only
  have p := lookup_set_other parentRead distinct { member with next := successor }
  have c := lookup_set_same childRead { member with next := successor }
  by_cases terminal : successor = NO_NODE
  · simp only [linkedNodes, ite_eq_left terminal]
    have p' := lookup_set_same p { container with last := child }
    have c' := lookup_set_other c distinct.symm { container with last := child }
    let replacement := { container with last := child, members := count }
    refine ⟨lookup_set_same p' replacement, lookup_set_other c' distinct.symm replacement, ?_⟩
    intro i node notParent notChild read
    have afterChild := lookup_set_other read notChild.symm { member with next := successor }
    have afterLast := lookup_set_other afterChild notParent.symm { container with last := child }
    exact lookup_set_other afterLast notParent.symm replacement
  · simp only [linkedNodes, ite_eq_right terminal]
    let replacement := { container with members := count }
    refine ⟨lookup_set_same p replacement, lookup_set_other c distinct.symm replacement, ?_⟩
    intro i node notParent notChild read
    have afterChild := lookup_set_other read notChild.symm { member with next := successor }
    exact lookup_set_other afterChild notParent.symm replacement

private theorem link_reads {parent child previous successor count : Usize} {container member predecessor : Node}
    (parentRead : Array.index_usize index.nodes parent = ok container)
    (childRead : Array.index_usize index.nodes child = ok member) (distinct : child ≠ parent)
    (head : previous = NO_NODE → container.first = successor)
    (after : previous ≠ NO_NODE → previous ≠ parent ∧ previous ≠ child ∧
      Array.index_usize index.nodes previous = ok predecessor ∧ predecessor.next = successor)
    (add : container.members + 1#usize = ok count)
    (link : parse.Index.link index parent child previous = ok result) :
    result.len = index.len ∧
      Array.index_usize result.nodes parent = ok { container with
        first := if previous = NO_NODE then child else container.first,
        last := if successor = NO_NODE then child else container.last,
        members := count } ∧
      Array.index_usize result.nodes child = ok { member with next := successor } ∧
      ∀ i node, i ≠ parent → i ≠ child → Array.index_usize index.nodes i = ok node →
        Array.index_usize result.nodes i =
          ok (if previous ≠ NO_NODE ∧ i = previous then { node with next := child } else node) := by
  have shape := link_refines index parent child previous count container member predecessor parentRead
    childRead (fun notHead => (after notHead).2.2.1) distinct
    (fun notHead => ⟨(after notHead).1, (after notHead).2.1⟩) add
  rw [link] at shape
  have same := ok_injective shape
  by_cases first : previous = NO_NODE
  · let updatedParent := { container with first := child }
    have p := lookup_set_same parentRead updatedParent
    have c := lookup_set_other childRead distinct.symm updatedParent
    simp only [first, ↓reduceIte, head first] at same
    rw [same]
    obtain ⟨p', c', rest⟩ := linkedNodes_reads (successor := successor) (count := count) p c distinct
    refine ⟨rfl, by simpa only [first, ↓reduceIte] using p', c', ?_⟩
    intro i node notParent notChild read
    simpa [first] using rest i node notParent notChild (lookup_set_other read notParent.symm updatedParent)
  · obtain ⟨notParent, notChild, previousRead, next⟩ := after first
    let updatedPrevious := { predecessor with next := child }
    have p := lookup_set_other parentRead notParent updatedPrevious
    have c := lookup_set_other childRead notChild updatedPrevious
    simp only [first, ↓reduceIte, next] at same
    rw [same]
    obtain ⟨p', c', rest⟩ := linkedNodes_reads (successor := successor) (count := count) p c distinct
    refine ⟨rfl, by simpa only [first, ↓reduceIte] using p', c', ?_⟩
    intro i node iNotParent iNotChild read
    by_cases isPrevious : i = previous
    · subst i
      cases ok_injective (previousRead.symm.trans read)
      simpa [first] using rest _ _ iNotParent iNotChild (lookup_set_same previousRead updatedPrevious)
    · simpa [first, isPrevious] using
        rest i node iNotParent iNotChild (lookup_set_other read (Ne.symm isPrevious) updatedPrevious)

/-- A finite sibling walk visits at most the number of occupied slots. -/
theorem Chain.length_le_occupied {cursor children}
    (chain : Chain index occupied parent cursor children) : children.length ≤ occupied.val := by
  let slots := children.map UScalar.val
  have nodup : slots.Nodup := chain.nodup.map (fun _ _ same => UScalar.eq_of_val_eq same)
  have subset : slots ⊆ List.range occupied.val := by
    intro i present
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
    exact List.mem_range.mpr (chain.member member).2.1
  simpa [slots] using nodup.length_le_of_subset subset

private theorem nil_iff_sentinel {cursor children}
    (chain : Chain index occupied parent cursor children) : cursor = NO_NODE ↔ children = [] := by
  cases chain with
  | nil => simp
  | cons present => simp [present]

private theorem last_insert (xs ys : List Usize) (child : Usize) :
    (if ys = [] then child else (xs ++ ys).getLastD NO_NODE) =
      (xs ++ child :: ys).getLastD NO_NODE := by
  cases ys with
  | nil => simpa only [↓reduceIte] using (List.getLastD_concat (l := xs) (a := NO_NODE) (b := child)).symm
  | cons y ys =>
    simp only [List.cons_ne_nil, ↓reduceIte, List.getLastD_eq_getLast?, List.getLast?_append,
      List.getLast?_cons_cons]

set_option maxHeartbeats 1200000 in
/-- A successful splice inserts the pending node exactly at the chosen split.
It also preserves the child lists of all previously occupied nodes outside the splice parent. -/
theorem link_preserves {child : Usize} {container member : Node} {xs ys : List Usize}
    (old : Complete index child) (parentInside : parent.val < child.val)
    (parentRead : Array.index_usize index.nodes parent = ok container)
    (childRead : Array.index_usize index.nodes child = ok member)
    (belongs : member.parent = parent) (emptyFirst : member.first = NO_NODE)
    (emptyLast : member.last = NO_NODE) (emptyCount : member.members.val = 0)
    (grows : index.len.val = child.val + 1)
    (noOldChild : ∀ i node, i.val < child.val → Array.index_usize index.nodes i = ok node →
      node.parent ≠ child)
    (target : ParentChain index child parent container (xs ++ ys))
    (linked : parse.Index.link index parent child (xs.getLastD NO_NODE) = ok result) :
    Complete result result.len ∧
    (∃ updated, Array.index_usize result.nodes parent = ok updated ∧
      ParentChain result result.len parent updated (xs ++ child :: ys)) ∧
    (∃ updated, Array.index_usize result.nodes child = ok updated ∧
      ParentChain result result.len child updated []) ∧
    ∀ p node children, p ≠ parent → p.val < child.val → Array.index_usize index.nodes p = ok node →
      ParentChain index child p node children → ∃ updated, Array.index_usize result.nodes p = ok updated ∧
        ParentChain result result.len p updated children := by
  let previous := xs.getLastD NO_NODE
  let successor := ys.headD NO_NODE
  have distinct : child ≠ parent := by intro same; rw [same] at parentInside; omega
  have fresh : child ≠ NO_NODE := by
    intro same
    rw [same, NO_NODE] at grows
    scalar_tac
  have oldBound : ∀ i : Usize, i.val < child.val → i ≠ child := by
    intro i inside same
    rw [same] at inside
    omega
  have predecessor : ∃ prior, (previous = NO_NODE ↔ xs = []) ∧
      (previous ≠ NO_NODE → previous ≠ parent ∧ previous ≠ child ∧
        Array.index_usize index.nodes previous = ok prior ∧ prior.next = successor ∧ prior.parent = parent) := by
    by_cases empty : xs = []
    · have sentinel : previous = NO_NODE := by simp [previous, empty]
      exact ⟨member, by simp [sentinel, empty], fun impossible => (impossible sentinel).elim⟩
    · obtain ⟨present, inside, notParent, prior, read, sameParent, next⟩ := target.chain.predecessor empty
      exact ⟨prior, by simp [show previous ≠ NO_NODE from present, empty],
        fun _ => ⟨notParent, oldBound _ inside, read, next, sameParent⟩⟩
  obtain ⟨prior, head, after⟩ := predecessor
  have first : previous = NO_NODE → container.first = successor := by
    intro sentinel
    simpa [head.mp sentinel, successor] using target.chain.first
  have terminal : successor = NO_NODE ↔ ys = [] := nil_iff_sentinel target.chain.dropPrefix
  have countFits : container.members.val + 1 ≤ Usize.max := by
    have bounded := target.chain.length_le_occupied
    rw [target.count] at bounded
    scalar_tac
  obtain ⟨count, add, countEq⟩ := ok_value
    (Usize.add_spec (x := container.members) (y := 1#usize) (by simpa using countFits))
  have counted : count.val = container.members.val + 1 := by simpa using countEq
  obtain ⟨length, parentRead', childRead', rest⟩ := link_reads (previous := previous) (successor := successor)
    (predecessor := prior) parentRead childRead distinct first
    (fun h => ⟨(after h).1, (after h).2.1, (after h).2.2.1, (after h).2.2.2.1⟩) add linked
  have grew : result.len.val = child.val + 1 := by rw [length, grows]
  have oldOfNew : ∀ i : Usize, i.val < result.len.val → i ≠ child → i.val < child.val := by
    intro i inside different
    by_contra! atLeast
    exact different (UScalar.eq_of_val_eq (by omega))
  let updatedParent := { container with
    first := if previous = NO_NODE then child else container.first,
    last := if successor = NO_NODE then child else container.last, members := count }
  let updatedMember := { member with next := successor }
  have readOld : ∀ i : Usize, i.val < child.val → ∃ node, Array.index_usize index.nodes i = ok node := by
    have childInside := (List.getElem?_eq_some_iff.mp (index_lookup_value childRead)).1
    intro i inside
    obtain ⟨node, found, _⟩ := ok_value (Array.index_usize_spec index.nodes i (by simpa using
      (show i.val < index.nodes.val.length by omega)))
    exact ⟨node, found⟩
  have move : ∀ i node, i.val < child.val → Array.index_usize index.nodes i = ok node →
      ∃ updated, Array.index_usize result.nodes i = ok updated ∧ updated.parent = node.parent ∧
        updated.next = (if xs ≠ [] ∧ i = previous then child else node.next) ∧
        (i ≠ parent → updated.first = node.first ∧ updated.last = node.last ∧ updated.members = node.members) := by
    intro i node inside read
    have notChild := oldBound i inside
    by_cases same : i = parent
    · subst i
      cases ok_injective (parentRead.symm.trans read)
      have noEdit : ¬ (xs ≠ [] ∧ parent = previous) := by
        rintro ⟨nonempty, same⟩
        exact (after (fun sentinel => nonempty (head.mp sentinel))).1 same.symm
      exact ⟨updatedParent, parentRead', rfl, by simp [updatedParent, noEdit], fun impossible => (impossible rfl).elim⟩
    · let edited := if previous ≠ NO_NODE ∧ i = previous then { node with next := child } else node
      refine ⟨edited, rest i node same notChild read, ?_, ?_, ?_⟩
      · dsimp only [edited]
        split <;> rfl
      · simp only [edited, ne_eq, head]
        split <;> rfl
      · intro _
        dsimp only [edited]
        split <;> exact ⟨rfl, rfl, rfl⟩
  have oldFields : ∀ i node, i.val < child.val → Array.index_usize result.nodes i = ok node →
      ∃ before, Array.index_usize index.nodes i = ok before ∧ node.parent = before.parent := by
    intro i node inside read
    obtain ⟨before, found⟩ := readOld i inside
    obtain ⟨updated, found', sameParent, _, _⟩ := move i before inside found
    cases ok_injective (read.symm.trans found')
    exact ⟨before, found, sameParent⟩
  have target' : ParentChain result result.len parent updatedParent (xs ++ child :: ys) := by
    constructor
    · have walk := target.chain.insert (result := result) fresh (show child.val < result.len.val by omega)
        distinct ⟨updatedMember, childRead', belongs, rfl⟩ (fun i node inside read => by
          obtain ⟨updated, newRead, sameParent, next, _⟩ := move i node inside read
          exact ⟨updated, by omega, newRead, sameParent, next⟩)
      simpa only [updatedParent, head] using walk
    · simpa only [updatedParent, terminal, target.last] using last_insert xs ys child
    · change (xs ++ child :: ys).length = count.val
      have oldCount := target.count
      simp only [List.length_append, List.length_cons] at oldCount ⊢
      omega
    · intro i node inside read
      by_cases same : i = child
      · subst i
        cases ok_injective (childRead'.symm.trans read)
        simp [belongs]
      · have oldInside := oldOfNew i inside same
        obtain ⟨before, found, sameParent⟩ := oldFields i node oldInside read
        rw [sameParent, ← target.exactChildren i before oldInside found]
        simp [List.mem_append, same]
  have unchanged : ∀ p node children, p ≠ parent → p.val < child.val → Array.index_usize index.nodes p = ok node →
      ParentChain index child p node children → ∃ updated, Array.index_usize result.nodes p = ok updated ∧
        ParentChain result result.len p updated children := by
    intro p node children notParent inside read other
    obtain ⟨updated, found, _, _, fields⟩ := move p node inside read
    obtain ⟨sameFirst, sameLast, sameCount⟩ := fields notParent
    refine ⟨updated, found, ?_, ?_, ?_, ?_⟩
    · rw [sameFirst]
      apply other.chain.transport
      intro i oldNode member oldInside oldRead
      obtain ⟨entry, newRead, sameParent, next, _⟩ := move i oldNode oldInside oldRead
      have noEdit : ¬ (xs ≠ [] ∧ i = previous) := by
        rintro ⟨nonempty, rfl⟩
        have h := after (fun sentinel => nonempty (head.mp sentinel))
        cases ok_injective (oldRead.symm.trans h.2.2.1)
        exact notParent ((other.exactChildren _ _ oldInside oldRead).mp member |>.symm.trans h.2.2.2.2)
      exact ⟨entry, by omega, newRead, sameParent, by simpa only [ite_eq_right noEdit] using next⟩
    · rw [sameLast, other.last]
    · rw [sameCount, other.count]
    · intro i entry newInside stored
      by_cases same : i = child
      · subst i
        cases ok_injective (childRead'.symm.trans stored)
        have outside : child ∉ children := fun found => (Nat.lt_irrefl _) (other.chain.member found).2.1
        simp [outside, belongs, Ne.symm notParent]
      · have oldInside := oldOfNew i newInside same
        obtain ⟨before, foundBefore, sameParent⟩ := oldFields i entry oldInside stored
        rw [sameParent]
        exact other.exactChildren i before oldInside foundBefore
  have child' : ParentChain result result.len child updatedMember [] := by
    refine ⟨?_, by simpa [updatedMember] using emptyLast, by simpa [updatedMember] using emptyCount.symm, ?_⟩
    · simpa only [updatedMember, emptyFirst] using (Chain.nil (index := result) (occupied := result.len) (parent := child))
    · intro i entry newInside stored
      by_cases same : i = child
      · subst i
        cases ok_injective (childRead'.symm.trans stored)
        simp [belongs, distinct.symm]
      · have oldInside := oldOfNew i newInside same
        obtain ⟨before, found, sameParent⟩ := oldFields i entry oldInside stored
        simp [sameParent, noOldChild i before oldInside found]
  refine ⟨?_, ⟨updatedParent, parentRead', target'⟩, ⟨updatedMember, childRead', child'⟩, unchanged⟩
  intro p node inside read
  by_cases isParent : p = parent
  · subst p
    cases ok_injective (parentRead'.symm.trans read)
    exact ⟨_, target'⟩
  by_cases isChild : p = child
  · subst p
    cases ok_injective (childRead'.symm.trans read)
    exact ⟨[], child'⟩
  · have oldInside := oldOfNew p inside isChild
    obtain ⟨before, found⟩ := readOld p oldInside
    obtain ⟨children, chain⟩ := old p before oldInside found
    obtain ⟨updated, stored, chain'⟩ := unchanged p before children isParent oldInside found chain
    cases ok_injective (stored.symm.trans read)
    exact ⟨children, chain'⟩

/-- Linking at the stored last child appends in the existing sibling order.
The new child becomes the last child and increases the stored count by one. -/
theorem link_appends {child : Usize} {container member : Node} {children : List Usize}
    (old : Complete index child) (parentInside : parent.val < child.val)
    (parentRead : Array.index_usize index.nodes parent = ok container)
    (childRead : Array.index_usize index.nodes child = ok member)
    (belongs : member.parent = parent) (emptyFirst : member.first = NO_NODE)
    (emptyLast : member.last = NO_NODE) (emptyCount : member.members.val = 0)
    (grows : index.len.val = child.val + 1)
    (noOldChild : ∀ i node, i.val < child.val → Array.index_usize index.nodes i = ok node →
      node.parent ≠ child)
    (target : ParentChain index child parent container children)
    (linked : parse.Index.link index parent child container.last = ok result) :
    Complete result result.len ∧ ∃ updated, Array.index_usize result.nodes parent = ok updated ∧
      ParentChain result result.len parent updated (children ++ [child]) ∧
      updated.last = child ∧ updated.members.val = container.members.val + 1 := by
  obtain ⟨complete, ⟨updated, read, chain⟩, _, _⟩ :=
    link_preserves (xs := children) (ys := []) old parentInside parentRead childRead belongs
      emptyFirst emptyLast emptyCount grows noOldChild (by simpa only [List.append_nil] using target)
      (by rwa [← target.last])
  refine ⟨complete, updated, read, chain, chain.last.trans List.getLastD_concat, ?_⟩
  rw [← chain.count, List.length_append, ← target.count]
  rfl

end JoseCodec.JsonChains
