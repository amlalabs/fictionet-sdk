module

public import JsonProtoSpec.ParserBounds

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem mutable_lookup {capacity : Usize}
    (nodes : Aeneas.Std.Array Node capacity) (slot : Usize) (node : Node)
    (read : Aeneas.Std.Array.index_usize nodes slot = ok node) :
    Aeneas.Std.Array.index_mut_usize nodes slot = ok (node, Aeneas.Std.Array.set nodes slot) := by
  simp [Aeneas.Std.Array.index_mut_usize, Bind.bind, read]

theorem index_lookup_value {capacity : Usize}
    {nodes : Aeneas.Std.Array Node capacity} {slot : Usize} {node : Node}
    (read : Aeneas.Std.Array.index_usize nodes slot = ok node) :
    nodes.val[slot.val]? = some node := by
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq] at read
  cases found : nodes.val[slot.val]? with
  | none => simp [found] at read
  | some actual =>
    have same := ok_injective (by simpa only [found] using read)
    rw [same]

private theorem lookup_set_same {capacity : Usize}
    {nodes : Aeneas.Std.Array Node capacity} {slot : Usize} {original : Node}
    (read : Aeneas.Std.Array.index_usize nodes slot = ok original) (replacement : Node) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.set nodes slot replacement) slot =
      ok replacement := by
  have found := index_lookup_value read
  have inside := (List.getElem?_eq_some_iff.mp found).1
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
  rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set_self inside]

theorem lookup_set_other {capacity : Usize}
    {nodes : Aeneas.Std.Array Node capacity} {slot updated : Usize} {original : Node}
    (read : Aeneas.Std.Array.index_usize nodes slot = ok original) (different : updated ≠ slot)
    (replacement : Node) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.set nodes updated replacement) slot =
      ok original := by
  have found := index_lookup_value read
  have distinct : updated.val ≠ slot.val := fun same => different (UScalar.eq_of_val_eq same)
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
  rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne distinct, found]

/-- A splice gives the new child the old successor, replaces the object's
last-child index at the end of the chain, and increments the member count. -/
def linkedNodes {capacity : Usize} (nodes : Aeneas.Std.Array Node capacity)
    (parent child successor : Usize) (container member : Node) (newCount : Usize) :
    Aeneas.Std.Array Node capacity :=
  let children := Aeneas.Std.Array.set nodes child { member with next := successor }
  let last := if successor = NO_NODE then child else container.last
  let afterLast := if successor = NO_NODE then
    Aeneas.Std.Array.set children parent { container with last } else children
  Aeneas.Std.Array.set afterLast parent { container with last, members := newCount }

private theorem link_tail {capacity : Usize} (index : parse.Index capacity)
    (nodes : Aeneas.Std.Array Node capacity) (parent child successor newCount : Usize)
    (container member : Node)
    (parentRead : Aeneas.Std.Array.index_usize nodes parent = ok container)
    (childRead : Aeneas.Std.Array.index_usize nodes child = ok member)
    (different : child ≠ parent)
    (increments : container.members + 1#usize = ok newCount) :
    (do
      let (current, putChild) ← Aeneas.Std.Array.index_mut_usize nodes child
      let withLast ←
        if successor = NO_NODE then
          let (currentParent, putParent) ←
            Aeneas.Std.Array.index_mut_usize (putChild { current with next := successor }) parent
          ok (putParent { currentParent with last := child })
        else ok (putChild { current with next := successor })
      let counted ← Aeneas.Std.Array.index_usize withLast parent
      let count ← counted.members + 1#usize
      let (currentParent, putParent) ← Aeneas.Std.Array.index_mut_usize withLast parent
      ok { index with nodes := putParent { currentParent with members := count } }) =
      ok { index with nodes := linkedNodes nodes parent child successor container member newCount } := by
  rw [mutable_lookup nodes child member childRead, bind_ok]
  dsimp only [uncurry]
  have afterChild := lookup_set_other parentRead different { member with next := successor }
  by_cases last : successor = NO_NODE
  · rw [ite_eq_left last]
    rw [mutable_lookup _ _ _ afterChild, bind_ok]
    dsimp only [uncurry]
    have afterLast := lookup_set_same afterChild { container with last := child }
    rw [bind_ok, afterLast, bind_ok, increments, bind_ok, mutable_lookup _ _ _ afterLast, bind_ok]
    simp [linkedNodes, last]
  · rw [ite_eq_right last, bind_ok, afterChild, bind_ok, increments, bind_ok,
      mutable_lookup _ _ _ afterChild, bind_ok]
    simp [linkedNodes, last]

/-- Inserting at the head changes the parent's first link. Inserting after
a predecessor changes that child's next link. The remainder of the splice
has the same array and count effects in either case. -/
theorem link_refines {capacity : Usize} (index : parse.Index capacity)
    (parent child previous newCount : Usize) (container member predecessor : Node)
    (parentRead : Aeneas.Std.Array.index_usize index.nodes parent = ok container)
    (childRead : Aeneas.Std.Array.index_usize index.nodes child = ok member)
    (previousRead : previous ≠ NO_NODE →
      Aeneas.Std.Array.index_usize index.nodes previous = ok predecessor)
    (distinctChild : child ≠ parent)
    (distinctPrevious : previous ≠ NO_NODE → previous ≠ parent ∧ previous ≠ child)
    (increments : container.members + 1#usize = ok newCount) :
    let head := if previous = NO_NODE then
      (Aeneas.Std.Array.set index.nodes parent { container with first := child },
        container.first, { container with first := child })
    else
      (Aeneas.Std.Array.set index.nodes previous { predecessor with next := child },
        predecessor.next, container)
    parse.Index.link index parent child previous =
      ok { index with nodes := linkedNodes head.1 parent child head.2.1 head.2.2 member newCount } := by
  unfold parse.Index.link
  dsimp only
  by_cases first : previous = NO_NODE
  · simp only [first, ↓reduceIte, parentRead, bind_ok,
      mutable_lookup index.nodes parent container parentRead, uncurry]
    let updated := { container with first := child }
    exact link_tail index _ parent child container.first newCount updated member
      (lookup_set_same parentRead updated)
      (lookup_set_other childRead (Ne.symm distinctChild) updated) distinctChild increments
  · have read := previousRead first
    simp only [first, ↓reduceIte, read, bind_ok,
      mutable_lookup index.nodes previous predecessor read, uncurry]
    let updated := { predecessor with next := child }
    exact link_tail index _ parent child predecessor.next newCount container member
      (lookup_set_other parentRead (distinctPrevious first).1 updated)
      (lookup_set_other childRead (distinctPrevious first).2 updated) distinctChild increments

end JsonProtoSpec.Runtime
