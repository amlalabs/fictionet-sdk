module

public import HttpsigInterface.Item

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- A sequence of Item roots and their Parameters, in allocation order.
    Each Item's footprint ends before the next root. -/
inductive ItemChain (input : Slice U8) (nodes : Slice sf.Node) (used : Usize) :
    Nat → Usize → Usize → List StructuredFields.Item → Prop where
  | empty (floor : Nat) : ItemChain input nodes used floor sf.NONE sf.NONE []
  | single (floor : Nat) (index finish : Usize) (node : sf.Node) (item : StructuredFields.Item)
      (lower : floor ≤ index.val) (upper : finish.val ≤ used.val)
      (live : index ≠ sf.NONE) (read : nodes.val[index.val]? = some node)
      (endLink : node.next = sf.NONE)
      (value : ItemNodeRepresents input finish nodes index node item) :
      ItemChain input nodes used floor index index [item]
  | cons (floor : Nat) (index finish last : Usize) (node : sf.Node)
      (item nextItem : StructuredFields.Item) (rest : List StructuredFields.Item)
      (lower : floor ≤ index.val) (upper : finish.val ≤ used.val)
      (live : index ≠ sf.NONE) (read : nodes.val[index.val]? = some node)
      (value : ItemNodeRepresents input finish nodes index node item)
      (tail : ItemChain input nodes used finish.val node.next last (nextItem :: rest)) :
      ItemChain input nodes used floor index last (item :: nextItem :: rest)

theorem item_chain_congr (model : ItemChain input nodes used floor first last items)
    (grows : used.val ≤ nextUsed.val)
    (agrees : ∀ i, floor ≤ i → i < used.val → out.val[i]? = nodes.val[i]?) :
    ItemChain input out nextUsed floor first last items := by
  induction model with
  | empty floor => exact .empty floor
  | single floor index finish node item lower upper live read endLink value =>
    have bound := item_node_in_bounds value
    exact .single floor index finish node item lower (upper.trans grows) live
      ((agrees _ lower (by omega)).trans read) endLink
      (item_node_congr _ _ _ _ _ _ _ _ value rfl rfl rfl fun _ lo hi =>
        agrees _ (by omega) (by omega))
  | cons floor index finish last node item nextItem rest lower upper live read value tail ih =>
    have bound := item_node_in_bounds value
    exact .cons floor index finish last node item nextItem rest lower (upper.trans grows) live
      ((agrees _ lower (by omega)).trans read)
      (item_node_congr _ _ _ _ _ _ _ _ value rfl rfl rfl fun _ lo hi =>
        agrees _ (by omega) (by omega))
      (ih fun _ lo hi => agrees _ (by omega) hi)

private theorem item_chain_tail (model : ItemChain input nodes used floor first last items)
    (nonempty : items ≠ []) :
    ∃ node, last ≠ sf.NONE ∧ floor ≤ last.val ∧ last.val < used.val ∧
      nodes.val[last.val]? = some node := by
  induction model with
  | empty => exact (nonempty rfl).elim
  | single floor index finish node item lower upper live read endLink value =>
    exact ⟨node, live, lower, (item_node_in_bounds value).trans_le upper, read⟩
  | cons floor index finish last node item nextItem rest lower upper live read value tail ih =>
    obtain ⟨tailNode, live, low, high, read⟩ := ih (by simp)
    have bound := item_node_in_bounds value
    exact ⟨tailNode, live, by omega, high, read⟩

private theorem empty_tail (model : ItemChain input nodes used floor first last []) :
    last = sf.NONE := by
  cases model
  rfl

private theorem set_before (nodes : Slice sf.Node) (index : Usize) (node : sf.Node) (i : Nat)
    (before : i < index.val) :
    (nodes.set index node).val[i]? = nodes.val[i]? := by
  rw [Slice.set_val_eq, List.getElem?_set_ne]
  omega

private theorem set_after (nodes : Slice sf.Node) (index : Usize) (node : sf.Node) (i : Nat)
    (after : index.val < i) :
    (nodes.set index node).val[i]? = nodes.val[i]? := by
  rw [Slice.set_val_eq, List.getElem?_set_ne]
  omega

private theorem item_chain_set_tail
    (model : ItemChain input nodes used floor first last items) (nonempty : items ≠ [])
    (tailRead : nodes.val[last.val]? = some oldTail) (newLower : used.val ≤ index.val)
    (arena : nextUsed.val ≤ nodes.val.length)
    (fresh : index ≠ sf.NONE) (read : nodes.val[index.val]? = some newNode)
    (endLink : newNode.next = sf.NONE)
    (value : ItemNodeRepresents input nextUsed nodes index newNode item) :
    ItemChain input (nodes.set last { oldTail with next := index }) nextUsed floor first index
      (items ++ [item]) := by
  have newBound := item_node_in_bounds value
  induction model with
  | empty => exact (nonempty rfl).elim
  | single floor last finish node firstItem lower upper live found oldEnd oldValue =>
    have oldBound := item_node_in_bounds oldValue
    have lastBound : last.val < nodes.val.length := by omega
    have same : node = oldTail := Option.some.inj (found.symm.trans tailRead)
    subst oldTail
    let linked := { node with next := index }
    let out := nodes.set last linked
    have stored : out.val[last.val]? = some linked := by
      simp only [out, Slice.set_val_eq, List.getElem?_set_self lastBound]
    have oldStored := item_node_congr input finish nodes out last node linked firstItem oldValue
      rfl rfl rfl fun i lo _ => set_after nodes last linked i lo
    have newStored := item_node_congr input nextUsed nodes out index newNode newNode item value
      rfl rfl rfl fun i lo _ => set_after nodes last linked i (by omega)
    exact .cons floor last finish index linked firstItem item [] lower (by omega) live stored
      oldStored (.single finish.val index nextUsed newNode item (by omega) (by rfl) fresh
        ((set_after nodes last linked index.val (by omega)).trans read) endLink newStored)
  | cons floor head finish last node firstItem nextItem rest lower upper live found oldValue tail ih =>
    obtain ⟨_, _, tailLower, _, _⟩ := item_chain_tail tail (by simp)
    have headBound := item_node_in_bounds oldValue
    let linked := { oldTail with next := index }
    let out := nodes.set last linked
    have newRead := (set_before nodes last linked head.val (by omega)).trans found
    have oldStored := item_node_congr input finish nodes out head node node firstItem oldValue
      rfl rfl rfl fun i _ hi => set_before nodes last linked i (hi.trans_le tailLower)
    exact .cons floor head finish index node firstItem nextItem (rest ++ [item])
      lower (by omega) live newRead oldStored (ih (by simp) tailRead)

/-- Appending a freshly parsed Item preserves the ordered values in the
    chain and changes only the earlier tail's sibling link. -/
theorem item_chain_append (input : Slice U8) (nodes : Slice sf.Node)
    (used nextUsed index : Usize) (floor : Nat) (chain : sf.Chain)
    (items : List StructuredFields.Item) (item : StructuredFields.Item)
    (model : ItemChain input nodes used floor chain.first chain.last items)
    (lower : floor ≤ index.val) (newLower : used.val ≤ index.val)
    (arena : nextUsed.val ≤ nodes.val.length)
    (represented : ItemRepresents input nextUsed nodes index item) :
    ∃ next out, sf.Chain.append chain nodes index = .ok (next, out) ∧
      out.val.length = nodes.val.length ∧ ItemChain input out nextUsed floor next.first next.last
        (items ++ [item]) ∧ ∀ i, i < floor → out.val[i]? = nodes.val[i]? := by
  obtain ⟨node, read, _, endLink, value⟩ := represented
  have indexBound := item_node_in_bounds value
  have cap := Slice.length_ineq nodes
  have fresh : index ≠ sf.NONE := by
    intro sentinel
    rw [sentinel] at indexBound
    have last : sf.NONE.val = Usize.max := by simp [sf.NONE]
    omega
  by_cases empty : items = []
  · subst items
    have last := empty_tail model
    have run := append_refines chain nodes index (.inl last)
    rw [last] at run
    refine ⟨⟨index, index⟩, nodes, ?_, rfl, ?_, fun _ _ => rfl⟩
    · cases found : nodes.val[sf.NONE.val]? <;> simpa [found] using run
    · exact .single floor index nextUsed node item lower (by rfl) fresh read endLink value
  · obtain ⟨tail, live, tailLow, tailHigh, found⟩ := item_chain_tail model empty
    have tailBound : chain.last.val < nodes.val.length := by omega
    have run := append_refines chain nodes index (.inr tailBound)
    simp only [found, ite_eq_right live] at run
    refine ⟨{ chain with last := index }, nodes.set chain.last { tail with next := index },
      run, by simp, ?_, ?_⟩
    · exact item_chain_set_tail model empty found newLower arena fresh read endLink value
    · intro i lo
      exact set_before _ _ _ _ (lo.trans_le tailLow)

end HttpsigInterface
