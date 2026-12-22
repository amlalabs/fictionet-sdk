module

public import HttpsigProofs.Lemmas.Item
import all FictionetProtoHttpsig.Groups.sf_NONE

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- A node and the slots after it represent a protocol value. Its enclosing
    collection may change the node’s key and sibling link. -/
structure ArenaValue (α : Type) where
  represents : Slice U8 → Usize → Slice sf.Node → Usize → sf.Node → α → Prop
  in_bounds {input used nodes index node value} :
    represents input used nodes index node value → index.val < used.val
  congr (input : Slice U8) (used : Usize) (nodes out : Slice sf.Node)
    (index : Usize) (node newNode : sf.Node) (value : α) :
    represents input used nodes index node value →
    newNode.value = node.value → newNode.children = node.children →
    newNode.params = node.params →
    (∀ i, index.val < i → i < used.val → out.val[i]? = nodes.val[i]?) →
    represents input used out index newNode value

def FreshNodeRepresents (model : ArenaValue α) (input : Slice U8) (used : Usize)
    (nodes : Slice sf.Node) (index : Usize) (value : α) : Prop :=
  ∃ node, nodes.val[index.val]? = some node ∧ node.key = sf.Span.EMPTY ∧ node.next = sf.NONE ∧
    model.represents input used nodes index node value

def itemArenaValue : ArenaValue StructuredFields.Item :=
  ⟨ItemNodeRepresents, item_node_in_bounds, item_node_congr⟩

/-- Ordered arena regions linked by the sibling pointers at their roots.
    Each member's region ends before the next root. -/
inductive ArenaChain (model : ArenaValue α) (input : Slice U8) (nodes : Slice sf.Node) (used : Usize) :
    Nat → Usize → Usize → List α → Prop where
  | empty (floor : Nat) : ArenaChain model input nodes used floor sf.NONE sf.NONE []
  | single (floor : Nat) (index finish : Usize) (node : sf.Node) (item : α)
      (lower : floor ≤ index.val) (upper : finish.val ≤ used.val)
      (live : index ≠ sf.NONE) (read : nodes.val[index.val]? = some node)
      (endLink : node.next = sf.NONE)
      (value : model.represents input finish nodes index node item) :
      ArenaChain model input nodes used floor index index [item]
  | cons (floor : Nat) (index finish last : Usize) (node : sf.Node)
      (item nextItem : α) (rest : List α)
      (lower : floor ≤ index.val) (upper : finish.val ≤ used.val)
      (live : index ≠ sf.NONE) (read : nodes.val[index.val]? = some node)
      (value : model.represents input finish nodes index node item)
      (tail : ArenaChain model input nodes used finish.val node.next last (nextItem :: rest)) :
      ArenaChain model input nodes used floor index last (item :: nextItem :: rest)

theorem arena_chain_congr (chain : ArenaChain model input nodes used floor first last items)
    (grows : used.val ≤ nextUsed.val)
    (agrees : ∀ i, floor ≤ i → i < used.val → out.val[i]? = nodes.val[i]?) :
    ArenaChain model input out nextUsed floor first last items := by
  induction chain with
  | empty floor => exact .empty floor
  | single floor index finish node item lower upper live read endLink value =>
    have bound := model.in_bounds value
    exact .single floor index finish node item lower (upper.trans grows) live
      ((agrees _ lower (by omega)).trans read) endLink
      (model.congr _ _ _ _ _ _ _ _ value rfl rfl rfl fun _ lo hi =>
        agrees _ (by omega) (by omega))
  | cons floor index finish last node item nextItem rest lower upper live read value tail ih =>
    have bound := model.in_bounds value
    exact .cons floor index finish last node item nextItem rest lower (upper.trans grows) live
      ((agrees _ lower (by omega)).trans read)
      (model.congr _ _ _ _ _ _ _ _ value rfl rfl rfl fun _ lo hi =>
        agrees _ (by omega) (by omega))
      (ih fun _ lo hi => agrees _ (by omega) hi)

private theorem arena_chain_tail (chain : ArenaChain model input nodes used floor first last items)
    (nonempty : items ≠ []) :
    ∃ node, last ≠ sf.NONE ∧ floor ≤ last.val ∧ last.val < used.val ∧
      nodes.val[last.val]? = some node := by
  induction chain with
  | empty => exact (nonempty rfl).elim
  | single floor index finish node item lower upper live read endLink value =>
    exact ⟨node, live, lower, (model.in_bounds value).trans_le upper, read⟩
  | cons floor index finish last node item nextItem rest lower upper live read value tail ih =>
    obtain ⟨tailNode, live, low, high, read⟩ := ih (by simp)
    have bound := model.in_bounds value
    exact ⟨tailNode, live, by omega, high, read⟩

private theorem empty_tail (chain : ArenaChain model input nodes used floor first last []) :
    last = sf.NONE := by
  cases chain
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

private theorem arena_chain_set_tail
    (chain : ArenaChain model input nodes used floor first last items) (nonempty : items ≠ [])
    (tailRead : nodes.val[last.val]? = some oldTail) (newLower : used.val ≤ index.val)
    (arena : nextUsed.val ≤ nodes.val.length)
    (fresh : index ≠ sf.NONE) (read : nodes.val[index.val]? = some newNode)
    (endLink : newNode.next = sf.NONE)
    (value : model.represents input nextUsed nodes index newNode item) :
    ArenaChain model input (nodes.set last { oldTail with next := index }) nextUsed floor first index
      (items ++ [item]) := by
  have newBound := model.in_bounds value
  induction chain with
  | empty => exact (nonempty rfl).elim
  | single floor last finish node firstItem lower upper live found oldEnd oldValue =>
    have oldBound := model.in_bounds oldValue
    have lastBound : last.val < nodes.val.length := by omega
    have same : node = oldTail := Option.some.inj (found.symm.trans tailRead)
    subst oldTail
    let linked := { node with next := index }
    let out := nodes.set last linked
    have stored : out.val[last.val]? = some linked := by
      simp only [out, Slice.set_val_eq, List.getElem?_set_self lastBound]
    have oldStored := model.congr input finish nodes out last node linked firstItem oldValue
      rfl rfl rfl fun i lo _ => set_after nodes last linked i lo
    have newStored := model.congr input nextUsed nodes out index newNode newNode item value
      rfl rfl rfl fun i lo _ => set_after nodes last linked i (by omega)
    exact .cons floor last finish index linked firstItem item [] lower (by omega) live stored
      oldStored (.single finish.val index nextUsed newNode item (by omega) (by rfl) fresh
        ((set_after nodes last linked index.val (by omega)).trans read) endLink newStored)
  | cons floor head finish last node firstItem nextItem rest lower upper live found oldValue tail ih =>
    obtain ⟨_, _, tailLower, _, _⟩ := arena_chain_tail tail (by simp)
    have headBound := model.in_bounds oldValue
    let linked := { oldTail with next := index }
    let out := nodes.set last linked
    have newRead := (set_before nodes last linked head.val (by omega)).trans found
    have oldStored := model.congr input finish nodes out head node node firstItem oldValue
      rfl rfl rfl fun i _ hi => set_before nodes last linked i (hi.trans_le tailLower)
    exact .cons floor head finish index node firstItem nextItem (rest ++ [item])
      lower (by omega) live newRead oldStored (ih (by simp) tailRead)

/-- Appending a fresh member preserves the ordered values in the chain
    and changes only the earlier tail's sibling link. -/
theorem arena_chain_append (model : ArenaValue α) (input : Slice U8) (nodes : Slice sf.Node)
    (used nextUsed index : Usize) (floor : Nat) (chain : sf.Chain)
    (items : List α) (item : α)
    (representedChain : ArenaChain model input nodes used floor chain.first chain.last items)
    (lower : floor ≤ index.val) (newLower : used.val ≤ index.val)
    (arena : nextUsed.val ≤ nodes.val.length)
    (represented : FreshNodeRepresents model input nextUsed nodes index item) :
    ∃ next out, sf.Chain.append chain nodes index = .ok (next, out) ∧
      out.val.length = nodes.val.length ∧ ArenaChain model input out nextUsed floor next.first next.last
        (items ++ [item]) ∧ ∀ i, i < floor → out.val[i]? = nodes.val[i]? := by
  obtain ⟨node, read, _, endLink, value⟩ := represented
  have indexBound := model.in_bounds value
  have cap := Slice.length_ineq nodes
  have fresh : index ≠ sf.NONE := by
    intro sentinel
    rw [sentinel] at indexBound
    have last : sf.NONE.val = Usize.max := by simp [sf.NONE]
    omega
  by_cases empty : items = []
  · subst items
    have last := empty_tail representedChain
    have run := append_refines chain nodes index (.inl last)
    rw [last] at run
    refine ⟨⟨index, index⟩, nodes, ?_, rfl, ?_, fun _ _ => rfl⟩
    · cases found : nodes.val[sf.NONE.val]? <;> simpa [found] using run
    · exact .single floor index nextUsed node item lower (by rfl) fresh read endLink value
  · obtain ⟨tail, live, tailLow, tailHigh, found⟩ := arena_chain_tail representedChain empty
    have tailBound : chain.last.val < nodes.val.length := by omega
    have run := append_refines chain nodes index (.inr tailBound)
    simp only [found, ite_eq_right live] at run
    refine ⟨{ chain with last := index }, nodes.set chain.last { tail with next := index },
      run, by simp, ?_, ?_⟩
    · exact arena_chain_set_tail representedChain empty found newLower arena fresh read endLink value
    · intro i lo
      exact set_before _ _ _ _ (lo.trans_le tailLow)

abbrev ItemChain := ArenaChain itemArenaValue

end HttpsigInterface
