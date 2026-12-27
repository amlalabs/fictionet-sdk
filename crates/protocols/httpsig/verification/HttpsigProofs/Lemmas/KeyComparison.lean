module

public import HttpsigProofs.Lemmas.Lexical
public import HttpsigProofs.Lemmas.Coverage
public import FictionetProtoHttpsig.Groups.sf_key_eq_loop
public import FictionetProtoHttpsig.Groups.sf_Chain_insert_loop
import all FictionetProtoHttpsig.Groups.sf_Chain_append
import all FictionetProtoHttpsig.Groups.sf_Chain_insert_loop
import all FictionetProtoHttpsig.Groups.sf_key_eq_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem compare_octet (input : Slice U8) (pos : Usize) (bound : pos.val < input.val.length) :
    Slice.index_usize input pos = .ok input.val[pos.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem key_eq_loop_refines (input : Slice U8) (finish left right : Usize) (count : Nat)
    (endEq : finish.val = left.val + count) (leftBound : finish.val ≤ input.val.length)
    (rightBound : right.val + count ≤ input.val.length) :
    sf.key_eq_loop input finish left right =
      .ok (decide ((input.val.drop left.val).take count = (input.val.drop right.val).take count)) := by
  induction count generalizing left right with
  | zero =>
    rw [sf.key_eq_loop]
    have notMore : ¬left < finish := by
      have eq : left = finish := by
        apply UScalar.eq_imp
        omega
      simp [eq]
    simp [notMore]
  | succ count ih =>
    have leftIn : left.val < input.val.length := by omega
    have rightIn : right.val < input.val.length := by omega
    have more : left < finish := (UScalar.lt_equiv _ _).mpr (by omega)
    have leftByte := compare_octet input left leftIn
    have rightByte := compare_octet input right rightIn
    have leftSplit : (input.val.drop left.val).take (count + 1) =
        input.val[left.val] :: (input.val.drop (left.val + 1)).take count := by
      rw [List.drop_eq_getElem_cons leftIn]
      rfl
    have rightSplit : (input.val.drop right.val).take (count + 1) =
        input.val[right.val] :: (input.val.drop (right.val + 1)).take count := by
      rw [List.drop_eq_getElem_cons rightIn]
      rfl
    rw [sf.key_eq_loop, leftSplit, rightSplit, ite_eq_left more, leftByte, bind_ok, rightByte, bind_ok]
    by_cases same : input.val[left.val] = input.val[right.val]
    · have cap := Slice.length_ineq input
      obtain ⟨nextLeft, lc, lv⟩ := returns
        (Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
      obtain ⟨nextRight, rc, rv⟩ := returns
        (Usize.add_spec (x := right) (y := 1#usize) (by scalar_tac))
      have leftStep : nextLeft.val = left.val + 1 := lv
      have rightStep : nextRight.val = right.val + 1 := rv
      have rest := ih nextLeft nextRight (by omega) (by omega)
      simpa [same, lc, rc, bind_ok, leftStep, rightStep] using rest
    · simp [same]

/-- The translated comparator is total on pairs of in-bounds spans. It tests
    equality of the selected input bytes regardless of where the keys occur. -/
theorem key_eq_refines (input : Slice U8) (a b : sf.Span)
    (aOrdered : a.start.val ≤ a.end.val) (aBound : a.end.val ≤ input.val.length)
    (bOrdered : b.start.val ≤ b.end.val) (bBound : b.end.val ≤ input.val.length) :
    sf.key_eq input a b =
      .ok (decide (input.val.slice a.start.val a.end.val = input.val.slice b.start.val b.end.val)) := by
  obtain ⟨aLen, aRun, aEq⟩ := returns (Usize.sub_spec (x := a.end) (y := a.start) (by scalar_tac))
  obtain ⟨bLen, bRun, bEq⟩ := returns (Usize.sub_spec (x := b.end) (y := b.start) (by scalar_tac))
  have aLenVal := aEq.1
  have bLenVal := bEq.1
  rw [sf.key_eq]
  simp only [aRun, bRun, bind_ok]
  by_cases same : aLen = bLen
  · have lengths : aLen.val = bLen.val := congrArg UScalar.val same
    have run := key_eq_loop_refines input a.end a.start b.start aLen.val (by omega) aBound (by omega)
    have left : aLen.val = a.end.val - a.start.val := aLenVal
    have right : aLen.val = b.end.val - b.start.val := lengths.trans bLenVal
    simpa [same, List.slice, ← left, ← right] using run
  · have unequal : input.val.slice a.start.val a.end.val ≠ input.val.slice b.start.val b.end.val := by
      intro eq
      have sizes := congrArg List.length eq
      simp only [List.slice, List.length_take, List.length_drop] at sizes
      rw [min_eq_left (by omega), min_eq_left (by omega)] at sizes
      apply same
      apply UScalar.eq_imp
      omega
    simp [same, unequal]

/-- A key's two offsets select a well-formed range of the field input. -/
def KeySpanValid (input : Slice U8) (span : sf.Span) : Prop :=
  span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length

/-- Select the first arena member with the same key bytes, in chain order. -/
def firstMatchingKey (input : Slice U8) (nodes : Slice sf.Node) (key : sf.Span) :
    List Usize → Option (Usize × sf.Node)
  | [] => none
  | index :: rest =>
    match nodes.val[index.val]? with
    | some node =>
      if input.val.slice node.key.start.val node.key.end.val = input.val.slice key.start.val key.end.val
      then some (index, node)
      else firstMatchingKey input nodes key rest
    | none => firstMatchingKey input nodes key rest

private theorem selected_node {nodes : Slice sf.Node} {index : Usize} {node : sf.Node}
    (selected : Slice.index_usize nodes index = .ok node) :
    nodes.val[index.val]? = some node := by
  unfold Slice.index_usize at selected
  split at selected
  · exact (fail_not_ok selected).elim
  · rename_i actual found
    have eq : actual = node := Result.ok_injective selected
    exact eq ▸ found

/-- The append operation links the old tail to the new index or starts an
    empty chain at the index. It changes only the old tail when one exists. -/
theorem append_refines (chain : sf.Chain) (nodes : Slice sf.Node) (index : Usize)
    (tailValid : chain.last = sf.NONE ∨ chain.last.val < nodes.val.length) :
    sf.Chain.append chain nodes index =
      match nodes.val[chain.last.val]? with
      | some tail =>
        if chain.last = sf.NONE then .ok (⟨index, index⟩, nodes)
        else .ok ({ chain with last := index }, nodes.set chain.last { tail with next := index })
      | none => .ok (⟨index, index⟩, nodes) := by
  by_cases empty : chain.last = sf.NONE
  · cases selected : nodes.val[chain.last.val]? <;> simp [sf.Chain.append, empty]
  · have bound := tailValid.resolve_left empty
    obtain ⟨⟨tail, back⟩, run, tailEq, backEq⟩ := returns (Slice.index_mut_usize_spec nodes chain.last bound)
    have selected : nodes.val[chain.last.val]? = some tail := by
      rw [List.getElem?_eq_getElem bound, tailEq]
    simp [sf.Chain.append, selected, empty, run, bind_ok, backEq]

private theorem insert_loop_refines
    (chain : sf.Chain) (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (node : sf.Node) (duplicates : sf.Duplicates) (cursor : Usize) (indices : List Usize)
    (walk : ComponentChain nodes cursor indices) (readNode : Slice.index_usize nodes index = .ok node)
    (keyValid : KeySpanValid input node.key)
    (keysValid : ∀ i ∈ indices, ∀ old, Slice.index_usize nodes i = .ok old → KeySpanValid input old.key) :
    sf.Chain.insert_loop chain.first chain.last input nodes index duplicates node.key cursor =
      match firstMatchingKey input nodes node.key indices with
      | some (pos, old) =>
        match duplicates with
        | .Overwrite => .ok (.Ok (), chain, nodes.set pos { node with next := old.next })
        | .Reject => .ok (.Err .Syntax, chain, nodes)
      | none => (do
        let (next, out) ← sf.Chain.append chain nodes index
        .ok (.Ok (), next, out)) := by
  induction walk with
  | endOfChain =>
    rw [sf.Chain.insert_loop]
    cases chain
    simp [firstMatchingKey]
  | component pos old rest live oldRead more ih =>
    rw [sf.Chain.insert_loop]
    have key := keysValid pos (by simp) old oldRead
    have compared := key_eq_refines input old.key node.key key.1 key.2 keyValid.1 keyValid.2
    have liveVal : pos.val ≠ sf.NONE.val := fun eq => live (by apply UScalar.eq_imp; exact eq)
    simp only [bne_iff_ne, oldRead, bind_ok, compared, firstMatchingKey,
      selected_node oldRead]
    by_cases matchKey : input.val.slice old.key.start.val old.key.end.val =
        input.val.slice node.key.start.val node.key.end.val
    · cases duplicates with
      | Overwrite =>
        have bound := (List.getElem?_eq_some_iff.mp (selected_node oldRead)).choose
        obtain ⟨out, written, stored⟩ := returns
          (Slice.update_spec nodes pos { node with next := old.next } bound)
        cases chain
        simp [matchKey, liveVal, readNode, written, stored, bind_ok]
      | Reject =>
        cases chain
        simp [matchKey, liveVal]
    · have restKeys : ∀ i ∈ rest, ∀ old, Slice.index_usize nodes i = .ok old → KeySpanValid input old.key :=
        fun i mem old read => keysValid i (List.mem_cons_of_mem _ mem) old read
      simpa [matchKey, liveVal] using ih restKeys

/-- The translated ordered-map insertion searches the finite arena chain by
    the RFC key bytes. It overwrites the first matching slot in place,
    preserving the successor, rejects it when duplicates are forbidden, or
    appends a new key at the tail. -/
theorem chain_insert_refines
    (chain : sf.Chain) (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (node : sf.Node) (duplicates : sf.Duplicates) (indices : List Usize)
    (walk : ComponentChain nodes chain.first indices) (readNode : Slice.index_usize nodes index = .ok node)
    (keyValid : KeySpanValid input node.key)
    (keysValid : ∀ i ∈ indices, ∀ old, Slice.index_usize nodes i = .ok old → KeySpanValid input old.key) :
    sf.Chain.insert chain input nodes index duplicates =
      match firstMatchingKey input nodes node.key indices with
      | some (pos, old) =>
        match duplicates with
        | .Overwrite => .ok (.Ok (), chain, nodes.set pos { node with next := old.next })
        | .Reject => .ok (.Err .Syntax, chain, nodes)
      | none => (do
        let (next, out) ← sf.Chain.append chain nodes index
        .ok (.Ok (), next, out)) := by
  rw [sf.Chain.insert]
  simp only [readNode, bind_ok]
  exact insert_loop_refines chain input nodes index node duplicates _ indices walk readNode keyValid keysValid

end HttpsigInterface
