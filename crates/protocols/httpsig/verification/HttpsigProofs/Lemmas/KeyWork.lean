module

public import HttpsigProofs.Lemmas.KeyComparison

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Count the octet tests until the first mismatch or end of a key. -/
def compareOctetsWithWork : List U8 → List U8 → Bool × Nat
  | [], [] => (true, 0)
  | left :: lefts, right :: rights =>
    if left = right then
      let (equal, tests) := compareOctetsWithWork lefts rights
      (equal, tests + 1)
    else (false, 1)
  | _, _ => (false, 0)

/-- Count the length check and every octet comparison of the key comparator. -/
def compareKeysWithWork (left right : List U8) : Bool × Nat :=
  if left.length = right.length then
    let (equal, tests) := compareOctetsWithWork left right
    (equal, tests + 1)
  else (false, 1)

private theorem compare_octets_bound (left right : List U8) :
    (compareOctetsWithWork left right).1 = decide (left = right) ∧
      (compareOctetsWithWork left right).2 ≤ right.length := by
  induction left generalizing right with
  | nil => cases right <;> simp [compareOctetsWithWork]
  | cons a left ih =>
    cases right with
    | nil => simp [compareOctetsWithWork]
    | cons b right =>
      by_cases same : a = b
      · have ⟨answer, bound⟩ := ih right
        simp [compareOctetsWithWork, same, answer, Nat.add_le_add_right bound]
      · simp [compareOctetsWithWork, same]

theorem compare_keys_bound (left right : List U8) :
    (compareKeysWithWork left right).1 = decide (left = right) ∧
      (compareKeysWithWork left right).2 ≤ right.length + 1 := by
  unfold compareKeysWithWork
  split
  · have ⟨same, width⟩ := compare_octets_bound left right
    exact ⟨same, Nat.add_le_add_right width _⟩
  · rename_i unequal
    have distinct : left ≠ right := fun same => unequal (congrArg List.length same)
    simp [distinct]

def keyOctets (input : Slice U8) (span : sf.Span) : List U8 :=
  input.val.slice span.start.val span.end.val

/-- The translated key comparator has the same result as the counted length
    check and short-circuit octet comparisons, with at most one test per
    byte of the incoming key in addition to the length check. -/
theorem key_comparison_work_bound (input : Slice U8) (left right : sf.Span)
    (leftValid : KeySpanValid input left) (rightValid : KeySpanValid input right) :
    let measured := compareKeysWithWork (keyOctets input left) (keyOctets input right)
    sf.key_eq input left right = .ok measured.1 ∧
      measured.2 ≤ right.end.val - right.start.val + 1 := by
  dsimp only
  have measured := compare_keys_bound (keyOctets input left) (keyOctets input right)
  constructor
  · rw [measured.1]
    exact key_eq_refines input left right leftValid.1 leftValid.2 rightValid.1 rightValid.2
  · have width : (keyOctets input right).length ≤ right.end.val - right.start.val := by
      simp [keyOctets, List.slice]
    omega

/-- Count one visit per examined slot and the length and octet tests for its key. -/
def searchKeysWithWork (input : Slice U8) (nodes : Slice sf.Node) (key : sf.Span) :
    List Usize → Option (Usize × sf.Node) × Nat
  | [] => (none, 0)
  | index :: rest =>
    match nodes.val[index.val]? with
    | none =>
      let (found, tests) := searchKeysWithWork input nodes key rest
      (found, tests + 1)
    | some node =>
      let (equal, checked) := compareKeysWithWork (keyOctets input node.key) (keyOctets input key)
      if equal then (some (index, node), checked + 1)
      else
        let (found, tests) := searchKeysWithWork input nodes key rest
        (found, checked + tests + 1)

theorem search_keys_work_bound (input : Slice U8) (nodes : Slice sf.Node)
    (key : sf.Span) (indices : List Usize) :
    let measured := searchKeysWithWork input nodes key indices
    measured.1 = firstMatchingKey input nodes key indices ∧
      measured.2 ≤ indices.length * ((keyOctets input key).length + 2) := by
  induction indices with
  | nil => simp [searchKeysWithWork, firstMatchingKey]
  | cons index rest ih =>
    dsimp only at ih ⊢
    simp only [searchKeysWithWork, firstMatchingKey, List.length_cons, Nat.succ_mul]
    cases nodes.val[index.val]? with
    | none =>
      dsimp only
      exact ⟨ih.1, by omega⟩
    | some node =>
      dsimp only
      have comparison := compare_keys_bound (keyOctets input node.key) (keyOctets input key)
      by_cases equal : keyOctets input node.key = keyOctets input key
      · have same : (compareKeysWithWork (keyOctets input node.key) (keyOctets input key)).1 = true := by
          rw [comparison.1]
          exact decide_eq_true_eq.mpr equal
        simp only [same, ite_true, show
          input.val.slice node.key.start.val node.key.end.val = input.val.slice key.start.val key.end.val
          from equal]
        exact ⟨trivial, by omega⟩
      · have different : (compareKeysWithWork (keyOctets input node.key) (keyOctets input key)).1 = false := by
          simp [comparison.1, equal]
        simp only [different, Bool.false_eq_true, ite_false, show
          ¬ input.val.slice node.key.start.val node.key.end.val = input.val.slice key.start.val key.end.val
          from equal]
        exact ⟨ih.1, by omega⟩

/-- Search for a translated ordered-map insertion examines at most one slot
    per occupied arena slot. Each visit charges its length and octet tests. -/
theorem chain_insert_work_bound
    (chain : sf.Chain) (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (node : sf.Node) (duplicates : sf.Duplicates) (indices : List Usize)
    (walk : ComponentChain nodes chain.first indices) (readNode : Slice.index_usize nodes index = .ok node)
    (keyValid : KeySpanValid input node.key)
    (keysValid : ∀ i ∈ indices, ∀ old, Slice.index_usize nodes i = .ok old → KeySpanValid input old.key) :
    let measured := searchKeysWithWork input nodes node.key indices
    (sf.Chain.insert chain input nodes index duplicates =
      match measured.1 with
      | some (pos, old) =>
        match duplicates with
        | .Overwrite => .ok (.Ok (), chain, nodes.set pos { node with next := old.next })
        | .Reject => .ok (.Err .Syntax, chain, nodes)
      | none => (do
        let (next, out) ← sf.Chain.append chain nodes index
        .ok (.Ok (), next, out))) ∧
    measured.2 ≤ nodes.val.length * (node.key.end.val - node.key.start.val + 2) := by
  dsimp only
  have measured := search_keys_work_bound input nodes node.key indices
  constructor
  · rw [measured.1]
    exact chain_insert_refines chain input nodes index node duplicates indices walk readNode keyValid keysValid
  · have width : (keyOctets input node.key).length ≤ node.key.end.val - node.key.start.val := by
      simp [keyOctets, List.slice]
    exact measured.2.trans (Nat.mul_le_mul (component_chain_bound walk) (by omega))

end HttpsigInterface
