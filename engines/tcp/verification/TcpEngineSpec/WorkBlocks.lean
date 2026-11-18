import TcpEngineSpec.WorkSort

/-!
# Work of the SACK blocks a segment reports (check 5)

`reportBlocks` (RFC 2018 section 4) is evaluated for every segment the
engine decorates and in every `payloadLimit`. It sorts the held octets into
maximal ranges (`heldBlocks`, a merge sort, `WorkSort.mergeSortW`), looks
up the triggering block and each recently reported block, and removes
repeats (`WorkSort.eraseDupsW`).

`reportBlocksWork t w` charges: the map, merge sort, fold and reverse of
`heldBlocks` (the sort by its counted mirror on the same list); one walk of
the blocks for the trigger and one per recently reported block; the
appends; the duplicate removal by its counted mirror on the same list; and
a constant for the take of at most four blocks and the scalar budget.
`reportBlocksWork_le`: at most `20 * (H + K + 2)²` for `H` held octets and
`K` recently reported blocks.
-/

namespace TcpSpec.Work

set_option autoImplicit false

theorem foldl_length_le {α β : Type} (f : List β → α → List β)
    (step : ∀ acc a, (f acc a).length ≤ acc.length + 1) (l : List α) (acc : List β) :
    (l.foldl f acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (f acc a)
    have := step acc a
    omega

theorem mergeBlocks_length (blocks : List (Int × Int)) :
    (mergeBlocks blocks).length ≤ blocks.length := by
  unfold mergeBlocks
  dsimp only
  rw [List.length_reverse]
  refine (foldl_length_le _ ?_ _ _).trans ?_
  · intro acc e
    split
    · simp
    · split <;> simp
  · simp

theorem heldBlocks_length (t : Tcb) : (heldBlocks t).length ≤ t.held.length := by
  unfold heldBlocks
  exact (mergeBlocks_length _).trans (by simp)

/-- The work of `reportBlocks t w`. -/
def reportBlocksWork (t : Tcb) (w : Bool) : Nat :=
  if !t.sackPeer then 1 else
    let src := t.held.map (fun e => (e.1, e.1 + 1))
    let blocks := heldBlocks t
    let first := t.sackTrigger.toList.flatMap (fun pos =>
      (blocks.find? (fun b => b.1 ≤ pos && pos < b.2)).toList)
    let recent := t.sackHistory.filterMap (fun old =>
      blocks.find? (fun b => b.1 ≤ old.1 && old.2 ≤ b.2))
    (src.length + 1) + (mergeSortW (fun a b => decide (a.1 ≤ b.1)) src).2 + 2 * (src.length + 1) +
      (blocks.length + 2) + (t.sackHistory.length + 1) * (blocks.length + 2) +
      (first.length + recent.length + 2) + (eraseDupsW (first ++ recent ++ blocks)).2 +
      (if w then 1 else 0) + 6

/-- The counted sort is the sort `heldBlocks` performs. -/
theorem reportBlocks_sort (t : Tcb) :
    (mergeSortW (fun a b => decide (a.1 ≤ b.1)) (t.held.map (fun e => (e.1, e.1 + 1)))).1 =
      (t.held.map (fun e => (e.1, e.1 + 1))).mergeSort (fun a b => decide (a.1 ≤ b.1)) :=
  mergeSortW_value _ _

/-- The counted duplicate removal is the one `reportBlocks` performs. -/
theorem reportBlocks_dedup (l : List (Int × Int)) : (eraseDupsW l).1 = l.eraseDups :=
  eraseDupsW_value l

theorem reportBlocksWork_le (t : Tcb) (w : Bool) :
    reportBlocksWork t w ≤ 20 * ((t.held.length + t.sackHistory.length + 2) *
      (t.held.length + t.sackHistory.length + 2)) := by
  unfold reportBlocksWork
  split
  · have : 1 ≤ (t.held.length + t.sackHistory.length + 2) *
        (t.held.length + t.sackHistory.length + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · dsimp only
    generalize hs : t.held.map (fun e => (e.1, e.1 + 1)) = src
    have srcLen : src.length = t.held.length := by rw [← hs]; simp
    have sort := (mergeSortW_work (fun a b => decide (a.1 ≤ b.1)) src).2
    rw [srcLen] at sort
    have bl := heldBlocks_length t
    have fl : (t.sackTrigger.toList.flatMap (fun pos =>
        ((heldBlocks t).find? (fun b => b.1 ≤ pos && pos < b.2)).toList)).length ≤ 1 := by
      cases t.sackTrigger with
      | none => simp
      | some pos =>
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        cases (heldBlocks t).find? (fun b => b.1 ≤ pos && pos < b.2) <;> simp
    have rl := List.length_filterMap_le (fun old : Int × Int =>
      (heldBlocks t).find? (fun b => b.1 ≤ old.1 && old.2 ≤ b.2)) t.sackHistory
    have dd := (eraseDupsW_work ((t.sackTrigger.toList.flatMap (fun pos =>
        ((heldBlocks t).find? (fun b => b.1 ≤ pos && pos < b.2)).toList)) ++
      (t.sackHistory.filterMap (fun old =>
        (heldBlocks t).find? (fun b => b.1 ≤ old.1 && old.2 ≤ b.2))) ++ heldBlocks t)).2
    simp only [List.length_append] at dd
    generalize (t.sackTrigger.toList.flatMap (fun pos =>
        ((heldBlocks t).find? (fun b => b.1 ≤ pos && pos < b.2)).toList)).length = f at *
    generalize (t.sackHistory.filterMap (fun old =>
        (heldBlocks t).find? (fun b => b.1 ≤ old.1 && old.2 ≤ b.2))).length = r at *
    generalize (heldBlocks t).length = b at *
    generalize (mergeSortW (fun a b => decide (a.1 ≤ b.1)) src).2 = sw at *
    generalize t.held.length = H at *
    generalize t.sackHistory.length = K at *
    have p1 : (K + 1) * (b + 2) ≤ (H + K + 2) * (H + K + 2) := Nat.mul_le_mul (by omega) (by omega)
    have p2 : (f + r + b + 1) * (f + r + b + 1) ≤ (H + K + 2) * (H + K + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have p3 : H * H ≤ (H + K + 2) * (H + K + 2) := Nat.mul_le_mul (by omega) (by omega)
    have p4 : H + K + 2 ≤ (H + K + 2) * (H + K + 2) := Nat.le_mul_self _
    split <;> omega

/-- The work of `payloadLimit t`: its `reportBlocks`, the emptiness test,
    the length of at most four blocks and the arithmetic. -/
def payloadLimitWork (t : Tcb) : Nat := reportBlocksWork t true + 6

theorem payloadLimitWork_le (t : Tcb) :
    payloadLimitWork t ≤ 22 * ((t.held.length + t.sackHistory.length + 2) *
      (t.held.length + t.sackHistory.length + 2)) := by
  have := reportBlocksWork_le t true
  have : 4 ≤ (t.held.length + t.sackHistory.length + 2) *
      (t.held.length + t.sackHistory.length + 2) := by
    have := Nat.mul_le_mul (show 2 ≤ t.held.length + t.sackHistory.length + 2 by omega)
      (show 2 ≤ t.held.length + t.sackHistory.length + 2 by omega)
    omega
  unfold payloadLimitWork
  omega

#print axioms reportBlocksWork_le
#print axioms payloadLimitWork_le

end TcpSpec.Work
