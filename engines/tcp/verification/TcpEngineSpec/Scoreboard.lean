import TcpEngineSpec.ReassemblyWork
import TcpEngineSpec.Interfaces

/-!
# The SACK scoreboard and the work of ACK processing (spec done check 5)

RFC 2018 section 5 and RFC 6675 section 3 keep, at the data sender, which
octets the peer has selectively acknowledged. The engine keeps them as
`Tcb.peerSacks`: maximal ranges `[left, right)` of lifted sequence space in
increasing order, separated by at least one unacknowledged octet (`Sep`).
Each arrival's reported blocks are recorded with `addBlock`, one pass over
the ranges each, which extends, joins or inserts ranges.

Before this change the engine appended every reported block to a list,
removing only exact duplicates on duplicate ACKs and nothing at all on new
ACKs. A peer could make the list grow with every ACK it sends (any distinct
pair of positions inside the flight is a new block), and every later ACK
merged and scanned all of it. Sequence space reported twice is one piece
of information, so the scoreboard now holds at most one range per octet in
flight:

* `addBlock_sep`, `recordSacks_sep`, `ackAdvance_sep`: recording keeps the
  ranges separated;
* `sep_length`: separated ranges whose right edges lie in `(lo, hi]` number
  at most `hi - lo`;
* `currentBoard_length`, `ackAdvance_board`: the ranges an ACK reads, and
  the ones it stores, number at most the octets in flight (`SND.NXT -
  SND.UNA`, before and after the ACK respectively).

Work, in list cells visited (the conventions of `TcpSpec.Work`), each
counted function proved equal to the spec's own:

* `addBlockW_work`: recording one block costs at most one more than the
  number of ranges;
* `recordSacksW_work`: recording `k` blocks into `m` ranges costs at most
  `k * (m + k + 1) + 1`;
* `scoreboard_work`: with `F` octets in flight, `k` reported blocks, `m`
  stored ranges and `R` option cells, reading the blocks, the cut to the
  flight, the new-information test and recording cost at most
  `4 * R + m + (k + 1) * (2 * F + k + 4) + 6`;
* `scoreboard_work_wire`: for a decoded arrival (at most 40 option cells),
  at most `m + 41 * (2 * F + 44) + 167`;
* `ackRemoveW_work`: removing acknowledged entries from the
  retransmission queue costs at most five visits per cell of the queue.
-/

namespace TcpSpec.Scoreboard

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.Work

/-- Ranges `[left, right)`, each nonempty, in increasing order, with at
    least one octet between neighbours. -/
def Sep (l : List (Int × Int)) : Prop :=
  (∀ b ∈ l, b.1 < b.2) ∧ l.Pairwise (fun a b => a.2 < b.1)

theorem sep_nil : Sep [] := ⟨by simp, List.Pairwise.nil⟩

theorem Sep.filter {l : List (Int × Int)} (f : Int × Int → Bool) (h : Sep l) :
    Sep (l.filter f) :=
  ⟨fun b hb => h.1 b (List.mem_of_mem_filter hb), List.Pairwise.filter f h.2⟩

/-- Every range `addBlock` produces starts above a bound that both the new
    block and the old ranges start above. -/
theorem addBlock_lower (lo : Int) (b : Int × Int) (l : List (Int × Int)) (hb : lo < b.1)
    (hl : ∀ r ∈ l, lo < r.1) : ∀ r ∈ addBlock b l, lo < r.1 := by
  induction l generalizing b with
  | nil =>
    intro x hx
    simp only [addBlock, List.mem_singleton] at hx
    rw [hx]
    exact hb
  | cons r rest ih =>
    intro x hx
    unfold addBlock at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hb
      · exact hl x List.mem_cons_self
      · exact hl x (List.mem_cons_of_mem _ hx)
    · split at hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hl x List.mem_cons_self
        · exact ih b hb (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx
      · exact ih _ (lt_min hb (hl r List.mem_cons_self))
          (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx

/-- Recording a nonempty block keeps the ranges separated. -/
theorem addBlock_sep (b : Int × Int) (l : List (Int × Int)) (hb : b.1 < b.2) (hl : Sep l) :
    Sep (addBlock b l) := by
  induction l generalizing b with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [addBlock, List.mem_singleton] at hx
      rw [hx]
      exact hb
    · simp [addBlock]
  | cons r rest ih =>
    obtain ⟨pos, pw⟩ := hl
    rw [List.pairwise_cons] at pw
    have restSep : Sep rest := ⟨fun c hc => pos c (List.mem_cons_of_mem _ hc), pw.2⟩
    have rpos := pos r List.mem_cons_self
    unfold addBlock
    split
    · rename_i before
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hb
        · exact rpos
        · exact pos x (List.mem_cons_of_mem _ hx)
      · refine List.Pairwise.cons ?_ (List.Pairwise.cons pw.1 pw.2)
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact before
        · have := pw.1 c hc
          omega
    · split
      · rename_i _ after
        have tail := ih b hb restSep
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact rpos
          · exact tail.1 x hx
        · exact List.Pairwise.cons (addBlock_lower r.2 b rest after pw.1) tail.2
      · exact ih _ (by simp only; omega) restSep

theorem recordSacks_sep (board sacks : List (Int × Int)) (hb : Sep board)
    (hs : ∀ b ∈ sacks, b.1 < b.2) : Sep (recordSacks board sacks) := by
  unfold recordSacks
  induction sacks generalizing board with
  | nil => exact hb
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (addBlock_sep b board (hs b List.mem_cons_self) hb)
      (fun c hc => hs c (List.mem_cons_of_mem _ hc))

/-- Separated ranges whose right edges lie in `(lo, hi]` number at most
    `hi - lo`: their right edges are distinct positions there. -/
theorem sep_length (l : List (Int × Int)) (lo hi : Int) (h : Sep l)
    (range : ∀ b ∈ l, lo < b.2 ∧ b.2 ≤ hi) : l.length ≤ (hi - lo).toNat := by
  induction l generalizing lo with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨pos, pw⟩ := h
    rw [List.pairwise_cons] at pw
    have hb := range b List.mem_cons_self
    have tail := ih b.2 ⟨fun c hc => pos c (List.mem_cons_of_mem _ hc), pw.2⟩
      (fun c hc => ⟨by have := pw.1 c hc; have := pos c (List.mem_cons_of_mem _ hc); omega,
        (range c (List.mem_cons_of_mem _ hc)).2⟩)
    simp only [List.length_cons]
    omega

theorem peerSackBlocks_pos (t : Tcb) (p : Segment) : ∀ b ∈ peerSackBlocks t p, b.1 < b.2 := by
  intro b hb
  unfold peerSackBlocks at hb
  split at hb
  · simp only [List.mem_flatMap] at hb
    obtain ⟨o, _, ho⟩ := hb
    split at ho
    · have := (List.mem_filter.mp ho).2
      simp only [decide_eq_true_eq] at this
      exact this.2.1
    · simp at ho
  · simp at hb

theorem peerSackBlocks_range (t : Tcb) (p : Segment) :
    ∀ b ∈ peerSackBlocks t p, t.sndUna ≤ b.1 ∧ b.2 ≤ t.sndNext := by
  intro b hb
  unfold peerSackBlocks at hb
  split at hb
  · simp only [List.mem_flatMap] at hb
    obtain ⟨o, _, ho⟩ := hb
    split at ho
    · have := (List.mem_filter.mp ho).2
      simp only [decide_eq_true_eq] at this
      exact ⟨this.1, this.2.2⟩
    · simp at ho
  · simp at hb

theorem currentBoard_range (t : Tcb) :
    ∀ b ∈ currentBoard t, t.sndUna < b.2 ∧ b.2 ≤ t.sndNext := by
  intro b hb
  unfold currentBoard at hb
  have := (List.mem_filter.mp hb).2
  simpa only [decide_eq_true_eq] using this

/-- The ranges an ACK reads number at most the octets in flight. -/
theorem currentBoard_length (t : Tcb) (h : Sep t.peerSacks) :
    (currentBoard t).length ≤ (t.sndNext - t.sndUna).toNat :=
  sep_length _ _ _ (Sep.filter _ h) (currentBoard_range t)

/-- Recording keeps every range inside the flight the ACK saw. -/
theorem addBlock_range (lo hi : Int) (b : Int × Int) (l : List (Int × Int))
    (hb : lo < b.2 ∧ b.2 ≤ hi) (hl : ∀ r ∈ l, lo < r.2 ∧ r.2 ≤ hi) :
    ∀ r ∈ addBlock b l, lo < r.2 ∧ r.2 ≤ hi := by
  induction l generalizing b with
  | nil =>
    intro x hx
    simp only [addBlock, List.mem_singleton] at hx
    rw [hx]
    exact hb
  | cons r rest ih =>
    intro x hx
    have hr := hl r List.mem_cons_self
    unfold addBlock at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hb
      · exact hr
      · exact hl x (List.mem_cons_of_mem _ hx)
    · split at hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hr
        · exact ih b hb (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx
      · exact ih _ (by simp only; omega) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx

theorem recordSacks_range (lo hi : Int) (board sacks : List (Int × Int))
    (hb : ∀ r ∈ board, lo < r.2 ∧ r.2 ≤ hi) (hs : ∀ b ∈ sacks, lo < b.2 ∧ b.2 ≤ hi) :
    ∀ r ∈ recordSacks board sacks, lo < r.2 ∧ r.2 ≤ hi := by
  unfold recordSacks
  induction sacks generalizing board with
  | nil => exact hb
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (addBlock_range lo hi b board (hs b List.mem_cons_self) hb)
      (fun c hc => hs c (List.mem_cons_of_mem _ hc))

/-! ## Counted recording -/

/-- `addBlock` with its work: one unit per range visited. -/
def addBlockW (b : Int × Int) : List (Int × Int) → List (Int × Int) × Nat
  | [] => ([b], 1)
  | r :: rest =>
    if b.2 < r.1 then (b :: r :: rest, 1)
    else if r.2 < b.1 then
      let x := addBlockW b rest
      (r :: x.1, x.2 + 1)
    else
      let x := addBlockW (min b.1 r.1, max b.2 r.2) rest
      (x.1, x.2 + 1)

theorem addBlockW_result (b : Int × Int) (l : List (Int × Int)) :
    (addBlockW b l).1 = addBlock b l := by
  induction l generalizing b with
  | nil => rfl
  | cons r rest ih =>
    unfold addBlockW addBlock
    split
    · rfl
    · split
      · simp only [ih]
      · simp only [ih]

theorem addBlockW_work (b : Int × Int) (l : List (Int × Int)) :
    (addBlockW b l).2 ≤ l.length + 1 := by
  induction l generalizing b with
  | nil => simp [addBlockW]
  | cons r rest ih =>
    unfold addBlockW
    split
    · simp
    · split
      · have := ih b
        simp only [List.length_cons]
        omega
      · have := ih (min b.1 r.1, max b.2 r.2)
        simp only [List.length_cons]
        omega

theorem addBlock_length (b : Int × Int) (l : List (Int × Int)) :
    (addBlock b l).length ≤ l.length + 1 := by
  induction l generalizing b with
  | nil => simp [addBlock]
  | cons r rest ih =>
    unfold addBlock
    split
    · simp
    · split
      · have := ih b
        simp only [List.length_cons]
        omega
      · have := ih (min b.1 r.1, max b.2 r.2)
        simp only [List.length_cons]
        omega

/-- One block of `recordSacks` with its work. -/
def recordStep (acc : List (Int × Int) × Nat) (b : Int × Int) : List (Int × Int) × Nat :=
  ((addBlockW b acc.1).1, acc.2 + (addBlockW b acc.1).2 + 1)

/-- `recordSacks` with its work: each block is recorded with `addBlockW`. -/
def recordSacksW (board sacks : List (Int × Int)) : List (Int × Int) × Nat :=
  sacks.foldl recordStep (board, 1)

theorem recordSacksW_result (board sacks : List (Int × Int)) :
    (recordSacksW board sacks).1 = recordSacks board sacks := by
  unfold recordSacksW recordSacks
  apply foldl_counted
  intro acc b
  exact addBlockW_result b acc.1

theorem recordSacks_fold_work (sacks : List (Int × Int)) (init : List (Int × Int) × Nat) :
    (sacks.foldl recordStep init).2 ≤ init.2 + sacks.length * (init.1.length + sacks.length + 1) ∧
      (sacks.foldl recordStep init).1.length ≤ init.1.length + sacks.length := by
  induction sacks generalizing init with
  | nil => simp
  | cons b rest ih =>
    have step := addBlockW_work b init.1
    have grow : (addBlockW b init.1).1.length ≤ init.1.length + 1 := by
      rw [addBlockW_result]
      exact addBlock_length b init.1
    obtain ⟨work, size⟩ := ih (recordStep init b)
    have e1 : (recordStep init b).2 = init.2 + (addBlockW b init.1).2 + 1 := rfl
    have e2 : (recordStep init b).1 = (addBlockW b init.1).1 := rfl
    rw [e1, e2] at work
    rw [e2] at size
    simp only [List.foldl_cons, List.length_cons]
    constructor
    · have : rest.length * ((addBlockW b init.1).1.length + rest.length + 1) ≤
          rest.length * (init.1.length + (rest.length + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have e : (rest.length + 1) * (init.1.length + (rest.length + 1) + 1) =
          rest.length * (init.1.length + (rest.length + 1) + 1) + init.1.length + rest.length + 2 := by
        ring
      omega
    · omega

/-- Recording `k` blocks into `m` ranges costs at most `k * (m + k + 1) + 1`. -/
theorem recordSacksW_work (board sacks : List (Int × Int)) :
    (recordSacksW board sacks).2 ≤ sacks.length * (board.length + sacks.length + 1) + 1 := by
  have := (recordSacks_fold_work sacks (board, 1)).1
  unfold recordSacksW
  dsimp only at this
  omega

theorem recordSacks_length (board sacks : List (Int × Int)) :
    (recordSacks board sacks).length ≤ board.length + sacks.length := by
  have := (recordSacks_fold_work sacks (board, 1)).2
  rw [← recordSacksW_result]
  unfold recordSacksW
  exact this

/-! ## Receive handlers leave the scoreboard alone -/

theorem receiveUrgent_peerSacks (t : Tcb) (p : Segment) :
    (receiveUrgent t p).1.peerSacks = t.peerSacks := by
  unfold receiveUrgent
  cases p.urgent <;> dsimp only
  all_goals (try split_ifs)
  all_goals rfl

theorem receiveText_peerSacks (t : Tcb) (p : Segment) :
    (receiveText t p).1.peerSacks = t.peerSacks := by
  unfold receiveText
  repeat' split
  all_goals rfl

theorem settleFin_peerSacks (u : Tcb) : (settleFin u).peerSacks = u.peerSacks := by
  unfold settleFin
  split <;> rfl

theorem takeFin_peerSacks (t : Tcb) : (takeFin t).peerSacks = t.peerSacks := by
  unfold takeFin
  rw [settleFin_peerSacks]

theorem receiveFin_peerSacks (t : Tcb) (p : Segment) :
    (receiveFin t p).1.peerSacks = t.peerSacks := by
  unfold receiveFin
  dsimp only
  split_ifs <;> first | rfl | exact takeFin_peerSacks t

theorem primeFin_peerSacks (t : Tcb) (p : Segment) (u : Tcb) :
    (primeFin t p u).1.peerSacks = u.peerSacks := by
  unfold primeFin
  split <;> rfl

theorem receiveData_peerSacks (t : Tcb) (p : Segment) :
    (receiveData t p).1.peerSacks = t.peerSacks := by
  rw [← receiveDataW_result]
  unfold receiveDataW
  dsimp only
  rw [receiveFin_peerSacks, receiveTextW_result, receiveText_peerSacks, primeFin_peerSacks,
    receiveUrgent_peerSacks]

theorem consume_peerSacks (t : Tcb) (count : Nat) : (consume t count).1.peerSacks = t.peerSacks := by
  unfold consume
  dsimp only
  repeat' split
  all_goals rfl

theorem deliver_peerSacks (t : Tcb) : (deliver t).1.peerSacks = t.peerSacks := by
  unfold deliver
  repeat' split
  all_goals rfl

theorem finishEffects_peerSacks (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.peerSacks = t.peerSacks := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.peerSacks = t.peerSacks)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

/-! ## Counted reading of the reported blocks -/

/-- `List.any` with its work: it stops at the first element that holds. -/
def anyW {α : Type} (f : α → Bool) : List α → Bool × Nat
  | [] => (false, 1)
  | x :: xs => if f x then (true, 1) else let r := anyW f xs; (r.1, r.2 + 1)

theorem anyW_result {α : Type} (f : α → Bool) (l : List α) : (anyW f l).1 = l.any f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold anyW
    cases h : f x <;> simp [h, ih]

theorem anyW_work {α : Type} (f : α → Bool) (l : List α) : (anyW f l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [anyW]
  | cons x xs ih =>
    unfold anyW
    split
    · simp
    · simp only [List.length_cons]
      omega

/-- `newSackInfo` with its work: for each reported block until one is new,
    a scan of the ranges until one covers it. -/
def newSackInfoW (board : List (Int × Int)) : List (Int × Int) → Bool × Nat
  | [] => (false, 1)
  | b :: rest =>
    let covered := anyW (fun old => decide (old.1 ≤ b.1 ∧ b.2 ≤ old.2)) board
    if !covered.1 then (true, covered.2 + 1)
    else let r := newSackInfoW board rest; (r.1, covered.2 + r.2 + 1)

theorem newSackInfoW_result (board sacks : List (Int × Int)) :
    (newSackInfoW board sacks).1 = newSackInfo board sacks := by
  induction sacks with
  | nil => rfl
  | cons b rest ih =>
    unfold newSackInfoW newSackInfo
    simp only [anyW_result, List.any_cons]
    split
    · rename_i h
      simp only [h, Bool.true_or]
    · rename_i h
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h
      simp only [h, Bool.not_true, Bool.false_or]
      exact ih

theorem newSackInfoW_work (board sacks : List (Int × Int)) :
    (newSackInfoW board sacks).2 ≤ sacks.length * (board.length + 2) + 1 := by
  induction sacks with
  | nil => simp [newSackInfoW]
  | cons b rest ih =>
    have scan := anyW_work (fun old => decide (old.1 ≤ b.1 ∧ b.2 ≤ old.2)) board
    unfold newSackInfoW
    simp only [List.length_cons]
    rw [Nat.succ_mul]
    split <;> dsimp only <;> omega

/-- The cells of one option: a SACK option's blocks plus one, one for any
    other option (as `TcpProtoSpec.TcpOption.retained` counts them, without
    the octets of unknown options). -/
def optionCell : TcpOption → Nat
  | .sack bs => bs.length + 1
  | _ => 1

/-- The input of the scoreboard: the cells of the arrival's options. -/
def optionCells (p : Segment) : Nat := (p.options.map optionCell).sum

/-- A decoded arrival has at most 40 option cells: its option area has at
    most 40 octets (`fromWire_storage`). -/
theorem fromWire_optionCells {p : Segment} (wire : p.FromWire) : optionCells p ≤ 40 := by
  have storage := (fromWire_storage wire).2
  have le : ∀ os : List TcpOption, (os.map optionCell).sum ≤
      ((os.map TcpOption.toProto).map TcpProtoSpec.TcpOption.retained).sum := by
    intro os
    induction os with
    | nil => simp
    | cons o rest ih =>
      cases o <;>
        simp only [List.map_cons, List.sum_cons, optionCell, TcpOption.toProto,
          TcpProtoSpec.TcpOption.retained, List.length_map] <;> omega
  simp only [Segment.toProto] at storage
  exact (le p.options).trans storage

/-- One option of `peerSackBlocks` with its work: a SACK option's blocks
    are lifted, filtered to the flight and prepended; any other option is
    passed over. -/
def sackStep (t : Tcb) (o : TcpOption) (acc : List (Int × Int) × Nat) : List (Int × Int) × Nat :=
  match o with
  | .sack bs =>
    ((appendW (filterW (fun b => decide (t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext))
        (bs.map (fun b => (liftSeq t.sndUna b.left, liftSeq t.sndUna b.right)))).1 acc.1).1,
      acc.2 + (bs.length + 1) +
        (filterW (fun b => decide (t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext))
          (bs.map (fun b => (liftSeq t.sndUna b.left, liftSeq t.sndUna b.right)))).2 +
        (appendW (filterW (fun b => decide (t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext))
          (bs.map (fun b => (liftSeq t.sndUna b.left, liftSeq t.sndUna b.right)))).1 acc.1).2 + 1)
  | _ => (acc.1, acc.2 + 1)

/-- `peerSackBlocks` with its work. -/
def peerSackBlocksW (t : Tcb) (p : Segment) : List (Int × Int) × Nat :=
  if t.sackEnabled then p.options.foldr (sackStep t) ([], 1) else ([], 1)

theorem peerSackBlocksW_result (t : Tcb) (p : Segment) :
    (peerSackBlocksW t p).1 = peerSackBlocks t p := by
  unfold peerSackBlocksW peerSackBlocks
  split
  · induction p.options with
    | nil => rfl
    | cons o os ih =>
      rw [List.foldr_cons, List.flatMap_cons, ← ih]
      cases o <;> simp only [sackStep, filterW_result, appendW_result, List.nil_append]
  · rfl

theorem sackFold_work (t : Tcb) (os : List TcpOption) :
    (os.foldr (sackStep t) ([], 1)).2 ≤ 4 * (os.map optionCell).sum + 1 ∧
      (os.foldr (sackStep t) ([], 1)).1.length ≤ (os.map optionCell).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    obtain ⟨work, size⟩ := ih
    rw [List.foldr_cons]
    cases o with
    | sack bs =>
      simp only [sackStep, filterW_work, appendW_work, appendW_result, filterW_result,
        List.length_map, List.length_append, List.map_cons, List.sum_cons, optionCell]
      have := List.length_filter_le
        (fun b : Int × Int => decide (t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext))
        (bs.map (fun b => (liftSeq t.sndUna b.left, liftSeq t.sndUna b.right)))
      rw [List.length_map] at this
      constructor <;> omega
    | _ =>
      simp only [sackStep, List.map_cons, List.sum_cons, optionCell]
      constructor <;> omega

theorem peerSackBlocksW_work (t : Tcb) (p : Segment) :
    (peerSackBlocksW t p).2 ≤ 4 * optionCells p + 1 ∧
      (peerSackBlocksW t p).1.length ≤ optionCells p := by
  unfold peerSackBlocksW optionCells
  split
  · exact sackFold_work t p.options
  · simp

/-! ## The scoreboard part of one ACK -/

/-- The work of the scoreboard part of `ackAdvance`: reading the reported
    blocks, cutting the stored ranges to the flight, the new-information
    test, recording, and the cut at the new SND.UNA. -/
def scoreboardWork (t : Tcb) (p : Segment) : Nat :=
  let sacks := peerSackBlocksW t p
  let board := filterW (fun b => decide (t.sndUna < b.2 ∧ b.2 ≤ t.sndNext)) t.peerSacks
  let fresh := newSackInfoW board.1 sacks.1
  let recorded := recordSacksW board.1 sacks.1
  sacks.2 + board.2 + fresh.2 + recorded.2 + (recorded.1.length + 1)

/-- With `F` octets in flight, `k` reported blocks, `m` stored ranges and an
    option list of `R` cells, the scoreboard part of one ACK costs at most
    `4 * R + m + (k + 1) * (2 * F + k + 4) + 6`. -/
theorem scoreboard_work (t : Tcb) (p : Segment) (h : Sep t.peerSacks) :
    scoreboardWork t p ≤ 4 * optionCells p + t.peerSacks.length +
      ((peerSackBlocks t p).length + 1) *
        (2 * (t.sndNext - t.sndUna).toNat + (peerSackBlocks t p).length + 4) + 6 := by
  have board := currentBoard_length t h
  have input := peerSackBlocksW_work t p
  have fresh := newSackInfoW_work (currentBoard t) (peerSackBlocks t p)
  have record := recordSacksW_work (currentBoard t) (peerSackBlocks t p)
  have size := recordSacks_length (currentBoard t) (peerSackBlocks t p)
  unfold scoreboardWork
  simp only [peerSackBlocksW_result, filterW_result, filterW_work, recordSacksW_result]
  change (peerSackBlocksW t p).2 + (t.peerSacks.length + 1) +
    (newSackInfoW (currentBoard t) (peerSackBlocks t p)).2 +
    (recordSacksW (currentBoard t) (peerSackBlocks t p)).2 +
    ((recordSacks (currentBoard t) (peerSackBlocks t p)).length + 1) ≤ _
  generalize (peerSackBlocks t p).length = k at *
  generalize (currentBoard t).length = B at *
  generalize (t.sndNext - t.sndUna).toNat = F at *
  have a : k * (B + 2) ≤ k * (F + 2) := Nat.mul_le_mul_left _ (by omega)
  have b : k * (B + k + 1) ≤ k * (F + k + 1) := Nat.mul_le_mul_left _ (by omega)
  have e : (k + 1) * (2 * F + k + 4) = k * (F + 2) + k * (F + k + 1) + k + 2 * F + k + 4 := by
    ring
  omega

/-- For a decoded arrival (at most 40 option cells, so at most 40 blocks):
    the scoreboard part of one ACK costs at most
    `m + 41 * (2 * F + 44) + 167`. -/
theorem scoreboard_work_wire (t : Tcb) (p : Segment) (h : Sep t.peerSacks)
    (wire : p.FromWire) :
    scoreboardWork t p ≤ t.peerSacks.length + 41 * (2 * (t.sndNext - t.sndUna).toNat + 44) + 167 := by
  have work := scoreboard_work t p h
  have cells := fromWire_optionCells wire
  have blocks : (peerSackBlocks t p).length ≤ 40 := by
    have := (peerSackBlocksW_work t p).2
    rw [peerSackBlocksW_result] at this
    omega
  have product : ((peerSackBlocks t p).length + 1) *
      (2 * (t.sndNext - t.sndUna).toNat + (peerSackBlocks t p).length + 4) ≤
        41 * (2 * (t.sndNext - t.sndUna).toNat + 44) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The ranges an ACK stores lie in the flight it leaves and are
    separated, so they number at most the octets still in flight. -/
theorem ackAdvance_sep (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Sep t.peerSacks) : Sep (ackAdvance t c p ack).peerSacks := by
  have recorded := recordSacks_sep (currentBoard t) (peerSackBlocks t p) (Sep.filter _ h)
    (peerSackBlocks_pos t p)
  unfold ackAdvance
  dsimp only
  split
  · exact Sep.filter _ recorded
  · exact recorded

theorem takeSample_sndNext (t : Tcb) (ack : Int) : (takeSample t ack).sndNext = t.sndNext := by
  unfold takeSample
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem takeTimestampSample_sndNext (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).sndNext = t.sndNext := by
  unfold takeTimestampSample
  split
  · rfl
  · split
    · exact takeSample_sndNext t ack
    · split
      · exact takeSample_sndNext t ack
      · split
        · exact takeSample_sndNext t ack
        · rfl

theorem ackAdvance_range (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    ∀ b ∈ (ackAdvance t c p ack).peerSacks,
      (ackAdvance t c p ack).sndUna < b.2 ∧ b.2 ≤ (ackAdvance t c p ack).sndNext := by
  have recorded := recordSacks_range t.sndUna t.sndNext (currentBoard t) (peerSackBlocks t p)
    (currentBoard_range t)
    (fun b hb => by
      have := peerSackBlocks_range t p b hb
      have := peerSackBlocks_pos t p b hb
      omega)
  unfold ackAdvance
  dsimp only
  split
  · intro b hb
    have kept := List.mem_filter.mp hb
    have := recorded b kept.1
    simp only [decide_eq_true_eq] at kept
    refine ⟨kept.2, ?_⟩
    rw [takeTimestampSample_sndNext]
    exact this.2
  · exact recorded

/-- After an ACK the scoreboard holds at most one range per octet still
    in flight. -/
theorem ackAdvance_board (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Sep t.peerSacks) :
    (ackAdvance t c p ack).peerSacks.length ≤
      ((ackAdvance t c p ack).sndNext - (ackAdvance t c p ack).sndUna).toNat :=
  sep_length _ _ _ (ackAdvance_sep t c p ack h) (ackAdvance_range t c p ack)

/-! ## Cumulative acknowledgment -/

/-- `List.filter` with its work, charging `cost x` for evaluating the
    predicate on `x` beside the visit of its cell. -/
def filterCostW {α : Type} (keep : α → Bool) (cost : α → Nat) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
    let r := filterCostW keep cost xs
    (if keep x then x :: r.1 else r.1, r.2 + cost x + 1)

/-- `List.map` with its work, charging `cost x` for computing `f x`. -/
def mapCostW {α β : Type} (f : α → β) (cost : α → Nat) : List α → List β × Nat
  | [] => ([], 1)
  | x :: xs =>
    let r := mapCostW f cost xs
    (f x :: r.1, r.2 + cost x + 1)

theorem filterCostW_result {α : Type} (keep : α → Bool) (cost : α → Nat) (l : List α) :
    (filterCostW keep cost l).1 = l.filter keep := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [filterCostW, List.filter_cons, ih]

theorem mapCostW_result {α β : Type} (f : α → β) (cost : α → Nat) (l : List α) :
    (mapCostW f cost l).1 = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [mapCostW, List.map_cons, ih]

theorem filterCostW_work {α : Type} (keep : α → Bool) (cost : α → Nat) (l : List α) :
    (filterCostW keep cost l).2 = (l.map (fun x => cost x + 1)).sum + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [filterCostW, ih, List.map_cons, List.sum_cons]; omega

theorem mapCostW_work {α β : Type} (f : α → β) (cost : α → Nat) (l : List α) :
    (mapCostW f cost l).2 = (l.map (fun x => cost x + 1)).sum + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [mapCostW, ih, List.map_cons, List.sum_cons]; omega

/-- The cells of one retransmission-queue entry: its text and two more. -/
def entryCells (s : Sent) : Nat := s.data.length + 2

/-- Cumulative acknowledgment (RFC 9293 section 3.10.7.4, fifth step) with
    its work: the test of each entry reads its length (its text), and each
    kept entry is cut by `Sent.after`, which reads its length again and
    drops the acknowledged prefix of its text. -/
def ackRemoveW (outstanding : List Sent) (ack : Int) : List Sent × Nat :=
  let kept := filterCostW (fun s => decide (ack < s.start + s.length)) entryCells outstanding
  let cut := mapCostW (fun s => s.after ack) (fun s => 2 * entryCells s) kept.1
  (cut.1, kept.2 + cut.2)

theorem ackRemoveW_result (outstanding : List Sent) (ack : Int) :
    (ackRemoveW outstanding ack).1 =
      (outstanding.filter (fun s => decide (ack < s.start + s.length))).map
        (fun s => s.after ack) := by
  unfold ackRemoveW
  simp only [mapCostW_result, filterCostW_result]

/-- Cumulative acknowledgment costs at most five visits per cell of the
    retransmission queue, and two more. -/
theorem ackRemoveW_work (outstanding : List Sent) (ack : Int) :
    (ackRemoveW outstanding ack).2 ≤ 5 * (outstanding.map entryCells).sum + 2 := by
  unfold ackRemoveW
  simp only [filterCostW_work, mapCostW_work, filterCostW_result]
  have all : ∀ l : List Sent, (l.map (fun s => entryCells s + 1)).sum ≤ 2 * (l.map entryCells).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s rest ih => simp only [List.map_cons, List.sum_cons, entryCells] at *; omega
  have kept : ∀ l : List Sent,
      ((l.filter (fun s => decide (ack < s.start + s.length))).map
        (fun s => 2 * entryCells s + 1)).sum ≤ 3 * (l.map entryCells).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split <;> simp only [List.map_cons, List.sum_cons, entryCells] at * <;> omega
  have := all outstanding
  have := kept outstanding
  omega

#print axioms addBlock_sep
#print axioms sep_length
#print axioms recordSacksW_result
#print axioms recordSacksW_work
#print axioms newSackInfoW_result
#print axioms peerSackBlocksW_result
#print axioms scoreboard_work
#print axioms ackAdvance_sep
#print axioms ackAdvance_board
#print axioms scoreboard_work_wire
#print axioms ackRemoveW_work

end TcpSpec.Scoreboard
