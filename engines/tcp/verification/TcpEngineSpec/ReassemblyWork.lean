import TcpEngineSpec.ReceiveMemory
import ByteStream.HeldWork

/-!
# Work of TCP reassembly (spec done check 5)

RFC 9293 section 3.10.7.4 (seventh step) and SHLD-31 make the receiver keep
in-window text above a gap and deliver it once the gap fills. The classic
algorithmic-complexity attack on this is a flood of small out-of-order
segments: each one scans the held text, and the segment that fills the gap
moves everything held at once.

This module counts the work of the actual receive-text path. Each counted
operation returns the result of the operation it counts with its work, and an
erasure theorem proves the result is exactly the spec's own:

* `retainTextW_result`: the held-octet store of `retainText`, through the
  shared first-copy-wins store `ByteStream.Held.Work.retain`;
* `drainW_result`: the contiguous-prefix advance of `drain`, through the
  shared `ByteStream.Held.Work.lookup` and `ByteStream.Held.Work.remove`;
* `receiveTextW_result` and `receiveDataW_result`: the whole text step and
  the urgent/text/FIN step `receiveData` that every arrival and the
  retained SYN text go through.

Work is one unit per list cell visited or copied, plus one per call and per
empty-list inspection. Sequence arithmetic, comparisons and record updates
on fixed-width fields are one unit each. A length read visits the list. This
is a specification traversal measure, not a machine-instruction bound.

The bounds are in the receive buffer size `C = receiveCapacity`, the
configured refusal point (RFC 9293 sections 3.8.6.2.2 and 3.10.7.4) that
reassembly and the unread queue share (`Tcb.ReceiveFits`), and the payload
length `d` of the arrival:

* `retainTextW_work`: storing `d` octets costs at most `(d + 1) * (3 * C + 7)`;
* `drainW_work`: moving `k` octets out of `h` held entries costs at most
  `(k + 1) * (2 * h + 3)`;
* `receiveTextW_amortized`, `receiveDataW_amortized`: with the potential
  `2 * C + 3` per held octet (`heldPotential`), one arrival costs at most
  `28 * (C + 1) * (d + 1)` (text) or `40 * (C + 1) * (d + 1)` (urgent,
  text and FIN) plus the potential it releases. The octets a gap-filling
  segment moves were paid for when they arrived;
* `receiveDataW_work`: one arrival, not amortized, costs at most
  `(2 * C + 3) * C + 40 * (C + 1) * (d + 1)`;
* `receiveAll_work`: any sequence of arrivals, in any order, with any
  overlaps, duplicates and gaps, costs at most `(2 * C + 3) * C` plus
  `40 * (C + 1) * (d + 1)` for each arrival of `d` octets. A flood of small
  out-of-order segments costs work linear in `C` per segment.

The only premise is `Tcb.ReceiveFits` of the starting state; nothing is
assumed about the peer. `TcpSpec.ReceiveReach` proves it of every state of
every `Run`, with `C` the configured capacity of the run's first state.
-/

namespace TcpSpec.Work

set_option autoImplicit false
set_option pp.structureInstances false

open ByteStream.Held

/-! ## Counted list primitives -/

/-- `List.length` with its work: every cell is visited. -/
def lengthW {α : Type} : List α → Nat × Nat
  | [] => (0, 1)
  | _ :: rest =>
    let r := lengthW rest
    (r.1 + 1, r.2 + 1)

theorem lengthW_result {α : Type} (l : List α) : (lengthW l).1 = l.length := by
  induction l with
  | nil => rfl
  | cons _ rest ih => simp [lengthW, ih]

theorem lengthW_work {α : Type} (l : List α) : (lengthW l).2 = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons _ rest ih => simp [lengthW, ih]

/-- `xs ++ ys` with its work: the cells of `xs` are copied. -/
def appendW {α : Type} : List α → List α → List α × Nat
  | [], ys => (ys, 1)
  | x :: xs, ys =>
    let r := appendW xs ys
    (x :: r.1, r.2 + 1)

theorem appendW_result {α : Type} (xs ys : List α) : (appendW xs ys).1 = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendW, ih]

theorem appendW_work {α : Type} (xs ys : List α) : (appendW xs ys).2 = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendW, ih]

/-- `List.filter` with its work: every cell is visited. -/
def filterW {α : Type} (keep : α → Bool) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
    let r := filterW keep xs
    (if keep x then x :: r.1 else r.1, r.2 + 1)

theorem filterW_result {α : Type} (keep : α → Bool) (l : List α) :
    (filterW keep l).1 = l.filter keep := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [filterW, List.filter_cons, ih]

theorem filterW_work {α : Type} (keep : α → Bool) (l : List α) :
    (filterW keep l).2 = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [filterW, ih]

/-- `List.zipIdx` with its work: every cell is visited. -/
def zipIdxW {α : Type} : List α → Nat → List (α × Nat) × Nat
  | [], _ => ([], 1)
  | x :: xs, n =>
    let r := zipIdxW xs (n + 1)
    ((x, n) :: r.1, r.2 + 1)

theorem zipIdxW_result {α : Type} (l : List α) (n : Nat) : (zipIdxW l n).1 = l.zipIdx n := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp [zipIdxW, ih]

theorem zipIdxW_work {α : Type} (l : List α) (n : Nat) : (zipIdxW l n).2 = l.length + 1 := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp [zipIdxW, ih]

/-- A counted left fold computes the fold of the operation it counts. -/
theorem foldl_counted {α β : Type} (f : β → α → β) (g : β × Nat → α → β × Nat)
    (same : ∀ acc a, (g acc a).1 = f acc.1 a) (l : List α) (init : β × Nat) :
    (l.foldl g init).1 = l.foldl f init.1 := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons, ih, same]

/-- A counted left fold whose every step keeps `P` and adds at most `cost`
    adds at most `cost` per element. -/
theorem foldl_work {α β : Type} (g : β × Nat → α → β × Nat) (P : β → Prop) (cost : Nat)
    (step : ∀ acc a, P acc.1 → P (g acc a).1 ∧ (g acc a).2 ≤ acc.2 + cost)
    (l : List α) (init : β × Nat) (start : P init.1) :
    P (l.foldl g init).1 ∧ (l.foldl g init).2 ≤ init.2 + l.length * cost := by
  induction l generalizing init with
  | nil => simpa using start
  | cons a rest ih =>
    obtain ⟨kept, bound⟩ := step init a start
    obtain ⟨kept', bound'⟩ := ih (g init a) kept
    refine ⟨kept', ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A fold that grows a list by at most one entry per element. -/
theorem foldl_growth {α β : Type} (f : List β → α → List β)
    (step : ∀ acc a, (f acc a).length ≤ acc.length + 1) (l : List α) (init : List β) :
    (l.foldl f init).length ≤ init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (f init a)
    have := step init a
    omega

/-- Arithmetic used below: `(d + 1) * (a * C + b)` is at most
    `(a + b)` times `(C + 1) * (d + 1)`. -/
theorem scaled (C d a b : Nat) : (d + 1) * (a * C + b) ≤ (a + b) * ((C + 1) * (d + 1)) := by
  have inner : a * C + b ≤ (a + b) * (C + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    omega
  calc (d + 1) * (a * C + b) ≤ (d + 1) * ((a + b) * (C + 1)) := Nat.mul_le_mul_left _ inner
    _ = (a + b) * ((C + 1) * (d + 1)) := by ring

/-- `(C + 1) * (d + 1)` is at least each factor. -/
theorem area (C d : Nat) :
    1 ≤ (C + 1) * (d + 1) ∧ C + 1 ≤ (C + 1) * (d + 1) ∧ d + 1 ≤ (C + 1) * (d + 1) :=
  ⟨Nat.mul_le_mul (Nat.le_add_left 1 C) (Nat.le_add_left 1 d),
   Nat.le_mul_of_pos_right _ (Nat.succ_pos d), Nat.le_mul_of_pos_left _ (Nat.succ_pos C)⟩

/-! ## Storing held text -/

/-- `retainByte` with its work: the length read for the capacity test and
    the shared first-copy-wins store `ByteStream.Held.Work.retain`. -/
def retainByteW (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) : List (Int × UInt8) × Nat :=
  let size := lengthW held
  if inWindow next window position ∧ size.1 < capacity then
    let r := Work.retain Prod.fst held (position, byte)
    (r.1, size.2 + r.2 + 1)
  else (held, size.2 + 1)

theorem retainByteW_result (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) :
    (retainByteW next window capacity held position byte).1 =
      retainByte next window capacity held position byte := by
  unfold retainByteW retainByte
  simp only [lengthW_result]
  split
  · exact Work.retain_result _ _ _
  · rfl

theorem retainByteW_work (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) :
    (retainByteW next window capacity held position byte).2 ≤ 3 * held.length + 4 := by
  have scan := Work.retain_work Prod.fst held (position, byte)
  unfold retainByteW
  simp only [lengthW_work]
  split <;> dsimp only <;> omega

theorem retainByte_growth (next : Int) (window capacity : Nat) (held : List (Int × UInt8))
    (position : Int) (byte : UInt8) :
    (retainByte next window capacity held position byte).length ≤ held.length + 1 := by
  unfold retainByte
  split
  · exact ByteStream.Held.length_retain_le Prod.fst held (position, byte)
  · omega

/-- One octet of `retainText` with its work. The FIN test and the window
    are scalar; the room left beside the unread queue reads its length. -/
def retainStep (t : Tcb) (p : Segment) (acc : List (Int × UInt8) × Nat)
    (entry : UInt8 × Nat) : List (Int × UInt8) × Nat :=
  if t.heldFin.any (fun f => decide (f ≤ liftSeq t.rcvNext p.seq +
      (if p.syn then 1 else 0) + entry.2)) then (acc.1, acc.2 + 1)
  else
    let ready := lengthW t.ready
    let r := retainByteW t.rcvNext (honoredWindow t) (t.receiveCapacity - ready.1) acc.1
      (liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + entry.2) entry.1
    (r.1, acc.2 + ready.2 + r.2 + 1)

/-- `retainText` with its work: index the payload, then store each octet. -/
def retainTextW (t : Tcb) (p : Segment) : List (Int × UInt8) × Nat :=
  let entries := zipIdxW p.data 0
  entries.1.foldl (retainStep t p) (t.held, entries.2)

theorem retainTextW_result (t : Tcb) (p : Segment) : (retainTextW t p).1 = retainText t p := by
  unfold retainTextW retainText
  dsimp only
  rw [zipIdxW_result]
  apply foldl_counted
  intro acc entry
  unfold retainStep
  by_cases stop : t.heldFin.any (fun f => decide (f ≤ liftSeq t.rcvNext p.seq +
      (if p.syn then 1 else 0) + entry.2)) = true
  · simp only [stop, ↓reduceIte]
  · simp only [stop, Bool.false_eq_true, ↓reduceIte, lengthW_result, retainByteW_result]

/-- Storing `d` octets costs at most `3 * C + 7` per octet and the index. -/
theorem retainTextW_work (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (retainTextW t p).2 ≤ (p.data.length + 1) * (3 * t.receiveCapacity + 7) := by
  unfold Tcb.ReceiveFits at fits
  have run := foldl_work (retainStep t p)
    (fun held : List (Int × UInt8) => held.length ≤ t.receiveCapacity - t.ready.length)
    (3 * t.receiveCapacity + 6) ?_ (zipIdxW p.data 0).1 (t.held, (zipIdxW p.data 0).2)
    (by dsimp only; omega)
  · have total := run.2
    rw [zipIdxW_result, List.length_zipIdx, zipIdxW_work] at total
    unfold retainTextW
    simp only [zipIdxW_result, zipIdxW_work]
    have e : (p.data.length + 1) * (3 * t.receiveCapacity + 7) =
        p.data.length * (3 * t.receiveCapacity + 6) + p.data.length + 3 * t.receiveCapacity + 7 := by
      ring
    rw [e]
    omega
  · intro acc entry bound
    unfold retainStep
    by_cases stop : t.heldFin.any (fun f => decide (f ≤ liftSeq t.rcvNext p.seq +
        (if p.syn then 1 else 0) + entry.2)) = true
    · simp only [stop, ↓reduceIte]
      exact ⟨bound, by omega⟩
    · simp only [stop, ↓reduceIte, Bool.false_eq_true]
      simp only [lengthW_result, lengthW_work]
      constructor
      · rw [retainByteW_result]
        exact retain_bounded _ _ _ _ _ _ bound
      · have work := retainByteW_work t.rcvNext (honoredWindow t)
          (t.receiveCapacity - t.ready.length) acc.1
          (liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + entry.2) entry.1
        omega

/-- Each stored octet adds at most one held entry. -/
theorem retainText_growth (t : Tcb) (p : Segment) :
    (retainText t p).length ≤ t.held.length + p.data.length := by
  unfold retainText
  refine (foldl_growth _ ?_ _ _).trans (by rw [List.length_zipIdx])
  intro acc entry
  by_cases stop : t.heldFin.any (fun f => decide (f ≤ liftSeq t.rcvNext p.seq +
      (if p.syn then 1 else 0) + entry.2)) = true
  · simp only [stop, ↓reduceIte]
    omega
  · simp only [stop, Bool.false_eq_true, ↓reduceIte]
    exact retainByte_growth _ _ _ _ _ _

/-! ## Advancing over the contiguous prefix -/

/-- `drain` with its work: per octet moved, the shared first-match lookup
    `ByteStream.Held.Work.lookup` and the removal of that position
    `ByteStream.Held.Work.remove`; then the lookup that finds the gap. -/
def drainW : Nat → Int → List (Int × UInt8) → (List UInt8 × Int × List (Int × UInt8)) × Nat
  | 0, next, held => (([], next, held), 1)
  | fuel + 1, next, held =>
    let found := Work.lookup Prod.fst next held
    match found.1 with
    | none => (([], next, held), found.2 + 1)
    | some entry =>
      let rest := Work.remove Prod.fst next held
      let r := drainW fuel (next + 1) rest.1
      ((entry.2 :: r.1.1, r.1.2.1, r.1.2.2), found.2 + rest.2 + r.2 + 1)

theorem lookup_fst (next : Int) (held : List (Int × UInt8)) :
    (Work.lookup Prod.fst next held).1 = held.find? (fun e => e.1 == next) :=
  Work.lookup_result Prod.fst next held

theorem remove_fst (next : Int) (held : List (Int × UInt8)) :
    (Work.remove Prod.fst next held).1 = held.filter (fun e => e.1 != next) :=
  Work.remove_result Prod.fst next held

theorem drainW_result (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drainW fuel next held).1 = drain fuel next held := by
  induction fuel generalizing next held with
  | zero => rfl
  | succ fuel ih =>
    simp only [drainW, drain, lookup_fst]
    cases found : held.find? (fun e => e.1 == next) with
    | none => rfl
    | some entry =>
      dsimp only
      rw [remove_fst, ih]

/-- Moving `k` octets out of `h` held entries costs at most `(k + 1) * (2 * h + 3)`. -/
theorem drainW_work (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drainW fuel next held).2 ≤ ((drain fuel next held).1.length + 1) * (2 * held.length + 3) := by
  induction fuel generalizing next held with
  | zero => simp [drainW, drain]
  | succ fuel ih =>
    have lookupWork := Work.lookup_work Prod.fst next held
    have removeWork := Work.remove_work Prod.fst next held
    simp only [drainW, drain, lookup_fst]
    cases found : held.find? (fun e => e.1 == next) with
    | none =>
      dsimp only
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
      omega
    | some entry =>
      dsimp only
      rw [remove_fst]
      have later := ih (next + 1) (held.filter (fun e => e.1 != next))
      have shorter := List.length_filter_le (fun e : Int × UInt8 => e.1 != next) held
      generalize (drainW fuel (next + 1) (held.filter (fun e => e.1 != next))).2 = w at later ⊢
      generalize drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at later ⊢
      rcases r with ⟨bytes, after, remaining⟩
      dsimp only at later ⊢
      simp only [List.length_cons]
      have grow : (bytes.length + 1) * (2 * (held.filter (fun e => e.1 != next)).length + 3) ≤
          (bytes.length + 1) * (2 * held.length + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_mul]
      omega

/-! ## The whole text step -/

/-- `receiveText` with its work. Every length the definition reads is
    charged (the held length twice, the moved octets twice, the payload
    once), with the store, the advance and the append to the unread queue. -/
def receiveTextW (t : Tcb) (p : Segment) : (Tcb × AckNeed) × Nat :=
  if !readable t.state || p.data.isEmpty then ((t, .none), 1) else
  if honoredWindow t = 0 then ((t, .immediate), 2) else
  let start := liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0)
  let held := retainTextW t p
  let size1 := lengthW held.1
  let size2 := lengthW held.1
  let drained := drainW (min size1.1 ((t.heldFin.getD
    (t.rcvNext + size2.1) - t.rcvNext).toNat)) t.rcvNext held.1
  let bytes := drained.1.1
  let rest := drained.1.2.2
  let joined := appendW t.ready bytes
  let count1 := lengthW bytes
  let count2 := lengthW bytes
  let payload := lengthW p.data
  let u := { t with
    held := rest, ready := joined.1, rcvNext := drained.1.2.1,
    rcvWindow := t.rcvWindow - count1.1, unackedBytes := t.unackedBytes + count2.1,
    unackedSegments := t.unackedSegments +
      if t.localMss ≤ payload.1 ∧ t.unackedSegments < 2 then 1 else 0,
    sackTrigger := if bytes.isEmpty then some start else none }
  let need := if start ≠ t.rcvNext ∨ ¬t.held.isEmpty ∨ ¬rest.isEmpty then AckNeed.immediate
    else if 2 * t.localMss ≤ u.unackedBytes ∨ 2 ≤ u.unackedSegments then .immediate
    else .delayable
  ((u, need), held.2 + size1.2 + size2.2 + drained.2 + joined.2 + count1.2 + count2.2 +
    payload.2 + 5)

theorem receiveTextW_result (t : Tcb) (p : Segment) : (receiveTextW t p).1 = receiveText t p := by
  unfold receiveTextW receiveText
  split
  · rfl
  · split
    · rfl
    · simp only [retainTextW_result, lengthW_result, drainW_result, appendW_result]

/-- The potential of the held text: an upper bound on what moving it out
    can cost later, `2 * C + 3` per held octet. -/
def heldPotential (capacity : Nat) (t : Tcb) : Nat := (2 * capacity + 3) * t.held.length

theorem receiveText_capacity (t : Tcb) (p : Segment) :
    (receiveText t p).1.receiveCapacity = t.receiveCapacity := by
  unfold receiveText
  split
  · rfl
  · split <;> rfl

/-- One text arrival costs at most `28 * (C + 1) * (d + 1)` plus the
    potential it releases: octets moved out of the held text were paid for
    when they arrived. -/
theorem receiveTextW_amortized (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveTextW t p).2 + heldPotential t.receiveCapacity (receiveText t p).1 ≤
      heldPotential t.receiveCapacity t +
        28 * (t.receiveCapacity + 1) * (p.data.length + 1) := by
  have fits' := fits
  unfold Tcb.ReceiveFits at fits'
  have store := retainTextW_work t p fits
  have bounded := retainText_bound t p fits
  have growth := retainText_growth t p
  have sizes := area t.receiveCapacity p.data.length
  have storeScaled := scaled t.receiveCapacity p.data.length 3 7
  have moveScaled := scaled t.receiveCapacity p.data.length 2 3
  rw [Nat.mul_assoc 28]
  unfold heldPotential
  rw [← receiveTextW_result]
  unfold receiveTextW
  split
  · dsimp only
    omega
  · split
    · dsimp only
      omega
    · dsimp only
      simp only [retainTextW_result, lengthW_result, lengthW_work, appendW_work, drainW_result]
      have moveWork := drainW_work
        (min (retainText t p).length
          ((t.heldFin.getD (t.rcvNext + (retainText t p).length) - t.rcvNext).toNat))
        t.rcvNext (retainText t p)
      have moved := drain_storage
        (min (retainText t p).length
          ((t.heldFin.getD (t.rcvNext + (retainText t p).length) - t.rcvNext).toNat))
        t.rcvNext (retainText t p)
      generalize (drainW (min (retainText t p).length
        ((t.heldFin.getD (t.rcvNext + (retainText t p).length) - t.rcvNext).toNat))
        t.rcvNext (retainText t p)).2 = w at *
      generalize drain (min (retainText t p).length
        ((t.heldFin.getD (t.rcvNext + (retainText t p).length) - t.rcvNext).toNat))
        t.rcvNext (retainText t p) = r at *
      rcases r with ⟨bytes, after, rest⟩
      dsimp only at *
      generalize (retainTextW t p).2 = storeWork at *
      generalize (retainText t p).length = h' at *
      generalize t.receiveCapacity = C at *
      generalize p.data.length = d at *
      generalize t.ready.length = R at *
      generalize t.held.length = h at *
      generalize bytes.length = k at *
      generalize rest.length = r at *
      -- The advance is paid by the potential of the octets it moves.
      have paid : w + (2 * C + 3) * r ≤ (2 * C + 3) * h + (2 * C + 3) * (d + 1) := by
        have each : (k + 1) * (2 * h' + 3) ≤ (k + 1) * (2 * C + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        have total : (2 * C + 3) * (k + r + 1) ≤ (2 * C + 3) * (h + d + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have e1 : (k + 1) * (2 * C + 3) + (2 * C + 3) * r = (2 * C + 3) * (k + r + 1) := by ring
        have e2 : (2 * C + 3) * (h + d + 1) = (2 * C + 3) * h + (2 * C + 3) * (d + 1) := by ring
        omega
      have e3 : (d + 1) * (2 * C + 3) = (2 * C + 3) * (d + 1) := Nat.mul_comm _ _
      omega

/-! ## The urgent, text and FIN step -/

/-- `receiveUrgent`'s work: it reads the length of the unread queue to find
    the octets already consumed; the rest is scalar. -/
def receiveUrgentWork (t : Tcb) : Nat := t.ready.length + 3

/-- `receiveFin`'s work: it reads the payload length for the FIN position;
    the rest is scalar. -/
def receiveFinWork (p : Segment) : Nat := p.data.length + 3

/-- The FIN position of an arrival (RFC 9293 section 3.10.7.4, eighth step). -/
def finAt (t : Tcb) (p : Segment) : Int :=
  liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + p.data.length

/-- `receiveData` cuts held text at an in-window FIN. -/
def finCuts (t : Tcb) (p : Segment) : Bool :=
  p.fin && readable t.state && decide (inWindow t.rcvNext (honoredWindow t) (finAt t p))

/-- The FIN cut of `receiveData` with its work: a full filter of the held
    list when the arrival carries an in-window FIN, nothing otherwise. -/
def primeFin (t : Tcb) (p : Segment) (u : Tcb) : Tcb × Nat :=
  if finCuts t p then
    let cut := filterW (fun e => decide (e.1 < finAt t p)) u.held
    ({ u with heldFin := some (min (finAt t p) (t.heldFin.getD (finAt t p))), held := cut.1 },
      cut.2)
  else (u, 0)

/-- `receiveData` with its work: urgent pointer, the FIN cut, the counted
    text step, the FIN step and the effect append. -/
def receiveDataW (t : Tcb) (p : Segment) : (Tcb × List Effect × AckNeed) × Nat :=
  let u := receiveUrgent t p
  let primed := primeFin t p u.1
  let v := receiveTextW primed.1 p
  let w := receiveFin v.1.1 p
  ((w.1, u.2 ++ w.2.1, v.1.2.join w.2.2),
    receiveUrgentWork t + (p.data.length + 1) + primed.2 + v.2 + receiveFinWork p +
      u.2.length + 1)

theorem primeFin_result (t : Tcb) (p : Segment) (u : Tcb) :
    (primeFin t p u).1 = if finCuts t p then
      ({ u with heldFin := some (min (finAt t p) (t.heldFin.getD (finAt t p))), held := u.held.filter (fun e => decide (e.1 < finAt t p)) } : Tcb)
    else u := by
  unfold primeFin
  split
  · simp only [filterW_result]
  · rfl

theorem primeFin_receive (t : Tcb) (p : Segment) (u : Tcb) :
    (primeFin t p u).1.held.length ≤ u.held.length ∧ (primeFin t p u).1.ready = u.ready ∧
      (primeFin t p u).1.receiveCapacity = u.receiveCapacity ∧
      (primeFin t p u).2 ≤ u.held.length + 1 := by
  unfold primeFin
  split
  · dsimp only
    rw [filterW_result, filterW_work]
    exact ⟨List.length_filter_le _ _, rfl, rfl, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, rfl, rfl, Nat.zero_le _⟩

theorem receiveDataW_result (t : Tcb) (p : Segment) : (receiveDataW t p).1 = receiveData t p := by
  unfold receiveDataW receiveData
  simp only [primeFin_result, receiveTextW_result]
  rfl

theorem receiveUrgent_receive (t : Tcb) (p : Segment) :
    (receiveUrgent t p).1.held = t.held ∧ (receiveUrgent t p).1.ready = t.ready ∧
      (receiveUrgent t p).1.receiveCapacity = t.receiveCapacity ∧
      (receiveUrgent t p).2.length ≤ 1 := by
  unfold receiveUrgent
  cases p.urgent <;> dsimp only
  · simp
  · split
    · simp
    · split
      · refine ⟨rfl, rfl, rfl, ?_⟩
        split <;> simp
      · simp

/-- The receive storage of a TCB: held text, unread text and the buffer size. -/
def recvView (t : Tcb) : List (Int × UInt8) × List UInt8 × Nat :=
  (t.held, t.ready, t.receiveCapacity)

theorem recvView_eq {a b : Tcb} (same : recvView a = recvView b) :
    a.held = b.held ∧ a.ready = b.ready ∧ a.receiveCapacity = b.receiveCapacity := by
  simp only [recvView, Prod.mk.injEq] at same
  exact same

theorem settleFin_view (u : Tcb) : recvView (settleFin u) = recvView u := by
  unfold settleFin
  split <;> rfl

theorem takeFin_view (t : Tcb) : recvView (takeFin t) = recvView t := by
  unfold takeFin
  rw [settleFin_view]
  rfl

theorem receiveFin_view (t : Tcb) (p : Segment) : recvView (receiveFin t p).1 = recvView t := by
  unfold receiveFin
  dsimp only
  split_ifs <;> first | rfl | exact takeFin_view t

theorem receiveFin_receive (t : Tcb) (p : Segment) :
    (receiveFin t p).1.held = t.held ∧ (receiveFin t p).1.ready = t.ready ∧
      (receiveFin t p).1.receiveCapacity = t.receiveCapacity :=
  recvView_eq (receiveFin_view t p)

theorem receiveData_capacity (t : Tcb) (p : Segment) :
    (receiveData t p).1.receiveCapacity = t.receiveCapacity := by
  obtain ⟨_, _, capSame, _⟩ := receiveUrgent_receive t p
  rw [← receiveDataW_result]
  unfold receiveDataW
  dsimp only
  rw [(receiveFin_receive _ p).2.2, receiveTextW_result, receiveText_capacity,
    (primeFin_receive t p _).2.2.1, capSame]

/-- One arrival through urgent, text and FIN costs at most
    `40 * (C + 1) * (d + 1)` plus the held-text potential it releases. -/
theorem receiveDataW_amortized (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveDataW t p).2 + heldPotential t.receiveCapacity (receiveData t p).1 ≤
      heldPotential t.receiveCapacity t +
        40 * (t.receiveCapacity + 1) * (p.data.length + 1) := by
  obtain ⟨heldSame, readySame, capSame, urgentOut⟩ := receiveUrgent_receive t p
  obtain ⟨primedHeld, primedReady, primedCap, cutWork⟩ :=
    primeFin_receive t p (receiveUrgent t p).1
  rw [heldSame] at primedHeld cutWork
  rw [readySame] at primedReady
  rw [capSame] at primedCap
  have fits' := fits
  unfold Tcb.ReceiveFits at fits'
  have sizes := area t.receiveCapacity p.data.length
  have primedFits : (primeFin t p (receiveUrgent t p).1).1.ReceiveFits := by
    unfold Tcb.ReceiveFits
    rw [primedReady, primedCap]
    omega
  have text := receiveTextW_amortized _ p primedFits
  unfold heldPotential at text
  rw [primedCap, Nat.mul_assoc 28] at text
  have potential : (2 * t.receiveCapacity + 3) * (primeFin t p (receiveUrgent t p).1).1.held.length ≤
      (2 * t.receiveCapacity + 3) * t.held.length := Nat.mul_le_mul_left _ primedHeld
  rw [Nat.mul_assoc 40, ← receiveDataW_result]
  unfold receiveDataW heldPotential receiveUrgentWork receiveFinWork
  dsimp only
  rw [(receiveFin_receive _ p).1, receiveTextW_result]
  omega

theorem receiveData_fits' (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveData t p).1.ReceiveFits ∧
      (receiveData t p).1.receiveCapacity = t.receiveCapacity :=
  ⟨receiveData_fits t p fits, receiveData_capacity t p⟩

/-- One arrival, not amortized: at most `(2 * C + 3) * C` for moving held
    text and `40 * (C + 1) * (d + 1)` for the rest. -/
theorem receiveDataW_work (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveDataW t p).2 ≤ (2 * t.receiveCapacity + 3) * t.receiveCapacity +
      40 * (t.receiveCapacity + 1) * (p.data.length + 1) := by
  have amortized := receiveDataW_amortized t p fits
  unfold heldPotential at amortized
  have held : (2 * t.receiveCapacity + 3) * t.held.length ≤
      (2 * t.receiveCapacity + 3) * t.receiveCapacity := by
    unfold Tcb.ReceiveFits at fits
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## Any sequence of arrivals -/

/-- The receive-data steps of a sequence of arrivals, in order. -/
def receiveAll : Tcb → List Segment → Tcb
  | t, [] => t
  | t, p :: ps => receiveAll (receiveData t p).1 ps

/-- The work of `receiveAll`: each arrival's counted work, in order. -/
def receiveAllW : Tcb → List Segment → Nat
  | _, [] => 0
  | t, p :: ps => (receiveDataW t p).2 + receiveAllW (receiveData t p).1 ps

/-- The input charge of a sequence of arrivals: one plus each payload length. -/
def arrivalSize (ps : List Segment) : Nat := (ps.map (fun p => p.data.length + 1)).sum

theorem receiveAll_capacity (t : Tcb) (ps : List Segment) :
    (receiveAll t ps).receiveCapacity = t.receiveCapacity := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => simp only [receiveAll, ih, receiveData_capacity]

theorem receiveAll_amortized (t : Tcb) (ps : List Segment) (fits : t.ReceiveFits) :
    receiveAllW t ps + heldPotential t.receiveCapacity (receiveAll t ps) ≤
      heldPotential t.receiveCapacity t + 40 * (t.receiveCapacity + 1) * arrivalSize ps := by
  induction ps generalizing t with
  | nil => simp [receiveAllW, receiveAll, arrivalSize]
  | cons p ps ih =>
    have first := receiveDataW_amortized t p fits
    obtain ⟨fits', cap⟩ := receiveData_fits' t p fits
    have rest := ih (receiveData t p).1 fits'
    rw [cap] at rest
    simp only [receiveAllW, receiveAll, arrivalSize, List.map_cons, List.sum_cons] at rest ⊢
    rw [Nat.mul_add]
    omega

/-- Any sequence of arrivals, in any order and with any overlaps, gaps and
    duplicates, costs at most `(2 * C + 3) * C` plus `40 * (C + 1)` per
    payload octet and per arrival. -/
theorem receiveAll_work (t : Tcb) (ps : List Segment) (fits : t.ReceiveFits) :
    receiveAllW t ps ≤ (2 * t.receiveCapacity + 3) * t.receiveCapacity +
      40 * (t.receiveCapacity + 1) * arrivalSize ps := by
  have amortized := receiveAll_amortized t ps fits
  unfold heldPotential at amortized
  have held : (2 * t.receiveCapacity + 3) * t.held.length ≤
      (2 * t.receiveCapacity + 3) * t.receiveCapacity := by
    unfold Tcb.ReceiveFits at fits
    exact Nat.mul_le_mul_left _ (by omega)
  omega

#print axioms retainTextW_result
#print axioms drainW_result
#print axioms receiveTextW_result
#print axioms receiveDataW_result
#print axioms retainTextW_work
#print axioms drainW_work
#print axioms receiveTextW_amortized
#print axioms receiveDataW_amortized
#print axioms receiveDataW_work
#print axioms receiveAll_work

end TcpSpec.Work
