module

public import ByteStream
public import ByteStream.ServiceSatisfiable

@[expose] public section

/-!
# A plain model meets every obligation at once

The byte-stream package asks an implementation to prove four structures:
`ReceiveBuffer.Obligations`, `ReceiveBuffer.CryptoObligations` for the reading
the QUIC spec picks, `Credit.Obligations`, and the service laws
`Service.Obligations`. This file gives one engine for each of the first
three, written the way the code is: fixed-width numbers that fail on overflow,
a ring of slots indexed by offset modulo the capacity, a segment written and
checked byte by byte, a take that clears the slots it frees. Each is shown to
meet its structure, instantiated with the package's own definitions,
unchanged, for every input the structure quantifies over.

* `RingBuffer.impl cap` is a buffer of `cap` slots; `RingBuffer.obligations`
  proves `ReceiveBuffer.Obligations` for every `cap`, and
  `RingBuffer.cryptoObligations` proves `ReceiveBuffer.CryptoObligations .span`
  once `cap` is at least 4097 (RFC 9000 section 7.5).
* `Account.impl` keeps a limit in 64-bit signed and a count in 64-bit unsigned
  arithmetic; `Account.obligations` proves `Credit.Obligations`.
* `Service.Satisfiable.Provider` (in `ByteStream.ServiceSatisfiable`) is a
  provider with finite live state; `Service.Satisfiable.Provider.obligations`
  proves `Service.Obligations`, with its own runs.
* `satisfiable` states all of them together.

The runs in `Runs` drive each engine through its operations and show each
one doing its work: out-of-order bytes held and delivered in order across the
ring's wrap, overflow and conflict refused or absorbed by the choice, a take
freeing slots at the far end, and the credit account charging, granting,
shifting negative (the RFC 9113 section 6.9.2 example), and refusing.

The model imports no translation.
-/

namespace ByteStream.Satisfiable

open ReceiveBuffer

variable {α : Type}

/-- One past the largest 64-bit unsigned number. -/
def wordLimit : Nat := 2 ^ 64

/-! ## The ring buffer -/

/-- The buffer's state: the offset of the first byte not yet taken, and the
ring of slots. The byte at offset `p` lives in slot `p % cap`. -/
structure Ring (α : Type) where
  base : Nat
  cells : Nat → Option α

/-- A slot set to a value. -/
def setAt (f : Nat → Option α) (i : Nat) (v : Option α) : Nat → Option α :=
  fun r => if r = i then v else f r

/-- `n` slots read by offset, from offset `p`. -/
def slotsFrom (f : Nat → Option α) : Nat → Nat → List (Option α)
  | _, 0 => []
  | p, n + 1 => f p :: slotsFrom f (p + 1) n

/-- How many filled slots follow offset `p`, looking at most `n` ahead. -/
def runLen (f : Nat → Option α) : Nat → Nat → Nat
  | _, 0 => 0
  | p, n + 1 =>
    match f p with
    | some _ => runLen f (p + 1) n + 1
    | none => 0

/-- The bytes of up to `n` filled slots from offset `p`. -/
def collect (f : Nat → Option α) : Nat → Nat → List α
  | _, 0 => []
  | p, n + 1 =>
    match f p with
    | some x => x :: collect f (p + 1) n
    | none => []

/-- Offset `p` has a slot in a window of `cap` slots from `base`. -/
def inWindow (cap base p : Nat) : Bool := decide (base ≤ p) && decide (p < base + cap)

/-- Write a segment byte by byte, starting at offset `p`: a byte whose offset
has a slot, and whose slot is empty, goes in; every other byte is dropped. -/
def writeFrom (cap base : Nat) : (Nat → Option α) → Nat → List α → (Nat → Option α)
  | cells, _, [] => cells
  | cells, p, b :: rest =>
    writeFrom cap base
      (if inWindow cap base p && (cells (p % cap)).isNone then setAt cells (p % cap) (some b) else cells)
      (p + 1) rest

/-- Whether a segment, starting at offset `p`, carries a byte different from
one held, byte by byte. -/
def scanConflict [DecidableEq α] (cap base : Nat) (cells : Nat → Option α) : Nat → List α → Bool
  | _, [] => false
  | p, b :: rest =>
    (inWindow cap base p &&
      match cells (p % cap) with
      | some a => decide (a ≠ b)
      | none => false) || scanConflict cap base cells (p + 1) rest

/-- Empty the slots of `k` offsets from `p`. -/
def clearFrom (cap : Nat) : (Nat → Option α) → Nat → Nat → (Nat → Option α)
  | cells, _, 0 => cells
  | cells, p, k + 1 => clearFrom cap (setAt cells (p % cap) none) (p + 1) k

namespace Ring

variable (cap : Nat)

/-- The slots by offset. -/
def slot (m : Ring α) (p : Nat) : Option α := m.cells (p % cap)

/-- The spec's buffer this state stands for. -/
def view (m : Ring α) : ReceiveBuffer α := ⟨m.base, slotsFrom (m.slot cap) m.base cap⟩

/-- A buffer of empty slots from `base`; fails when `base + cap` overflows. -/
def create (base : Nat) : Option (Ring α) :=
  if wordLimit ≤ base + cap then none else some ⟨base, fun _ => none⟩

/-- A segment arrives. The choices are (refuse a conflict, refuse an
overflow); the refusal is `true` for overflow, `false` for conflict. Fails
when the segment's end or the right edge overflows. -/
def insert [DecidableEq α] (c : Bool × Bool) (m : Ring α) (x : Nat × List α) :
    Option (Option Bool × Ring α) :=
  if wordLimit ≤ x.1 + x.2.length then none
  else if wordLimit ≤ m.base + cap then none
  else if c.2 && !x.2.isEmpty && decide (m.base + cap < x.1 + x.2.length) then some (some true, m)
  else if c.1 && scanConflict cap m.base m.cells x.1 x.2 then some (some false, m)
  else some (none, ⟨m.base, writeFrom cap m.base m.cells x.1 x.2⟩)

/-- The reader takes up to `n` bytes; the slots they leave are emptied. -/
def take (m : Ring α) (n : Nat) : Option (List α × Ring α) :=
  if wordLimit ≤ n then none
  else
    let k := min n (runLen (m.slot cap) m.base cap)
    some (collect (m.slot cap) m.base k, ⟨m.base + k, clearFrom cap m.cells m.base k⟩)

def frontier (m : Ring α) : Option Nat :=
  let f := m.base + runLen (m.slot cap) m.base cap
  if wordLimit ≤ f then none else some f

def rightEdge (m : Ring α) : Option Nat :=
  if wordLimit ≤ m.base + cap then none else some (m.base + cap)

def window (m : Ring α) : Option Nat :=
  if wordLimit ≤ m.base + cap then none
  else some (m.base + cap - (m.base + runLen (m.slot cap) m.base cap))

def get (m : Ring α) (p : Nat) : Option (Option α) :=
  if wordLimit ≤ p then none
  else some (if inWindow cap m.base p then m.slot cap p else none)

end Ring

/-- The receiver's choices as the code passes them: (refuse a conflict,
refuse an overflow). -/
def choiceOf (c : Bool × Bool) : Choice :=
  ⟨if c.1 then .refuse else .keepFirst, if c.2 then .refuse else .trim⟩

def refusalOf (r : Bool) : Refusal := if r then .overflow else .conflict

/-- The ring buffer of `cap` slots as an implementation. Offsets below 2^63
are representable. -/
def RingBuffer.impl (α : Type) [DecidableEq α] (cap : Nat) : ReceiveBuffer.Implementation α where
  Machine := Ring α
  Input := Nat × List α
  ChoiceInput := Bool × Bool
  RefusalOutput := Bool
  Output := List α
  Byte := α
  capacity := cap
  bound := 2 ^ 63
  create := Ring.create cap
  insert := Ring.insert cap
  take := Ring.take cap
  frontier := Ring.frontier cap
  rightEdge := Ring.rightEdge cap
  window := Ring.window cap
  get := Ring.get cap
  view := Ring.view cap
  segment x := ⟨x.1, x.2⟩
  choice := choiceOf
  refusal := refusalOf
  bytes := id
  byte := id

/-! ### Facts about the loops -/

theorem length_slotsFrom (f : Nat → Option α) : ∀ p n, (slotsFrom f p n).length = n
  | _, 0 => rfl
  | p, n + 1 => by simp [slotsFrom, length_slotsFrom f (p + 1) n]

theorem getElem?_slotsFrom (f : Nat → Option α) :
    ∀ p n j, (slotsFrom f p n)[j]? = if j < n then some (f (p + j)) else none
  | _, 0, j => by simp [slotsFrom]
  | p, n + 1, 0 => by simp [slotsFrom]
  | p, n + 1, j + 1 => by
    simp only [slotsFrom, List.getElem?_cons_succ, getElem?_slotsFrom f (p + 1) n j]
    by_cases h : j < n
    · rw [ite_eq_left h, ite_eq_left (by omega)]; congr 2; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem slotsFrom_none : ∀ p n, slotsFrom (fun _ => (none : Option α)) p n = List.replicate n none
  | _, 0 => rfl
  | p, n + 1 => by simp [slotsFrom, slotsFrom_none (p + 1) n, List.replicate_succ]

theorem runLen_eq (f : Nat → Option α) : ∀ p n, runLen f p n = (leadingRun (slotsFrom f p n)).length
  | _, 0 => by simp [runLen, slotsFrom, leadingRun]
  | p, n + 1 => by
    simp only [runLen, slotsFrom]
    cases h : f p with
    | some x => simp [leadingRun, runLen_eq f (p + 1) n]
    | none => simp [leadingRun]

theorem collect_eq (f : Nat → Option α) :
    ∀ p n k, k ≤ n → collect f p k = (leadingRun (slotsFrom f p n)).take k
  | _, _, 0, _ => by simp [collect]
  | _, 0, _ + 1, h => by omega
  | p, n + 1, k + 1, h => by
    simp only [collect, slotsFrom]
    cases hf : f p with
    | some x => simp [leadingRun, collect_eq f (p + 1) n k (by omega)]
    | none => simp [leadingRun]

/-- Two offsets in one window of `cap` slots share a slot only if equal. -/
theorem eq_of_mod_eq {cap base p q : Nat} (hp : base ≤ p ∧ p < base + cap) (hq : base ≤ q ∧ q < base + cap)
    (h : p % cap = q % cap) : p = q := by
  rcases Nat.lt_or_ge p q with hlt | hge
  · have hd : (q - p) % cap = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
    omega
  · have hd : (p - q) % cap = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
    omega

theorem inWindow_iff (cap base p : Nat) : inWindow cap base p = true ↔ base ≤ p ∧ p < base + cap := by
  simp [inWindow]

theorem offsetGet_cons_of_ne {p q : Nat} {b : α} {rest : List α} (h : q ≠ p) :
    (⟨p, b :: rest⟩ : OffsetData α).get q = (⟨p + 1, rest⟩ : OffsetData α).get q := by
  simp only [OffsetData.get]
  by_cases hq : p + 1 ≤ q
  · rw [ite_eq_left (by omega), ite_eq_left hq]
    obtain ⟨d, rfl⟩ : ∃ d, q = p + 1 + d := ⟨q - (p + 1), by omega⟩
    simp only [show p + 1 + d - p = d + 1 by omega, show p + 1 + d - (p + 1) = d by omega,
      List.getElem?_cons_succ]
  · rw [ite_eq_right (by omega), ite_eq_right hq]

theorem offsetGet_cons_self (p : Nat) (b : α) (rest : List α) :
    (⟨p, b :: rest⟩ : OffsetData α).get p = some b := by
  simp [OffsetData.get]

/-- What a write leaves in the slot of an offset in the window: the byte
already there, else the segment's byte. -/
theorem writeFrom_at (cap base q : Nat) (hq : base ≤ q ∧ q < base + cap) :
    ∀ (cells : Nat → Option α) (p : Nat) (data : List α),
      writeFrom cap base cells p data (q % cap) =
        match cells (q % cap) with
        | some x => some x
        | none => (⟨p, data⟩ : OffsetData α).get q
  | cells, p, [] => by
    cases h : cells (q % cap) with
    | some x => simp [writeFrom, h]
    | none => simp [writeFrom, h, OffsetData.get]
  | cells, p, b :: rest => by
    simp only [writeFrom]
    rw [writeFrom_at cap base q hq _ (p + 1) rest]
    by_cases hw : inWindow cap base p && (cells (p % cap)).isNone
    · rw [ite_eq_left hw]
      have ⟨hin, hnone⟩ := Bool.and_eq_true_iff.mp hw
      have hin := (inWindow_iff cap base p).mp hin
      by_cases hqp : q = p
      · subst hqp
        simp only [setAt, ite_true]
        have : cells (q % cap) = none := Option.isNone_iff_eq_none.mp hnone
        rw [this, offsetGet_cons_self]
      · have hne : q % cap ≠ p % cap := fun h => hqp (eq_of_mod_eq hq hin h)
        simp only [setAt, ite_eq_right hne]
        cases cells (q % cap) with
        | some x => rfl
        | none => exact (offsetGet_cons_of_ne hqp).symm
    · rw [ite_eq_right hw]
      by_cases hqp : q = p
      · subst hqp
        have hin : inWindow cap base q = true := (inWindow_iff cap base q).mpr hq
        rw [hin, Bool.true_and] at hw
        cases h : cells (q % cap) with
        | some x => rfl
        | none => rw [h] at hw; simp at hw
      · cases cells (q % cap) with
        | some x => rfl
        | none => exact (offsetGet_cons_of_ne hqp).symm

/-- The byte-by-byte scan finds exactly the held bytes the segment changes. -/
theorem scanConflict_iff [DecidableEq α] (cap base : Nat) (cells : Nat → Option α) :
    ∀ (p : Nat) (data : List α), scanConflict cap base cells p data = true ↔
      ∃ q x y, (base ≤ q ∧ q < base + cap) ∧ cells (q % cap) = some x ∧
        (⟨p, data⟩ : OffsetData α).get q = some y ∧ x ≠ y
  | p, [] => by simp [scanConflict, OffsetData.get]
  | p, b :: rest => by
    simp only [scanConflict, Bool.or_eq_true, scanConflict_iff cap base cells (p + 1) rest]
    constructor
    · rintro (h | ⟨q, x, y, hq, hx, hy, hne⟩)
      · have ⟨hin, hc⟩ := Bool.and_eq_true_iff.mp h
        cases hcell : cells (p % cap) with
        | none => rw [hcell] at hc; cases hc
        | some a =>
          rw [hcell] at hc
          exact ⟨p, a, b, (inWindow_iff cap base p).mp hin, hcell, offsetGet_cons_self p b rest,
            of_decide_eq_true hc⟩
      · have hqp : q ≠ p := by
          intro e; subst e
          have := (OffsetData.get_some hy).1
          simp only at this
          omega
        exact ⟨q, x, y, hq, hx, by rw [offsetGet_cons_of_ne hqp]; exact hy, hne⟩
    · rintro ⟨q, x, y, hq, hx, hy, hne⟩
      by_cases hqp : q = p
      · subst hqp
        left
        rw [offsetGet_cons_self] at hy
        cases hy
        rw [Bool.and_eq_true_iff, inWindow_iff, hx]
        exact ⟨hq, decide_eq_true hne⟩
      · right
        exact ⟨q, x, y, hq, hx, by rw [← offsetGet_cons_of_ne hqp]; exact hy, hne⟩

/-- Clearing leaves every slot it does not reach as it was. -/
theorem clearFrom_of_not_mem (cap : Nat) :
    ∀ (cells : Nat → Option α) (p k r : Nat), ¬ (∃ i, i < k ∧ (p + i) % cap = r) →
      clearFrom cap cells p k r = cells r
  | _, _, 0, _, _ => rfl
  | cells, p, k + 1, r, h => by
    simp only [clearFrom]
    rw [clearFrom_of_not_mem cap _ (p + 1) k r (fun ⟨i, hi, he⟩ =>
      h ⟨i + 1, by omega, by rw [← he]; congr 1; omega⟩)]
    have hne : r ≠ p % cap := fun e => h ⟨0, by omega, by rw [e, Nat.add_zero]⟩
    simp [setAt, hne]

/-- Clearing empties every slot it reaches. -/
theorem clearFrom_of_mem (cap : Nat) :
    ∀ (cells : Nat → Option α) (p k r : Nat), (∃ i, i < k ∧ (p + i) % cap = r) →
      clearFrom cap cells p k r = none
  | _, _, 0, _, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | cells, p, k + 1, r, ⟨i, hi, he⟩ => by
    simp only [clearFrom]
    by_cases h0 : i = 0
    · subst h0
      rw [Nat.add_zero] at he
      subst he
      by_cases hrest : ∃ j, j < k ∧ (p + 1 + j) % cap = p % cap
      · exact clearFrom_of_mem cap _ (p + 1) k _ hrest
      · rw [clearFrom_of_not_mem cap _ (p + 1) k _ hrest]
        simp [setAt]
    · exact clearFrom_of_mem cap _ (p + 1) k r ⟨i - 1, by omega, by rw [← he]; congr 1; omega⟩

theorem runLen_le (f : Nat → Option α) : ∀ p n, runLen f p n ≤ n
  | _, 0 => Nat.le_refl _
  | p, n + 1 => by
    have := runLen_le f (p + 1) n
    simp only [runLen]
    split <;> omega

/-! ### The ring's view of each operation -/

namespace Ring

variable (cap : Nat)

theorem view_base (m : Ring α) : (m.view cap).base = m.base := rfl

theorem view_capacity (m : Ring α) : (m.view cap).capacity = cap := by
  simp [view, ReceiveBuffer.capacity, length_slotsFrom]

theorem view_readableLength (m : Ring α) :
    (m.view cap).readableLength = runLen (m.slot cap) m.base cap := by
  simp [view, readableLength, readable, runLen_eq]

theorem view_frontier (m : Ring α) :
    (m.view cap).frontier = m.base + runLen (m.slot cap) m.base cap := by
  simp [ReceiveBuffer.frontier, view_readableLength, view_base]

theorem view_rightEdge (m : Ring α) : (m.view cap).rightEdge = m.base + cap := by
  simp [ReceiveBuffer.rightEdge, view_capacity, view_base]

theorem view_get (m : Ring α) (p : Nat) :
    (m.view cap).get p = if inWindow cap m.base p then m.slot cap p else none := by
  unfold ReceiveBuffer.get
  simp only [view, getElem?_slotsFrom]
  by_cases hb : m.base ≤ p
  · by_cases hc : p - m.base < cap
    · rw [ite_eq_left hb, ite_eq_left hc, ite_eq_left ((inWindow_iff cap m.base p).mpr ⟨hb, by omega⟩)]
      simp [Nat.add_sub_cancel' hb]
    · rw [ite_eq_left hb, ite_eq_right hc]
      have : inWindow cap m.base p = false := by
        cases h : inWindow cap m.base p
        · rfl
        · have := (inWindow_iff cap m.base p).mp h; omega
      rw [this]; rfl
  · rw [ite_eq_right hb]
    have : inWindow cap m.base p = false := by
      cases h : inWindow cap m.base p
      · rfl
      · have := (inWindow_iff cap m.base p).mp h; omega
    rw [this]; rfl

theorem overflow_iff (m : Ring α) (x : Nat × List α) :
    (!x.2.isEmpty && decide (m.base + cap < x.1 + x.2.length)) = true ↔
      (m.view cap).Overflows ⟨x.1, x.2⟩ := by
  unfold ReceiveBuffer.Overflows OffsetData.stop
  rw [view_rightEdge]
  cases x.2 <;> simp

theorem conflict_iff [DecidableEq α] (m : Ring α) (x : Nat × List α) :
    scanConflict cap m.base m.cells x.1 x.2 = true ↔ (m.view cap).Conflicts ⟨x.1, x.2⟩ := by
  rw [scanConflict_iff]
  unfold ReceiveBuffer.Conflicts
  constructor
  · rintro ⟨q, a, b, hq, ha, hb, hne⟩
    refine ⟨q, a, b, ?_, hb, hne⟩
    rw [view_get, (inWindow_iff cap m.base q).mpr hq]
    exact ha
  · rintro ⟨q, a, b, ha, hb, hne⟩
    rw [view_get] at ha
    by_cases hw : inWindow cap m.base q = true
    · rw [ite_eq_left hw] at ha
      exact ⟨q, a, b, (inWindow_iff cap m.base q).mp hw, ha, hb, hne⟩
    · rw [ite_eq_right hw] at ha; cases ha

theorem view_write (m : Ring α) (x : Nat × List α) :
    (⟨m.base, writeFrom cap m.base m.cells x.1 x.2⟩ : Ring α).view cap =
      (m.view cap).store ⟨x.1, x.2⟩ := by
  unfold view
  simp only [ReceiveBuffer.store, ReceiveBuffer.mk.injEq, true_and]
  apply List.ext_getElem?
  intro j
  rw [getElem?_slotsFrom, List.getElem?_mapIdx, getElem?_slotsFrom]
  by_cases hj : j < cap
  · rw [ite_eq_left hj, ite_eq_left hj]
    simp only [Option.map_some, slot]
    exact congrArg some (writeFrom_at cap m.base (m.base + j) ⟨by omega, by omega⟩ _ _ _)
  · rw [ite_eq_right hj, ite_eq_right hj]; rfl

theorem view_take (m : Ring α) (n : Nat) :
    let k := min n (runLen (m.slot cap) m.base cap)
    collect (m.slot cap) m.base k = ((m.view cap).take n).1 ∧
      (⟨m.base + k, clearFrom cap m.cells m.base k⟩ : Ring α).view cap = ((m.view cap).take n).2 := by
  intro k
  have hrun := runLen_le (m.slot cap) m.base cap
  have hk : k ≤ runLen (m.slot cap) m.base cap := Nat.min_le_right _ _
  have hkk : min n (m.view cap).readableLength = k := by rw [view_readableLength]
  refine ⟨?_, ?_⟩
  · unfold ReceiveBuffer.take
    rw [hkk]
    simp only [readable, view]
    exact collect_eq _ _ _ _ (by omega)
  · unfold ReceiveBuffer.take
    rw [hkk]
    simp only [view, ReceiveBuffer.mk.injEq, true_and]
    apply List.ext_getElem?
    intro j
    rw [getElem?_slotsFrom, List.getElem?_append, List.length_drop, length_slotsFrom]
    by_cases hj : j < cap
    · rw [ite_eq_left hj]
      by_cases hlo : j < cap - k
      · rw [ite_eq_left hlo, List.getElem?_drop, getElem?_slotsFrom, ite_eq_left (by omega)]
        try simp only [slot]
        rw [clearFrom_of_not_mem cap _ _ _ _ ?_]
        · rw [Nat.add_assoc]
        · rintro ⟨i, hi, he⟩
          have := eq_of_mod_eq (cap := cap) (base := m.base) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he
          omega
      · rw [ite_eq_right hlo, List.getElem?_replicate, ite_eq_left (by omega)]
        try simp only [slot]
        rw [clearFrom_of_mem cap _ _ _ _ ⟨k + j - cap, by omega, ?_⟩]
        rw [show m.base + k + j = m.base + (k + j - cap) + cap by omega, Nat.add_mod_right]
    · rw [ite_eq_right hj, ite_eq_right (by omega), List.getElem?_replicate, ite_eq_right (by omega)]

end Ring

/-! ### The ring meets the buffer obligations -/

theorem RingBuffer.obligations [DecidableEq α] (cap : Nat) : ReceiveBuffer.Obligations (RingBuffer.impl α cap) where
  bound_large := by change 2 ^ 62 ≤ 2 ^ 63; decide
  segments_cover := fun s _ _ => ⟨(s.offset, s.data), rfl⟩
  choices_cover := by
    rintro ⟨c, o⟩
    refine ⟨(c = .refuse, o = .refuse), ?_⟩
    cases c <;> cases o <;> rfl
  create := by
    intro base h
    change base + cap ≤ 2 ^ 63 at h
    refine ⟨⟨base, fun _ => none⟩, ?_, ?_⟩
    · show Ring.create cap base = _
      unfold Ring.create
      rw [ite_eq_right (by unfold wordLimit; omega)]
      rfl
    · show (⟨base, slotsFrom (fun _ => none) base cap⟩ : ReceiveBuffer α) = ReceiveBuffer.empty cap base
      rw [slotsFrom_none]
      rfl
  capacity := fun s _ => Ring.view_capacity cap s
  insert := by
    intro c (m : Ring α) (x : Nat × List α) _ range srange
    change (Ring.view cap m).frontier + cap ≤ 2 ^ 63 at range
    change x.1 + x.2.length ≤ 2 ^ 63 at srange
    have hb : m.base ≤ (Ring.view cap m).frontier := (Ring.view cap m).base_le_frontier
    show ∃ r s', Ring.insert cap c m x = some (r, s') ∧
      match (Ring.view cap m).insert (choiceOf c) ⟨x.1, x.2⟩ with
      | .ok b => r = none ∧ Ring.view cap s' = b
      | .error e => r.map refusalOf = some e ∧ Ring.view cap s' = Ring.view cap m
    unfold Ring.insert ReceiveBuffer.insert
    rw [ite_eq_right (by unfold wordLimit; omega), ite_eq_right (by unfold wordLimit; omega)]
    obtain ⟨rc, ro⟩ := c
    have hov := Ring.overflow_iff cap m x
    have hcf := Ring.conflict_iff cap m x
    by_cases ho : ro = true ∧ (Ring.view cap m).Overflows ⟨x.1, x.2⟩
    · obtain ⟨rfl, hov'⟩ := ho
      have : (!x.2.isEmpty && decide (m.base + cap < x.1 + x.2.length)) = true := hov.mpr hov'
      rw [ite_eq_left (by simpa using this)]
      refine ⟨_, _, rfl, ?_⟩
      rw [ite_eq_left (show (choiceOf (rc, true)).overflow = .refuse ∧ _ from ⟨rfl, hov'⟩)]
      exact ⟨rfl, rfl⟩
    · have hno : ¬ ((ro && !x.2.isEmpty && decide (m.base + cap < x.1 + x.2.length)) = true) := by
        intro h
        apply ho
        rw [Bool.and_assoc, Bool.and_eq_true_iff] at h
        exact ⟨h.1, hov.mp h.2⟩
      rw [ite_eq_right hno]
      have hspec_o : ¬ ((choiceOf (rc, ro)).overflow = .refuse ∧ (Ring.view cap m).Overflows ⟨x.1, x.2⟩) := by
        rintro ⟨h1, h2⟩
        apply ho
        refine ⟨?_, h2⟩
        cases ro
        · simp [choiceOf] at h1
        · rfl
      rw [ite_eq_right hspec_o]
      by_cases hc : rc = true ∧ (Ring.view cap m).Conflicts ⟨x.1, x.2⟩
      · obtain ⟨rfl, hc'⟩ := hc
        rw [ite_eq_left (by simpa using hcf.mpr hc')]
        refine ⟨_, _, rfl, ?_⟩
        rw [ite_eq_left (show (choiceOf (true, ro)).conflict = .refuse ∧ _ from ⟨rfl, hc'⟩)]
        exact ⟨rfl, rfl⟩
      · have hnc : ¬ ((rc && scanConflict cap m.base m.cells x.1 x.2) = true) := by
          intro h
          rw [Bool.and_eq_true_iff] at h
          exact hc ⟨h.1, hcf.mp h.2⟩
        rw [ite_eq_right hnc]
        have hspec_c : ¬ ((choiceOf (rc, ro)).conflict = .refuse ∧ (Ring.view cap m).Conflicts ⟨x.1, x.2⟩) := by
          rintro ⟨h1, h2⟩
          apply hc
          refine ⟨?_, h2⟩
          cases rc
          · simp [choiceOf] at h1
          · rfl
        rw [ite_eq_right hspec_c]
        exact ⟨_, _, rfl, rfl, Ring.view_write cap m x⟩
  take := by
    intro (m : Ring α) n _ _ hn
    have ⟨h1, h2⟩ := Ring.view_take cap m n
    refine ⟨_, _, ?_, h1, h2⟩
    show Ring.take cap m n = _
    unfold Ring.take
    rw [ite_eq_right (by unfold wordLimit; omega)]
    rfl
  frontier := by
    intro (m : Ring α) _ range
    change (Ring.view cap m).frontier + cap ≤ 2 ^ 63 at range
    show Ring.frontier cap m = some (Ring.view cap m).frontier
    unfold Ring.frontier
    rw [Ring.view_frontier] at range ⊢
    rw [ite_eq_right (by unfold wordLimit; omega)]
  rightEdge := by
    intro (m : Ring α) _ range
    change (Ring.view cap m).frontier + cap ≤ 2 ^ 63 at range
    have hb : m.base ≤ (Ring.view cap m).frontier := (Ring.view cap m).base_le_frontier
    show Ring.rightEdge cap m = some (Ring.view cap m).rightEdge
    unfold Ring.rightEdge
    rw [Ring.view_rightEdge, ite_eq_right (by unfold wordLimit; omega)]
  window := by
    intro (m : Ring α) _ range
    change (Ring.view cap m).frontier + cap ≤ 2 ^ 63 at range
    have hb : m.base ≤ (Ring.view cap m).frontier := (Ring.view cap m).base_le_frontier
    show Ring.window cap m = some (Ring.view cap m).window
    unfold Ring.window ReceiveBuffer.window
    rw [Ring.view_rightEdge, Ring.view_frontier, ite_eq_right (by unfold wordLimit; omega)]
  get := by
    intro (m : Ring α) p _ _ hp
    change p < 2 ^ 63 at hp
    show ∃ o, Ring.get cap m p = some o ∧ Option.map id o = (Ring.view cap m).get p
    refine ⟨if inWindow cap m.base p then m.slot cap p else none, ?_, ?_⟩
    · unfold Ring.get
      rw [ite_eq_right (by unfold wordLimit; omega)]
    · rw [Ring.view_get, Option.map_id]; rfl

/-- With at least 4097 slots the ring meets RFC 9000 section 7.5 under the
span reading. -/
theorem RingBuffer.cryptoObligations [DecidableEq α] (cap : Nat) (h : cryptoMinimum + 1 ≤ cap) :
    ReceiveBuffer.CryptoObligations .span (RingBuffer.impl α cap) where
  toObligations := RingBuffer.obligations cap
  meetsCrypto := meetsCrypto_span cap h

/-! ## The credit account -/

/-- The account as the code keeps it: a 64-bit signed limit and a 64-bit
unsigned count. -/
structure Account where
  limit : Int
  used : Nat

/-- A 64-bit signed number. -/
def fitsI64 (x : Int) : Bool := decide (-(2 ^ 63 : Int) ≤ x) && decide (x < 2 ^ 63)

theorem fitsI64_of {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) : fitsI64 x = true := by
  unfold fitsI64
  rw [decide_eq_true h1, decide_eq_true h2]
  rfl

namespace Account

def view (a : Account) : Credit := ⟨a.limit, a.used⟩

/-- `limit - used`, failing outside 64-bit signed. -/
def avail (a : Account) : Option Int :=
  if fitsI64 (a.limit - a.used) then some (a.limit - a.used) else none

def create (l : Int) : Option Account := if fitsI64 l then some ⟨l, 0⟩ else none

def charge (a : Account) (n : Nat) : Option Account :=
  if wordLimit ≤ n ∨ wordLimit ≤ a.used + n then none else some ⟨a.limit, a.used + n⟩

def chargeTo (a : Account) (n : Nat) : Option Account :=
  if wordLimit ≤ n then none else some ⟨a.limit, if a.used < n then n else a.used⟩

def chargeStream (c t : Account) (n : Nat) : Option (Account × Account) :=
  if wordLimit ≤ n ∨ wordLimit ≤ c.used + (if t.used < n then n - t.used else 0) then none
  else some (⟨c.limit, c.used + (if t.used < n then n - t.used else 0)⟩,
    ⟨t.limit, if t.used < n then n else t.used⟩)

def raise (a : Account) (l : Nat) : Option Account :=
  if 2 ^ 63 ≤ l then none else some ⟨if a.limit < l then l else a.limit, a.used⟩

def setLimit (a : Account) (l : Int) : Option Account :=
  if fitsI64 l then some ⟨l, a.used⟩ else none

/-- Accepted (`true`) unless the window would pass `max`. The sum
`limit - used + more` and the new limit are checked for 64-bit overflow. -/
def grant (a : Account) (more max : Nat) : Option (Bool × Account) :=
  if 2 ^ 63 ≤ more ∨ 2 ^ 63 ≤ max then none
  else if fitsI64 (a.limit - a.used) && fitsI64 (a.limit - a.used + more) then
    if (max : Int) < a.limit - a.used + more then some (false, a)
    else if fitsI64 (a.limit + more) then some (true, ⟨a.limit + more, a.used⟩) else none
  else none

/-- Accepted (`true`) unless the window would pass `max`. The test is
`max + old < limit - used + new`, so neither side goes below -2^63. -/
def shift (a : Account) (old new max : Nat) : Option (Bool × Account) :=
  if 2 ^ 63 ≤ old ∨ 2 ^ 63 ≤ new ∨ 2 ^ 63 ≤ max then none
  else if fitsI64 (a.limit - a.used) && fitsI64 ((max : Int) + old) && fitsI64 (a.limit - a.used + new) then
    if (max : Int) + old < a.limit - a.used + new then some (false, a)
    else if fitsI64 (a.limit + new) && fitsI64 (a.limit + new - old) then
      some (true, ⟨a.limit + new - old, a.used⟩)
    else none
  else none

def usable (a : Account) : Option Nat := a.avail.map Int.toNat

def allows (a : Account) (n : Nat) : Option Bool :=
  if wordLimit ≤ n ∨ wordLimit ≤ a.used + n then none
  else some (decide (((a.used + n : Nat) : Int) ≤ a.limit))

def awaitsPositive (was windowUpdate : Bool) (a : Account) : Option Bool :=
  a.avail.map fun v => decide (v < 0) || (was && !(windowUpdate && decide (0 < v)))

/-- The reading is `true` for `EmptyEndStream.allowed`. -/
def maySend (a : Account) (reading held : Bool) (n : Nat) (last : Bool) : Option Bool :=
  if wordLimit ≤ n ∨ wordLimit ≤ a.used + n then none
  else a.avail.map fun v =>
    (!held && decide (((a.used + n : Nat) : Int) ≤ a.limit)) ||
      (reading && decide (n = 0) && last && decide (v ≤ 0))

def exceededBy (a : Account) (n : Nat) (last : Bool) : Option Bool :=
  if wordLimit ≤ n then none
  else a.avail.map fun v => !(decide (n = 0) && last) && decide (v < (n : Int))

def violated (a : Account) : Option Bool := some (decide (a.limit < a.used))

def readingOf (r : Bool) : Credit.EmptyEndStream := if r then .allowed else .blocked

end Account

/-- The account as an implementation. Limits and counts below 2^62 in
absolute value are representable. -/
def Account.impl : Credit.Implementation where
  Machine := Account
  ReadingInput := Bool
  bound := 2 ^ 62
  create := Account.create
  charge := Account.charge
  chargeTo := Account.chargeTo
  chargeStream := Account.chargeStream
  raise := Account.raise
  setLimit := Account.setLimit
  grant := Account.grant
  shift := Account.shift
  available := Account.avail
  usable := Account.usable
  allows := Account.allows
  awaitsPositive := Account.awaitsPositive
  maySend := Account.maySend
  exceededBy := Account.exceededBy
  violated := Account.violated
  view := Account.view
  reading := Account.readingOf

/-- What `Representable` says about an account, in plain numbers. -/
theorem Account.representable_iff (w : Credit) :
    Account.impl.Representable w ↔ -(2 ^ 62 : Int) < w.limit ∧ w.limit < 2 ^ 62 ∧ w.used < 2 ^ 62 := by
  unfold Credit.Implementation.Representable
  simp only [Account.impl]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩

/-- Within the representable range, `limit - used` never overflows. -/
theorem Account.avail_eq (a : Account) (h : Account.impl.Representable a.view) :
    a.avail = some a.view.available := by
  obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp h
  simp only [Account.view] at h1 h2 h3
  unfold Account.avail
  rw [ite_eq_left (fitsI64_of (by omega) (by omega))]
  rfl

section AccountFacts

variable (a : Account) (h1 : -(2 ^ 62 : Int) < a.limit) (h2 : a.limit < 2 ^ 62) (h3 : a.used < 2 ^ 62)
include h1 h2 h3

theorem Account.grant_spec (more max : Nat) (hmore : more < 2 ^ 62) (hmax : max < 2 ^ 62) :
    ∃ ok s', Account.grant a more max = some (ok, s') ∧
      match a.view.grant more max with
      | some w => ok = true ∧ s'.view = w
      | none => ok = false ∧ s'.view = a.view := by
  unfold Account.grant Credit.grant
  simp only [Account.view, Credit.available]
  rw [ite_eq_right (by omega), ite_eq_left (by
    rw [fitsI64_of (by omega) (by omega), fitsI64_of (by omega) (by omega)]; rfl)]
  by_cases hc : (max : Int) < a.limit - a.used + more
  · rw [ite_eq_left hc]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_left (fitsI64_of (by omega) (by omega))]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩

theorem Account.shift_spec (old new max : Nat) (hold : old < 2 ^ 62) (hnew : new < 2 ^ 62)
    (hmax : max < 2 ^ 62) :
    ∃ ok s', Account.shift a old new max = some (ok, s') ∧
      match a.view.shift old new max with
      | some w => ok = true ∧ s'.view = w
      | none => ok = false ∧ s'.view = a.view := by
  unfold Account.shift Credit.shift
  simp only [Account.view, Credit.available]
  rw [ite_eq_right (by omega), ite_eq_left (by
    rw [fitsI64_of (by omega) (by omega), fitsI64_of (by omega) (by omega),
      fitsI64_of (by omega) (by omega)]; rfl)]
  by_cases hc : (max : Int) < a.limit - a.used + new - old
  · rw [ite_eq_left (by omega)]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by
      rw [fitsI64_of (by omega) (by omega), fitsI64_of (by omega) (by omega)]; rfl)]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩

omit h1 h2 in
theorem Account.allows_spec (n : Nat) (hn : n < 2 ^ 62) :
    Account.allows a n = some (decide (a.view.Allows n)) := by
  unfold Account.allows
  rw [ite_eq_right (by unfold wordLimit; omega)]
  simp only [Account.view, Credit.Allows, Int.natCast_add]
  rfl

theorem Account.maySend_spec (c st : Bool) (n : Nat) (last : Bool) (hn : n < 2 ^ 62) :
    Account.maySend a c st n last = some (decide (a.view.MaySend (Account.readingOf c) st n last)) := by
  unfold Account.maySend Account.avail
  rw [ite_eq_right (by unfold wordLimit; omega), ite_eq_left (fitsI64_of (by omega) (by omega))]
  simp only [Option.map_some, Option.some.injEq]
  cases c <;> cases st <;> cases last <;>
    simp [Account.readingOf, Credit.MaySend, Credit.Allows, Credit.available, Account.view]

end AccountFacts

theorem Account.exceededBy_spec (a : Account) (n : Nat) (last : Bool) (hn : n < 2 ^ 62)
    (hav : a.avail = some a.view.available) :
    Account.exceededBy a n last = some (decide (a.view.ExceededBy n last)) := by
  unfold Account.exceededBy
  rw [ite_eq_right (by unfold wordLimit; omega), hav]
  simp only [Option.map_some, Option.some.injEq]
  cases last <;> simp [Credit.ExceededBy]

theorem Account.obligations : Credit.Obligations Account.impl where
  bound_large := by change 2 ^ 62 ≤ 2 ^ 62; exact Nat.le_refl _
  readings_cover := by
    intro c; cases c
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  create := by
    intro l h
    obtain ⟨h1, h2, _⟩ := (Account.representable_iff _).mp h
    change -(2 ^ 62 : Int) < l at h1
    change l < 2 ^ 62 at h2
    refine ⟨⟨l, 0⟩, ?_, rfl⟩
    show Account.create l = some ⟨l, 0⟩
    unfold Account.create
    rw [ite_eq_left (fitsI64_of (by omega) (by omega))]
  charge := by
    intro (a : Account) n _ _ h
    obtain ⟨_, _, h3⟩ := (Account.representable_iff _).mp h
    simp only [Account.impl, Account.view, Credit.charge] at h3
    refine ⟨⟨a.limit, a.used + n⟩, ?_, rfl⟩
    show Account.charge a n = some ⟨a.limit, a.used + n⟩
    unfold Account.charge
    rw [ite_eq_right (by unfold wordLimit; omega)]
  chargeTo := by
    intro (a : Account) n _ _ h
    obtain ⟨_, _, h3⟩ := (Account.representable_iff _).mp h
    simp only [Account.impl, Account.view, Credit.chargeTo] at h3
    refine ⟨⟨a.limit, if a.used < n then n else a.used⟩, ?_, ?_⟩
    · show Account.chargeTo a n = some ⟨a.limit, if a.used < n then n else a.used⟩
      unfold Account.chargeTo
      rw [ite_eq_right (by unfold wordLimit; omega)]
    · show (⟨a.limit, if a.used < n then n else a.used⟩ : Credit) = ⟨a.limit, max a.used n⟩
      rw [Nat.max_def]
      by_cases h : a.used < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h]; split <;> first | rfl | (congr 1; omega)
  chargeStream := by
    intro (c : Account) (t : Account) n _ _ _ _ hc ht
    obtain ⟨_, _, h3⟩ := (Account.representable_iff _).mp hc
    obtain ⟨_, _, h4⟩ := (Account.representable_iff _).mp ht
    simp only [Account.impl, Account.view, Credit.chargeStream, Credit.charge, Credit.chargeTo] at h3 h4
    have hd : (if t.used < n then n - t.used else 0) = n - t.used := by split <;> omega
    have hm : (if t.used < n then n else t.used) = max t.used n := by rw [Nat.max_def]; split <;> split <;> omega
    refine ⟨⟨c.limit, c.used + (n - t.used)⟩, ⟨t.limit, max t.used n⟩, ?_, rfl⟩
    show Account.chargeStream c t n = some (⟨c.limit, c.used + (n - t.used)⟩, ⟨t.limit, max t.used n⟩)
    unfold Account.chargeStream
    rw [hd, hm, ite_eq_right (by unfold wordLimit; omega)]
  raise := by
    intro (a : Account) l _ _ h
    obtain ⟨_, h2, _⟩ := (Account.representable_iff _).mp h
    simp only [Account.impl, Account.view, Credit.raise] at h2
    have hl : (l : Int) < 2 ^ 62 := by omega
    have hm : (if a.limit < l then (l : Int) else a.limit) = max a.limit l := by
      rw [Int.max_def]; split <;> split <;> omega
    refine ⟨⟨max a.limit l, a.used⟩, ?_, rfl⟩
    show Account.raise a l = some ⟨max a.limit l, a.used⟩
    unfold Account.raise
    rw [hm, ite_eq_right (by omega)]
  setLimit := by
    intro (a : Account) l _ _ h
    obtain ⟨h1, h2, _⟩ := (Account.representable_iff _).mp h
    simp only [Credit.setLimit] at h1 h2
    refine ⟨⟨l, a.used⟩, ?_, rfl⟩
    show Account.setLimit a l = some ⟨l, a.used⟩
    unfold Account.setLimit
    rw [ite_eq_left (fitsI64_of (by omega) (by omega))]
  grant := by
    intro (a : Account) more max _ hr hmore hmax
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.grant_spec a h1 h2 h3 more max hmore hmax
  shift := by
    intro (a : Account) old new max _ hr hold hnew hmax
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.shift_spec a h1 h2 h3 old new max hold hnew hmax
  available := fun a _ hr => Account.avail_eq a hr
  usable := by
    intro (a : Account) _ hr
    show Account.usable a = _
    unfold Account.usable
    rw [Account.avail_eq a hr]; rfl
  allows := by
    intro (a : Account) n _ hr hn
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.allows_spec a h3 n hn
  awaitsPositive := by
    intro was wu (a : Account) _ hr
    show Account.awaitsPositive was wu a = _
    unfold Account.awaitsPositive
    rw [Account.avail_eq a hr]; rfl
  maySend := by
    intro (a : Account) c st n last _ hr hn
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.maySend_spec a h1 h2 h3 c st n last hn
  exceededBy := by
    intro (a : Account) n last _ hr hn
    exact Account.exceededBy_spec a n last hn (Account.avail_eq a hr)
  violated := fun _ _ _ => rfl

/-! ## Runs: each engine does the work

Every run goes through the engines' own functions, from `create`, and is
checked by the kernel (`decide`). The buffer has 8 slots and starts at offset
100, so offset `p` lives in slot `p % 8` and the ring wraps inside the runs. -/

namespace Runs

/-- Keep the first copy and trim (the TCP choices). -/
def keep : Bool × Bool := (false, false)
/-- Refuse a conflict and refuse an overflow (QUIC's strict choices). -/
def strict : Bool × Bool := (true, true)

/-- Bytes 103 and 104 arrive before 100 to 102 (RFC 9293 section 3.10.7.4,
SHLD-31: held for later). The frontier stays at the gap; the reader gets
nothing yet. Then 100 to 102 arrive, the frontier moves past all five, and
the reader takes them in stream order (RFC 9000 section 2.2). The right edge
moves right by what was taken (RFC 9293 SHLD-14). -/
def reassemble : Option ((Option Bool × Option UInt8) × (Nat × List UInt8) × (Nat × List UInt8 × Nat) × (Nat × Nat)) := do
  let m ← Ring.create 8 100
  let (r, m) ← Ring.insert 8 keep m (103, [4, 5])
  let held ← Ring.get 8 m 103
  let f₁ ← Ring.frontier 8 m
  let (early, m) ← Ring.take 8 m 10
  let (_, m) ← Ring.insert 8 keep m (100, [1, 2, 3])
  let f₂ ← Ring.frontier 8 m
  let (out, m) ← Ring.take 8 m 10
  let f₃ ← Ring.frontier 8 m
  let e ← Ring.rightEdge 8 m
  let w ← Ring.window 8 m
  pure ((r, held), (f₁, early), (f₂, out, f₃), (e, w))

/-- Equality of `reassemble`'s first and third groups, so deciding the
run's equality searches one level at a time. -/
local instance : DecidableEq (Option Bool × Option UInt8) := inferInstance
local instance : DecidableEq (Nat × List UInt8 × Nat) := inferInstance

example : reassemble = some ((none, some 4), (100, []), (105, [1, 2, 3, 4, 5], 105), (113, 8)) := by decide

/-- After the first take the window is offsets 105 to 112, slots 1 to 7 and
0. Bytes 110 to 112 land in slots 6, 7 and 0, across the wrap; then 105 to
109 arrive and one take hands the reader all eight in order. A take of fewer
bytes than are readable takes just those (`min n readableLength`). -/
def wrap : Option (List UInt8 × List UInt8 × Nat × Nat) := do
  let m ← Ring.create 8 100
  let (_, m) ← Ring.insert 8 keep m (100, [0, 0, 0, 0, 0])
  let (_, m) ← Ring.take 8 m 5
  let (_, m) ← Ring.insert 8 keep m (110, [8, 9, 10])
  let (_, m) ← Ring.insert 8 keep m (105, [3, 4, 5, 6, 7])
  let (two, m) ← Ring.take 8 m 2
  let (rest, m) ← Ring.take 8 m (2 ^ 64 - 1)
  let f ← Ring.frontier 8 m
  let e ← Ring.rightEdge 8 m
  pure (two, rest, f, e)

example : wrap = some ([3, 4], [5, 6, 7, 8, 9, 10], 113, 121) := by decide

/-- A segment that reaches past the right edge (113): refused whole under
the strict choice, the buffer unchanged (RFC 9000 section 7.5 leaves the
reaction to QUIC); trimmed under the TCP choice, which keeps 110 to 112 and
drops 113 and 114 (RFC 9293 section 3.10.7.4). -/
def overflow : Option (Option Bool × Option UInt8 × Option Bool × Option UInt8 ×
    Option UInt8) := do
  let m ← Ring.create 8 100
  let (_, m) ← Ring.insert 8 keep m (100, [0, 0, 0, 0, 0])
  let (_, m) ← Ring.take 8 m 5
  let (r₁, m₁) ← Ring.insert 8 strict m (110, [1, 2, 3, 4, 5])
  let g₁ ← Ring.get 8 m₁ 110
  let (r₂, m₂) ← Ring.insert 8 keep m (110, [1, 2, 3, 4, 5])
  let g₂ ← Ring.get 8 m₂ 112
  let g₃ ← Ring.get 8 m₂ 113
  pure (r₁, g₁, r₂, g₂, g₃)

example : overflow = some (some true, none, none, some 3, none) := by decide

/-- A segment that changes a held byte (offset 103 holds 4, the segment says
7): refused under the strict choice (RFC 9000 section 2.2, PROTOCOL_VIOLATION
is QUIC's); under the TCP choice the first copy stays and the new byte at 105
goes in. -/
def conflict : Option (Option Bool × Option Bool × Option UInt8 × Option UInt8) := do
  let m ← Ring.create 8 100
  let (_, m) ← Ring.insert 8 keep m (103, [4])
  let (r₁, _) ← Ring.insert 8 strict m (103, [7, 0, 6])
  let (r₂, m₂) ← Ring.insert 8 keep m (103, [7, 0, 6])
  let g₁ ← Ring.get 8 m₂ 103
  let g₂ ← Ring.get 8 m₂ 105
  pure (r₁, r₂, g₁, g₂)

example : conflict = some (some false, none, some 4, some 6) := by decide

/-- The RFC 9113 section 6.9.2 example through the account: a 65,535-octet
window, 60 KB sent, SETTINGS lowers the initial window to 16 KB, and the
window is -44 KB. It is held back; nothing fits; the empty END_STREAM frame
may go under the 6.9.1 reading and not under the 6.9.2 one; a receiver would
not flag it. A WINDOW_UPDATE of 44 KB + 1 is accepted and releases the
window, and a one-octet frame may go again. -/
def settings : Option ((Bool × Int × Bool × Bool) × (Bool × Bool × Bool) × (Bool × Int × Bool × Bool)) := do
  let a ← Account.create 65535
  let a ← Account.charge a (60 * 1024)
  let (ok₁, a) ← Account.shift a 65535 (16 * 1024) (2 ^ 31 - 1)
  let v₁ ← Account.avail a
  let held ← Account.awaitsPositive false false a
  let fits ← Account.allows a 1
  let emptyAllowed ← Account.maySend a true held 0 true
  let emptyBlocked ← Account.maySend a false held 0 true
  let flagged ← Account.exceededBy a 0 true
  let (ok₂, a) ← Account.grant a (44 * 1024 + 1) (2 ^ 31 - 1)
  let v₂ ← Account.avail a
  let held₂ ← Account.awaitsPositive held true a
  let one ← Account.maySend a false held₂ 1 false
  pure ((ok₁, v₁, held, fits), (emptyAllowed, emptyBlocked, flagged), (ok₂, v₂, held₂, one))

example : settings = some ((true, -(44 * 1024), true, false), (true, false, false), (true, 1, false, true)) := by
  decide

/-- RFC 9113 section 6.9.1: a WINDOW_UPDATE that takes the window past
2^31 - 1 is refused and the account stays; one that reaches it exactly is
accepted. -/
def ceiling : Option (Bool × Int × Bool × Int) := do
  let a ← Account.create (2 ^ 31 - 2)
  let (ok₁, a) ← Account.grant a 2 (2 ^ 31 - 1)
  let v₁ ← Account.avail a
  let (ok₂, a) ← Account.grant a 1 (2 ^ 31 - 1)
  let v₂ ← Account.avail a
  pure (ok₁, v₁, ok₂, v₂)

example : ceiling = some (false, 2 ^ 31 - 2, true, 2 ^ 31 - 1) := by decide

/-- QUIC counting (RFC 9000 sections 4.1 and 19.10): a stream with a
500-byte limit on a connection with 1000. Data to offset 300 counts 300 on
both; data sent again up to 200 counts nothing; data to 600 passes the
stream limit, which is a violation, and the connection counts 600. A
MAX_DATA of 100 does not lower the connection limit; a TCP right edge taken
as it is can lower it, and the usable window is then 0 (RFC 9293 section
3.8.6). -/
def counting : Option ((Nat × Nat × Nat) × (Bool × Bool) × (Int × Nat)) := do
  let c ← Account.create 1000
  let t ← Account.create 500
  let (c, t) ← Account.chargeStream c t 300
  let (c, t) ← Account.chargeStream c t 200
  let afterResend := c.used
  let (c, t) ← Account.chargeStream c t 600
  let streamOver ← Account.violated t
  let connOver ← Account.violated c
  let c ← Account.raise c 100
  let lim := c.limit
  let c ← Account.setLimit c 400
  let u ← Account.usable c
  pure ((afterResend, c.used, t.used), (streamOver, connOver), (lim, u))

example : counting = some ((300, 600, 600), (true, false), (1000, 0)) := by decide

/-- RFC 9000 section 7.5 on the 4097-slot ring, with the strict choices and
the reader caught up at offset 0, byte 0 missing. The span reading requires
every frame that ends at most 4097 bytes past the missing byte; a frame
carrying offset 4096 is the farthest, and the ring holds it. A frame carrying
offset 4097 is not required, and it is refused for overflow. Then byte 0
arrives and the reader takes it. -/
def crypto : Option (Option Bool × Option Bool × List UInt8 × Option UInt8) := do
  let m ← Ring.create 4097 0
  let (r₁, m₁) ← Ring.insert 4097 strict m (4096, [7])
  let (r₂, _) ← Ring.insert 4097 strict m (4097, [7])
  let (_, m₁) ← Ring.insert 4097 strict m₁ (0, [1])
  let (out, m₁) ← Ring.take 4097 m₁ 10
  let g ← Ring.get 4097 m₁ 4096
  pure (r₁, r₂, out, g)

example : crypto = some (none, some true, [1], some 7) := by decide
example : CryptoReading.span.Requires (empty 4097 0 : ReceiveBuffer UInt8) ⟨4096, [7]⟩ := by decide
example : ¬ CryptoReading.span.Requires (empty 4097 0 : ReceiveBuffer UInt8) ⟨4097, [7]⟩ := by decide

/-- TCP: `chargeTo` counts the largest offset only. -/
example : ((Account.create 10).bind fun a => (Account.chargeTo a 7).bind fun a =>
    (Account.chargeTo a 4).map Account.used) = some 7 := by decide

end Runs

/-! ## All together -/

/-- One plain engine for each structure the byte-stream package asks for: a
4097-slot ring buffer of bytes that meets the buffer obligations and RFC 9000
section 7.5 under the span reading, ring buffers of every size that meet the
buffer obligations, an account in 64-bit arithmetic that meets the credit
obligations, and a byte-stream provider that meets the service laws. -/
theorem satisfiable :
    ReceiveBuffer.CryptoObligations .span (RingBuffer.impl UInt8 4097) ∧
      (∀ cap, ReceiveBuffer.Obligations (RingBuffer.impl UInt8 cap)) ∧
      Credit.Obligations Account.impl ∧
      Service.Obligations Service.Satisfiable.impl :=
  ⟨RingBuffer.cryptoObligations 4097 (by decide), fun cap => RingBuffer.obligations cap, Account.obligations,
    Service.Satisfiable.Provider.obligations⟩

#print axioms RingBuffer.obligations
#print axioms RingBuffer.cryptoObligations
#print axioms Account.obligations
#print axioms satisfiable

end ByteStream.Satisfiable
