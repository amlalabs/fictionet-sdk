import FictionetLayerTcp.Groups.Tcp_choose_len_loop0
import Library

/-! Read one iteration of `Tcp.choose_len_loop0` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The active span ends at the row count before wrapping and at the starting
row afterward. -/
def Tcp.chooseLenEnd (count start cursor : Nat) : Nat :=
  if cursor < start then start else count

/-- The active-span cursor gives the same next row and stop decision as the
circular cursor. The updated span is determined by the next row. -/
theorem Tcp.chooseLenAdvance_same (count start cursor : Nat)
    (startInBounds : start < count) :
    let boundary := Tcp.chooseLenEnd count start cursor
    let next := cursor + 1
    let before := if next = count then 0 else next
    let after := if next = boundary then 0 else next
    let endAfter := if next = boundary then start else boundary
    (next = boundary ∧ (boundary = start ∨ start = 0) ↔ before = start) ∧
      (before ≠ start → after = before ∧ endAfter = Tcp.chooseLenEnd count start after) := by
  dsimp only [Tcp.chooseLenEnd]
  split_ifs <;> omega

def Tcp.chooseLenBoundary (count start cursor : Usize) : Usize :=
  if cursor.val < start.val then start else count

private theorem sameSlot (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem boundaryVal (count start cursor : Usize) :
    (Tcp.chooseLenBoundary count start cursor).val = Tcp.chooseLenEnd count.val start.val cursor.val := by
  unfold Tcp.chooseLenBoundary Tcp.chooseLenEnd
  split <;> rfl

private theorem readAdvance (count start cursor next : Usize) (hs : start.val < count.val)
    (advance : next.val = cursor.val + 1) :
    let boundary := Tcp.chooseLenBoundary count start cursor
    let before := if next = count then 0#usize else next
    let after := if next = boundary then 0#usize else next
    let boundaryAfter := if next = boundary then start else boundary
    (next = boundary ∧ (boundary = start ∨ start = 0#usize) ↔ before = start) ∧
      (before ≠ start → after = before ∧ boundaryAfter = Tcp.chooseLenBoundary count start after) := by
  dsimp only
  have ifVal (p : Prop) [Decidable p] (x y : Usize) :
      (if p then x else y).val = if p then x.val else y.val := by
    split <;> rfl
  simpa only [Ne, sameSlot, ifVal, boundaryVal, advance, show (0#usize : Usize).val = 0 from rfl]
    using Tcp.chooseLenAdvance_same count.val start.val cursor.val hs

section

variable {M B R S O : Type}

/-- Read the scan result as its selected length and the host after settling its preparation. -/
def Tcp.readChooseLen (run : Result (Tcp M B R S O × Option Usize)) :
    Result (Option Usize × Tcp M B R S O) := do
  let (s, chosen) ← run
  match chosen with
  | none => ok (none, { s with prepared := Prepared.Nothing })
  | some _ => ok (chosen, s)

theorem Tcp.readChooseLen_eq (run : Result (Tcp M B R S O × Option Usize)) :
    Tcp.readChooseLen run = (do
      let (s, chosen) ← run
      if core.option.Option.is_some chosen then ok (chosen, s)
      else ok (none, { s with prepared := Prepared.Nothing })) := by
  unfold Tcp.readChooseLen
  congr 1
  funext output
  rcases output with ⟨s, _ | chosen⟩ <;> rfl

@[simp] theorem Tcp.chooseLenBoundary_self (count start : Usize) :
    Tcp.chooseLenBoundary count start start = count := by
  simp [Tcp.chooseLenBoundary]

/-- Read the first translated span walk through its circular cursor. -/
def Tcp.chooseLenWalk₀ (mem : memory.Memory M B R S O) (now : U64)
    (s : Tcp M B R S O) (count start cursor : Usize) : Result (Option Usize × Tcp M B R S O) :=
  Tcp.readChooseLen (fictionet_layer_tcp.Tcp.choose_len_loop0 mem now s start cursor
    (Tcp.chooseLenBoundary count start cursor))

/-- Read the second translated span walk through its circular cursor. -/
def Tcp.chooseLenWalk₁ (mem : memory.Memory M B R S O) (now : U64)
    (s : Tcp M B R S O) (count start cursor : Usize) : Result (Option Usize × Tcp M B R S O) :=
  Tcp.readChooseLen (fictionet_layer_tcp.Tcp.choose_len_loop1 mem now s start cursor
    (Tcp.chooseLenBoundary count start cursor))

theorem Tcp.readChooseLen_step (mem : memory.Memory M B R S O) (now : U64)
    (s : Tcp M B R S O) (count start cursor : Usize)
    (hs : start.val < count.val) (hc : cursor.val < count.val)
    (walk : Tcp M B R S O → Usize → Usize → Result (Tcp M B R S O × Option Usize))
    (unfoldWalk : ∀ state index boundary, walk state index boundary = (do
      let (chosen, state') ← Tcp.offer mem state index now
      match chosen with
      | none =>
        let next ← index + 1#usize
        if next = boundary then
          if boundary = start then ok (state', none)
          else if start = 0#usize then ok (state', none)
          else walk state' 0#usize start
        else walk state' next boundary
      | some _ => ok (state', chosen))) :
    Tcp.readChooseLen (walk s cursor (Tcp.chooseLenBoundary count start cursor)) = (do
      let (chosen, state') ← Tcp.offer mem s cursor now
      match chosen with
      | none =>
        let next ← cursor + 1#usize
        let nextCursor ← if next = count then ok 0#usize else ok next
        if nextCursor = start then ok (none, { state' with prepared := Prepared.Nothing })
        else Tcp.readChooseLen (walk state' nextCursor (Tcp.chooseLenBoundary count start nextCursor))
      | some _ => ok (chosen, state')) := by
  rw [unfoldWalk]
  unfold Tcp.readChooseLen
  rw [Std.bind_assoc]
  congr 1
  funext chosen
  rcases chosen with ⟨_ | len, state'⟩
  · have fits : cursor.val + (1#usize : Usize).val ≤ Usize.max := by
      have := count.hmax
      scalar_tac
    obtain ⟨next, nextRun, nextVal⟩ := Library.ok_of_spec (Usize.add_spec fits)
    have ⟨stops, reuses⟩ := readAdvance count start cursor next hs (by simpa using nextVal)
    let boundary := Tcp.chooseLenBoundary count start cursor
    let before := if next = count then 0#usize else next
    change (next = boundary ∧ (boundary = start ∨ start = 0#usize) ↔ before = start) at stops
    simp only [nextRun, bind_ok, Std.uncurry_apply_pair]
    have nextRun' : (if next = count then ok 0#usize else ok next) = ok before := by
      unfold before
      split <;> rfl
    rw [nextRun', bind_ok]
    by_cases hit : next = boundary
    · rw [ite_eq_left hit]
      by_cases wraps : boundary = start ∨ start = 0#usize
      · have done := stops.mp ⟨hit, wraps⟩
        rw [ite_eq_left done]
        rcases wraps with endpoint | zero
        · rw [ite_eq_left endpoint]
          simp only [bind_ok, Std.uncurry_apply_pair]
        · rw [ite_eq_left zero, ite_self]
          simp only [bind_ok, Std.uncurry_apply_pair]
      · have more : before ≠ start := fun h => wraps (stops.mpr h).2
        have ⟨cursorEq, boundEq⟩ := reuses more
        change (if next = boundary then 0#usize else next) = before at cursorEq
        change (if next = boundary then start else boundary) =
          Tcp.chooseLenBoundary count start (if next = boundary then 0#usize else next) at boundEq
        rw [ite_eq_left hit] at cursorEq
        simp only [ite_eq_left hit] at boundEq
        have continuation : walk state' 0#usize start =
            walk state' before (Tcp.chooseLenBoundary count start before) :=
          congrArg₂ (walk state') cursorEq
            (boundEq.trans (congrArg (Tcp.chooseLenBoundary count start) cursorEq))
        rw [ite_eq_right (fun h => wraps (Or.inl h)), ite_eq_right (fun h => wraps (Or.inr h)),
          ite_eq_right more, continuation]
    · have more : before ≠ start := fun h => hit (stops.mpr h).1
      have ⟨cursorEq, boundEq⟩ := reuses more
      change (if next = boundary then 0#usize else next) = before at cursorEq
      change (if next = boundary then start else boundary) =
        Tcp.chooseLenBoundary count start (if next = boundary then 0#usize else next) at boundEq
      rw [ite_eq_right hit] at cursorEq
      simp only [ite_eq_right hit] at boundEq
      have continuation : walk state' next boundary =
          walk state' before (Tcp.chooseLenBoundary count start before) :=
        congrArg₂ (walk state') cursorEq
          (boundEq.trans (congrArg (Tcp.chooseLenBoundary count start) cursorEq))
      rw [ite_eq_right hit, ite_eq_right more, continuation]
  · simp [Std.uncurry_apply_pair]

theorem Tcp.choose_len_loop0_eq (mem : memory.Memory M B R S O) (now : U64) (s : Tcp M B R S O)
    (count start cursor : Usize) (hs : start.val < count.val) (hc : cursor.val < count.val) :
    Tcp.chooseLenWalk₀ mem now s count start cursor = (do
      let (chosen, state') ← Tcp.offer mem s cursor now
      match chosen with
      | none =>
        let next ← cursor + 1#usize
        let nextCursor ← if next = count then ok 0#usize else ok next
        if nextCursor = start then ok (none, { state' with prepared := Prepared.Nothing })
        else Tcp.chooseLenWalk₀ mem now state' count start nextCursor
      | some _ => ok (chosen, state')) :=
  Tcp.readChooseLen_step mem now s count start cursor hs hc
    (fun state index boundary => fictionet_layer_tcp.Tcp.choose_len_loop0 mem now state start index boundary)
    (fun state index boundary => fictionet_layer_tcp.Tcp.choose_len_loop0.eq_def mem now state start index boundary)

end

/-- Remaining slots to visit in a circular walk over `count` rows starting at
`start`, currently at `at` (inclusive). -/
def Tcp.chooseLenRem (count start «at» : Std.Usize) : Nat :=
  if «at».val < start.val then start.val - «at».val else count.val - «at».val + start.val

/-- Number of rows already visited before `at` in a circular walk over `count`
rows starting at `start`. -/
def Tcp.chooseLenSeen (count start «at» : Std.Usize) : Nat :=
  if start.val ≤ «at».val then «at».val - start.val else count.val - start.val + «at».val

theorem Tcp.chooseLenRem_self {count start : Std.Usize} (h : start.val < count.val) :
    Tcp.chooseLenRem count start start = count.val := by
  unfold Tcp.chooseLenRem
  simp only [Nat.lt_irrefl, ↓reduceIte]
  omega

theorem Tcp.chooseLenSeen_self (count start : Std.Usize) :
    Tcp.chooseLenSeen count start start = 0 := by
  unfold Tcp.chooseLenSeen
  simp

theorem Tcp.chooseLenRem_add_seen {count start «at» : Std.Usize}
    (hs : start.val < count.val) (ha : «at».val < count.val) :
    Tcp.chooseLenRem count start «at» + Tcp.chooseLenSeen count start «at» = count.val := by
  unfold Tcp.chooseLenRem Tcp.chooseLenSeen
  split <;> split <;> omega

theorem Tcp.chooseLenRem_pos {count start «at» : Std.Usize}
    (_hs : start.val < count.val) (ha : «at».val < count.val) :
    0 < Tcp.chooseLenRem count start «at» := by
  unfold Tcp.chooseLenRem
  split <;> omega

theorem Tcp.chooseLenStep_next {count start «at» at1 at2 : Std.Usize}
    (hs : start.val < count.val) (ha : «at».val < count.val)
    (h1 : at1.val = «at».val + 1)
    (h2 : (if at1 = count then ok 0#usize else ok at1) = ok at2) :
    at2.val < count.val ∧
    at2.val = («at».val + 1) % count.val ∧
    (at2 = start ↔ Tcp.chooseLenRem count start «at» = 1) ∧
    (at2 ≠ start → Tcp.chooseLenRem count start at2 = Tcp.chooseLenRem count start «at» - 1) ∧
    (at2 ≠ start → Tcp.chooseLenSeen count start at2 = Tcp.chooseLenSeen count start «at» + 1) := by
  have hat2 : at2 = if at1 = count then 0#usize else at1 := by
    split at h2
    · rename_i heq; simp only [heq, ↓reduceIte]; simp only [ok.injEq] at h2; exact h2.symm
    · rename_i hne; simp only [hne, ↓reduceIte]; simp only [ok.injEq] at h2; exact h2.symm
  subst hat2
  by_cases heq : at1 = count
  · have hv : «at».val + 1 = count.val := by rw [← h1, heq]
    simp only [heq, ↓reduceIte]
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    refine ⟨by omega, by rw [hv, Nat.mod_self, h0], ?_, ?_, ?_⟩
    · constructor
      · intro hst
        have : start.val = 0 := by rw [← hst]; exact h0
        unfold Tcp.chooseLenRem; split <;> omega
      · intro hrem
        unfold Tcp.chooseLenRem at hrem
        split at hrem <;> [omega; exact UScalar.eq_of_val_eq (by omega)]
    · intro hne
      have hs0 : start.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by rw [h0, h]))
      unfold Tcp.chooseLenRem
      simp only [h0]
      split
      · split <;> omega
      · omega
    · intro hne
      have hs0 : start.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by rw [h0, h]))
      unfold Tcp.chooseLenSeen
      simp only [h0]
      split
      · omega
      · split <;> omega
  · have hv : «at».val + 1 < count.val := by
      have : at1.val ≠ count.val := fun h => heq (UScalar.eq_of_val_eq h)
      omega
    simp only [heq, ↓reduceIte]
    refine ⟨by omega, by rw [h1, Nat.mod_eq_of_lt hv], ?_, ?_, ?_⟩
    · constructor
      · intro hst
        have : «at».val + 1 = start.val := by rw [← h1, hst]
        unfold Tcp.chooseLenRem
        split <;> omega
      · intro hrem
        unfold Tcp.chooseLenRem at hrem
        split at hrem <;> [exact UScalar.eq_of_val_eq (by omega); omega]
    · intro hne
      have hne' : «at».val + 1 ≠ start.val := fun h => hne (UScalar.eq_of_val_eq (by rw [h1, h]))
      unfold Tcp.chooseLenRem
      rw [h1]
      split <;> split <;> omega
    · intro hne
      have hne' : «at».val + 1 ≠ start.val := fun h => hne (UScalar.eq_of_val_eq (by rw [h1, h]))
      unfold Tcp.chooseLenSeen
      rw [h1]
      split <;> split <;> omega

theorem Tcp.chooseLenStart_lt {turn count start : Std.Usize}
    (hpos : count > 0#usize)
    (hstart : (if turn < count then ok turn else ok 0#usize) = ok start) :
    start.val < count.val := by
  have hpos' : 0 < count.val := hpos
  split at hstart
  · rename_i hlt; have hlt' : turn.val < count.val := hlt; simp only [ok.injEq] at hstart; rw [← hstart]; exact hlt'
  · simp only [ok.injEq] at hstart; rw [← hstart]; exact hpos'

end TcpEffect
