import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `reply::first_answered`, the one place proofs read it

`first_answered` is the list position of the first lookup that `answered`
picks (within its deadline, a transmission the test picks, the reply's
question), or the lookup count when none does; a position whose slot is out
of range is passed over. `first_answered_effect` states a run as
`FirstAnsweredRun`: the position found, with every earlier position passed
over (`FirstAnsweredSkip`), or the count with every position passed over. It
is the only proof that unfolds `reply.first_answered` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {R S A L : Usize}

/-- The lookup at list position `j` is passed over: its slot is out of
range, or `answered` does not pick its row. -/
inductive FirstAnsweredSkip (octInst : message.Octets B) (lookups : slots.Slots (Pending S A) L)
    (now : U64) (route : Route) (msg : message.Message B R) (test : reply.Answers)
    (j : Usize) : Prop
  | outside {sl : Usize}
      (slot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) lookups j = ok sl)
      (big : ¬ sl < L) :
      FirstAnsweredSkip octInst lookups now route msg test j
  | unanswered {sl : Usize} {p : Pending S A}
      (slot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) lookups j = ok sl)
      (inL : sl < L) (read : Array.index_usize lookups.rows sl = ok p)
      (no : reply.answered octInst p now route msg test = ok false) :
      FirstAnsweredSkip octInst lookups now route msg test j

/-- What a run of `first_answered` answered: the first position whose lookup
`answered` picks, or the count when every position is passed over. -/
inductive FirstAnsweredRun (octInst : message.Octets B) (lookups : slots.Slots (Pending S A) L)
    (now : U64) (route : Route) (msg : message.Message B R) (test : reply.Answers) :
    Usize → Prop
  | found {pos sl : Usize} {p : Pending S A} (lt : pos < lookups.count)
      (before : ∀ j : Usize, j < pos → FirstAnsweredSkip octInst lookups now route msg test j)
      (slot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) lookups pos = ok sl)
      (inL : sl < L) (read : Array.index_usize lookups.rows sl = ok p)
      (yes : reply.answered octInst p now route msg test = ok true) :
      FirstAnsweredRun octInst lookups now route msg test pos
  | none
      (all : ∀ j : Usize, j < lookups.count →
        FirstAnsweredSkip octInst lookups now route msg test j) :
      FirstAnsweredRun octInst lookups now route msg test lookups.count

private theorem first_answered_next (pos count : Usize) (lt : pos < count) :
    ∃ pos1 : Usize, pos + 1#usize = ok pos1 ∧ pos1.val = pos.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem first_answered_below (j pos pos1 : Usize) (h1 : pos1.val = pos.val + 1)
    (hj : j < pos1) (hne : j ≠ pos) : j < pos := by
  have : j.val ≠ pos.val := fun h => hne (UScalar.eq_of_val_eq h)
  scalar_tac

/-- A position passed over: the loop goes on at the next one. -/
private theorem first_answered_loop_skip (octInst : message.Octets B)
    (lookups : slots.Slots (Pending S A) L) (now : U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) (pos pos1 : Usize)
    (lt : pos < lookups.count) (next : pos + 1#usize = ok pos1)
    (skip : FirstAnsweredSkip octInst lookups now route msg test pos) (r : Usize)
    (rest : reply.first_answered_loop octInst lookups.rows lookups.order lookups.count now route msg test
        lookups.count pos1 =
      ok r) :
    reply.first_answered_loop octInst lookups.rows lookups.order lookups.count now route msg test
        lookups.count pos = ok r := by
  cases skip with
  | outside slot big =>
    unfold reply.first_answered_loop
    simp only [lt, ↓reduceIte]
    rw [slot]
    simp only [big, bind_ok, bind_tc_ok, next, rest, ↓reduceIte]
  | unanswered slot inL read no =>
    unfold reply.first_answered_loop
    simp only [lt, ↓reduceIte]
    rw [slot]
    simp only [inL, read, no, bind_ok, bind_tc_ok, next, rest, Bool.false_eq_true, ↓reduceIte]

private theorem first_answered_of_found (octInst : message.Octets B)
    (lookups : slots.Slots (Pending S A) L) (now : U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) (r sl : Usize)
    (p : Pending S A) (lt : r < lookups.count)
    (slot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) lookups r = ok sl)
    (inL : sl < L) (read : Array.index_usize lookups.rows sl = ok p)
    (yes : reply.answered octInst p now route msg test = ok true) :
    ∀ (n : Nat) (pos : Usize), r.val - pos.val = n → pos ≤ r →
      (∀ j : Usize, pos ≤ j → j < r →
        FirstAnsweredSkip octInst lookups now route msg test j) →
      reply.first_answered_loop octInst lookups.rows lookups.order lookups.count now route msg test
        lookups.count pos =
        ok r := by
  intro n
  induction n with
  | zero =>
    intro pos hn hle _
    have hpos : pos = r := UScalar.eq_of_val_eq (by scalar_tac)
    subst hpos
    unfold reply.first_answered_loop
    simp only [lt, ↓reduceIte]
    rw [slot]
    simp only [inL, read, yes, bind_ok, bind_tc_ok, ↓reduceIte]
  | succ n ih =>
    intro pos hn hle skips
    have hlt : pos < r := by scalar_tac
    have hpc : pos < lookups.count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := first_answered_next pos lookups.count hpc
    apply first_answered_loop_skip octInst lookups now route msg test pos pos1 hpc next
      (skips pos (le_refl _) hlt)
    exact ih pos1 (by scalar_tac) (by scalar_tac)
      (fun j h1 h2 => skips j (by scalar_tac) h2)

private theorem first_answered_of_none (octInst : message.Octets B)
    (lookups : slots.Slots (Pending S A) L) (now : U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) :
    ∀ (n : Nat) (pos : Usize), lookups.count.val - pos.val = n →
      (∀ j : Usize, pos ≤ j → j < lookups.count →
        FirstAnsweredSkip octInst lookups now route msg test j) →
      reply.first_answered_loop octInst lookups.rows lookups.order lookups.count now route msg test
        lookups.count pos =
        ok lookups.count := by
  intro n
  induction n with
  | zero =>
    intro pos hn _
    have hge : ¬ pos < lookups.count := by scalar_tac
    unfold reply.first_answered_loop
    simp only [hge, ↓reduceIte]
  | succ n ih =>
    intro pos hn skips
    have hpc : pos < lookups.count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := first_answered_next pos lookups.count hpc
    apply first_answered_loop_skip octInst lookups now route msg test pos pos1 hpc next
      (skips pos (le_refl _) hpc)
    exact ih pos1 (by scalar_tac) (fun j h1 h2 => skips j (by scalar_tac) h2)

private theorem run_of_first_answered_loop (octInst : message.Octets B)
    (lookups : slots.Slots (Pending S A) L) (now : U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) (r : Usize) :
    ∀ (n : Nat) (pos : Usize), lookups.count.val - pos.val = n →
      (∀ j : Usize, j < pos →
        FirstAnsweredSkip octInst lookups now route msg test j) →
      reply.first_answered_loop octInst lookups.rows lookups.order lookups.count now route msg test
        lookups.count pos =
        ok r →
      FirstAnsweredRun octInst lookups now route msg test r := by
  intro n
  induction n with
  | zero =>
    intro pos hn skips h
    have hge : ¬ pos < lookups.count := by scalar_tac
    unfold reply.first_answered_loop at h
    simp only [hge, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .none (fun j hj => skips j (by scalar_tac))
  | succ n ih =>
    intro pos hn skips h
    have hpc : pos < lookups.count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := first_answered_next pos lookups.count hpc
    have more : ∀ j : Usize, j < pos1 →
        FirstAnsweredSkip octInst lookups now route msg test pos →
        FirstAnsweredSkip octInst lookups now route msg test j := by
      intro j hj here
      by_cases hjp : j = pos
      · rw [hjp]; exact here
      · exact skips j (first_answered_below j pos pos1 hv hj hjp)
    unfold reply.first_answered_loop at h
    simp only [hpc, ↓reduceIte] at h
    obtain ⟨sl, slot, h⟩ := bind_ok_inv h
    by_cases inL : sl < L
    · simp only [inL, ↓reduceIte] at h
      obtain ⟨p, read, h⟩ := bind_ok_inv h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        rw [← ok_inj h]
        exact .found hpc skips slot inL read hb
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, next, bind_ok, bind_tc_ok] at h
        exact ih pos1 (by scalar_tac)
          (fun j hj => more j hj (.unanswered slot inL read hb)) h
    · simp only [inL, ↓reduceIte, next, bind_ok, bind_tc_ok] at h
      exact ih pos1 (by scalar_tac) (fun j hj => more j hj (.outside slot inL)) h

private theorem first_answered_of_run {octInst : message.Octets B}
    {lookups : slots.Slots (Pending S A) L} {now : U64} {route : Route}
    {msg : message.Message B R} {test : reply.Answers} {r : Usize}
    (run : FirstAnsweredRun octInst lookups now route msg test r) :
    reply.first_answered octInst lookups now route msg test = ok r := by
  cases run with
  | found lt before slot inL read yes =>
    exact first_answered_of_found octInst lookups now route msg test _ _ _ lt slot inL
      read yes _ 0#usize rfl (by scalar_tac) (fun j _ h2 => before j h2)
  | none all =>
    exact first_answered_of_none octInst lookups now route msg test _ 0#usize rfl
      (fun j _ h2 => all j h2)

private theorem run_of_first_answered {octInst : message.Octets B}
    {lookups : slots.Slots (Pending S A) L} {now : U64} {route : Route}
    {msg : message.Message B R} {test : reply.Answers} {r : Usize}
    (h : reply.first_answered octInst lookups now route msg test = ok r) :
    FirstAnsweredRun octInst lookups now route msg test r := by
  exact run_of_first_answered_loop octInst lookups now route msg test r _ 0#usize rfl
    (fun j hj => absurd hj (by scalar_tac)) h

/-- The effect lemma of `reply::first_answered`. -/
theorem first_answered_effect (octInst : message.Octets B)
    (lookups : slots.Slots (Pending S A) L) (now : U64) (route : Route)
    (msg : message.Message B R) (test : reply.Answers) (r : Usize) :
    reply.first_answered octInst lookups now route msg test = ok r ↔
      FirstAnsweredRun octInst lookups now route msg test r :=
  ⟨run_of_first_answered, first_answered_of_run⟩

end DnsEffect.Reply
