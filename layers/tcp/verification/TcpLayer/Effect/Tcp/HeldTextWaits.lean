import FictionetLayerTcp.Groups.Tcp_held_text_waits_loop
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::held_text_waits`, the one place proofs read it

A poll that ends before every connection was asked starts the wait of the text it left: each row that owes a
segment goes to the time of the call and waits from there (`heldRow`). This is the only file that unfolds the
call and its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type}

/-- The row the walk leaves at the time `clock`. -/
def heldRow (clock : U64) (row : conn.Conn B E) : conn.Conn B E :=
  if row.owes then waitedRow { row with now := if clock > row.now then clock else row.now } else row

/-- The walk moves the row's clock forward, and its persist timer to an earlier time, only past the SYN. -/
theorem heldRow_shape (clock : U64) (row : conn.Conn B E) :
    ∃ now persist wake, row.now.val ≤ now.val ∧
      heldRow clock row =
        { row with now, incarnation.timers := { row.incarnation.timers with persist, wake } } ∧
      (persist = row.incarnation.timers.persist ∨
        row.incarnation.send.una > row.incarnation.send.iss ∧ persist < row.incarnation.timers.persist) := by
  unfold heldRow
  split
  · have later : row.now.val ≤ (if clock > row.now then clock else row.now).val := by
      split
      · exact Nat.le_of_lt ‹_›
      · exact le_rfl
    rcases waitTimers_cases { row with now := if clock > row.now then clock else row.now } with
      same | ⟨-, synced, sooner, moved⟩
    · exact ⟨_, row.incarnation.timers.persist, row.incarnation.timers.wake, later, by rw [waitedRow, same], .inl rfl⟩
    · exact ⟨_, _, _, later, by rw [waitedRow, moved], .inr ⟨synced, sooner⟩⟩
  · exact ⟨row.now, row.incarnation.timers.persist, row.incarnation.timers.wake, le_rfl, rfl, .inl rfl⟩

variable (mem : memory.Memory M B E R O)

/-- One turn of the walk writes the row at `i` back. -/
inductive HeldTextStep (clock : U64) (i : Usize) (rows : R) : R → Prop
  | read {slot : Option (conn.Conn B E)} {back : Option (conn.Conn B E) → R}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (slot, back)) :
      HeldTextStep clock i rows (back (slot.map (heldRow clock)))

private theorem held_text_waits_loop_effect (clock : U64) (count start : Usize) (rows out : R) :
    Tcp.held_text_waits_loop mem rows clock count start = ok out ↔
      Loop.LoopFold count (HeldTextStep mem clock) start rows out := by
  refine Loop.loopFold_iff (fun rows i => Tcp.held_text_waits_loop mem rows clock count i)
    count (HeldTextStep mem clock) (fun rows i result past => ?_) (fun rows i next result below inc => ?_) start rows out
  · rw [Tcp.held_text_waits_loop.eq_def]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · rw [Tcp.held_text_waits_loop.eq_def]
    simp only [show i < count from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨slot, back, read, run⟩ := Library.bind_pair_ok_inv run
      refine ⟨_, .read read, ?_⟩
      cases slot with
      | none => simpa only [Option.map_none, bind_ok, inc] using run
      | some row =>
        cases owes : row.owes <;>
          simpa only [Option.map_some, heldRow, owes, Bool.false_eq_true, ↓reduceIte, ← apply_ite Result.ok, bind_ok,
            start_wait_eq, inc] using run
    · rintro ⟨_, ⟨read⟩, rest⟩
      rw [read, Library.bind_ok_pair]
      rename_i slot back
      cases slot with
      | none => simpa only [Option.map_none, bind_ok, inc] using rest
      | some row =>
        cases owes : row.owes <;>
          simpa only [Option.map_some, heldRow, owes, Bool.false_eq_true, ↓reduceIte, ← apply_ite Result.ok, bind_ok,
            start_wait_eq, inc] using rest

/-- The call at the time `now`: nothing with no text left untimed, else the clock's step and the walk of the rows. -/
inductive HeldTextWaits (now : U64) (s : Tcp M B E R O) : Tcp M B E R O → Prop
  | timed (timed : s.text_untimed = false) : HeldTextWaits now s s
  | walk (untimed : s.text_untimed = true) {count : Usize}
      (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) {rows : R}
      (walk : Loop.LoopFold count (HeldTextStep mem (TcpLayerStepClock.effNow s now)) 0#usize s.rows rows) :
      HeldTextWaits now s { s with text_untimed := false, clock := TcpLayerStepClock.effNow s now, rows }

theorem held_text_waits_effect {s s' : Tcp M B E R O} {now : U64} :
    Tcp.held_text_waits mem s now = ok s' ↔ HeldTextWaits mem now s s' := by
  unfold Tcp.held_text_waits
  cases untimed : s.text_untimed with
  | false => 
    exact ⟨fun run => Library.ok_inj run ▸ .timed untimed, fun
      | .timed _ => rfl
      | .walk marked .. => nomatch untimed.symm.trans marked⟩
  | true =>
    rw [ite_eq_left rfl, TcpLayerStepClock.step_clock_eq, Library.bind_ok_pair, TcpLayerStepClock.stepped_eq]
    constructor
    · intro run
      obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
      obtain ⟨rows, walk, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact .walk untimed counted ((held_text_waits_loop_effect mem _ count _ _ _).mp walk)
    · rintro (timed | ⟨_, counted, walk⟩)
      · exact nomatch untimed.symm.trans timed
      · simp only [counted, bind_ok]
        change (do
          let rows ← Tcp.held_text_waits_loop mem s.rows (TcpLayerStepClock.effNow s now) _ 0#usize
          _) = _
        rw [(held_text_waits_loop_effect mem _ _ _ _ _).mpr walk, bind_tc_ok]
        rfl

/-- The lesson for IP stays. -/
theorem HeldTextWaits.too_big {s s' : Tcp M B E R O} {now : U64} (ran : HeldTextWaits mem now s s') :
    s'.too_big = s.too_big := by
  cases ran <;> rfl

end TcpEffect
