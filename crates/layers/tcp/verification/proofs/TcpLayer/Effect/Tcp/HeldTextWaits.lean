import FictionetLayerTcp.Groups.Tcp_held_text_waits_loop
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.SynUnsent

/-! # `Tcp::held_text_waits`, the one place proofs read it

A poll that ends before every connection was asked starts the wait of what the calls of the application left: each
row that owes a segment goes to the time of the call. Its SYN gets a number if it has none, and its text waits from
there (`HeldRow`). This is the only file that unfolds the call and its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type}

/-- The row at the time `clock`, if that is later than its own. -/
abbrev clockedRow (clock : U64) (row : conn.Conn B E) : conn.Conn B E :=
  { row with now := if clock > row.now then clock else row.now }

theorem clockedRow_later (clock : U64) (row : conn.Conn B E) : row.now.val ≤ (clockedRow clock row).now.val := by
  show row.now.val ≤ (if clock > row.now then clock else row.now).val
  split
  · exact Nat.le_of_lt ‹_›
  · exact le_rfl

theorem clockedRow_now {clock : U64} {row : conn.Conn B E} (behind : row.now.val ≤ clock.val) :
    (clockedRow clock row).now.val = clock.val := by
  show (if clock > row.now then clock else row.now).val = clock.val
  split
  · rfl
  · exact Nat.le_antisymm behind (Nat.le_of_not_lt ‹_›)

variable (mem : memory.Memory M B E R O)

/-- The row the walk leaves at the time `clock`. -/
inductive HeldRow (key : Array U8 32#usize) (micros clock : U64) (row : conn.Conn B E) : conn.Conn B E → Prop
  | still (quiet : row.owes = false) : HeldRow key micros clock row row
  | waits (owes : row.owes = true) (numbered : synUnsent row = false) :
      HeldRow key micros clock row (waitedRow (clockedRow clock row))
  | opens (owes : row.owes = true) (due : synUnsent row = true) {seated : conn.Conn B E}
      (seat : seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (clockedRow clock row)
        key micros clock = ok seated) :
      HeldRow key micros clock row seated

/-- `start_wait` moves the persist timer only to an earlier time, and only past the SYN. -/
theorem waitedRow_shape (row : conn.Conn B E) : ∃ persist wake,
    waitedRow row = { row with incarnation.timers := { row.incarnation.timers with persist, wake } } ∧
      (persist = row.incarnation.timers.persist ∨
        row.incarnation.send.una > row.incarnation.send.iss ∧ persist < row.incarnation.timers.persist) := by
  unfold waitedRow
  rcases waitTimers_cases row with same | ⟨-, synced, sooner, moved⟩
  · exact ⟨_, row.incarnation.timers.wake, by rw [same], .inl rfl⟩
  · exact ⟨_, _, by rw [moved], .inr ⟨synced, sooner⟩⟩

variable {mem} {key : Array U8 32#usize} {micros clock : U64} {row next : conn.Conn B E}

/-- `start_wait` leaves a row whose SYN just got its number. -/
theorem waitedRow_seated (seat : seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros clock = ok next) : waitedRow next = next := by
  rw [seat_syn_iss_eq] at seat
  obtain ⟨_, _, seat⟩ := Library.bind_ok_inv seat
  obtain ⟨_, _, seat⟩ := Library.bind_ok_inv seat
  obtain ⟨_, ran, seat⟩ := Library.bind_ok_inv seat
  obtain rfl := Library.ok_inj seat
  rw [waitedRow, (waitTimers_cases _).resolve_right]
  rintro ⟨-, synced, -⟩
  cases (seat_iss_effect ..).mp ran <;> exact Nat.lt_irrefl _ synced

/-- A turn of the walk writes the row's clock and timers, and the number of its SYN. -/
theorem HeldRow.frame (held : HeldRow mem key micros clock row next) :
    ∃ now persist wake send congestion isn isn_chosen_at send_cold, row.now.val ≤ now.val ∧
      persist.val ≤ row.incarnation.timers.persist.val ∧
      next = { row with
        now
        incarnation := { row.incarnation with
          timers := { row.incarnation.timers with persist, wake }
          send, congestion, isn, isn_chosen_at, send_cold } } := by
  cases held with
  | still => exact ⟨_, _, _, _, _, _, _, _, le_rfl, le_rfl, rfl⟩
  | waits =>
    obtain ⟨_, _, shape, sooner⟩ := waitedRow_shape (clockedRow clock row)
    exact ⟨_, _, _, _, _, _, _, _, clockedRow_later clock row, sooner.elim (·.symm ▸ le_rfl) (Nat.le_of_lt ·.2), shape⟩
  | opens _ _ seat =>
    rw [seat_syn_iss_eq] at seat
    obtain ⟨_, _, seat⟩ := Library.bind_ok_inv seat
    obtain ⟨_, _, seat⟩ := Library.bind_ok_inv seat
    obtain ⟨_, ran, seat⟩ := Library.bind_ok_inv seat
    obtain rfl := Library.ok_inj seat
    cases (seat_iss_effect ..).mp ran <;>
      exact ⟨_, _, _, _, _, _, _, _, clockedRow_later clock row, le_rfl, rfl⟩

variable (mem)

/-- One turn of the walk writes the row at `i` back. -/
inductive HeldTextStep (key : Array U8 32#usize) (micros clock : U64) (i : Usize) (rows : R) : R → Prop
  | vacant {back : Option (conn.Conn B E) → R}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (none, back)) :
      HeldTextStep key micros clock i rows (back none)
  | row {row next : conn.Conn B E} {back : Option (conn.Conn B E) → R}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (some row, back))
      (held : HeldRow mem key micros clock row next) : HeldTextStep key micros clock i rows (back (some next))

private theorem held_text_waits_loop_effect (key : Array U8 32#usize) (micros clock : U64) (count start : Usize)
    (rows out : R) :
    Tcp.held_text_waits_loop mem rows key micros clock count start = ok out ↔
      Loop.LoopFold count (HeldTextStep mem key micros clock) start rows out := by
  refine Loop.loopFold_iff (fun rows i => Tcp.held_text_waits_loop mem rows key micros clock count i)
    count (HeldTextStep mem key micros clock) (fun rows i result past => ?_) (fun rows i next result below inc => ?_)
    start rows out
  · rw [Tcp.held_text_waits_loop.eq_def]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · rw [Tcp.held_text_waits_loop.eq_def]
    simp only [show i < count from below, ↓reduceIte, ← apply_ite Result.ok, bind_ok, syn_unsent_eq, start_wait_eq, inc]
    constructor
    · intro run
      obtain ⟨slot, back, read, run⟩ := Library.bind_pair_ok_inv run
      obtain ⟨written, wrote, run⟩ := Library.bind_ok_inv run
      refine ⟨written, ?_, run⟩
      cases slot with
      | none => exact Library.ok_inj wrote ▸ .vacant read
      | some row =>
        dsimp only at wrote
        by_cases owes : row.owes = true
        · rw [ite_eq_left owes] at wrote
          obtain ⟨seated, seat, wrote⟩ := Library.bind_ok_inv wrote
          obtain rfl := Library.ok_inj wrote
          by_cases due : synUnsent row = true
          · rw [ite_eq_left (show synUnsent (clockedRow clock row) = true from due)] at seat
            exact (waitedRow_seated seat).symm ▸ .row read (.opens owes due seat)
          · rw [ite_eq_right (show ¬ synUnsent (clockedRow clock row) = true from due)] at seat
            exact Library.ok_inj seat ▸ .row read (.waits owes (Bool.eq_false_of_not_eq_true due))
        · rw [ite_eq_right owes] at wrote
          exact Library.ok_inj wrote ▸ .row read (.still (Bool.eq_false_of_not_eq_true owes))
    · rintro ⟨_, read | @⟨row, _, _, read, held⟩, rest⟩ <;> rw [read, Library.bind_ok_pair] <;> dsimp only
      · rwa [bind_ok]
      · cases held with
        | still quiet => rwa [ite_eq_right (Bool.eq_false_iff.mp quiet), bind_ok]
        | waits owes numbered =>
          rwa [ite_eq_left owes, ite_eq_right (show ¬ synUnsent (clockedRow clock row) = true from
            Bool.eq_false_iff.mp numbered), bind_ok, bind_ok]
        | opens owes due seat =>
          rwa [ite_eq_left owes, ite_eq_left (show synUnsent (clockedRow clock row) = true from due), seat, bind_ok,
            waitedRow_seated seat, bind_ok]

/-- The call at the time `now`: nothing with nothing left untimed, else the clock's step and the walk of the rows. -/
inductive HeldTextWaits (now : U64) (s : Tcp M B E R O) : Tcp M B E R O → Prop
  | timed (timed : s.text_untimed = false) : HeldTextWaits now s s
  | walk (untimed : s.text_untimed = true) {count : Usize}
      (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) {rows : R}
      (walk : Loop.LoopFold count (HeldTextStep mem s.key s.micros (TcpLayerStepClock.effNow s now)) 0#usize s.rows rows) :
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
      exact .walk untimed counted ((held_text_waits_loop_effect mem _ _ _ count _ _ _).mp walk)
    · rintro (timed | ⟨_, counted, walk⟩)
      · exact nomatch untimed.symm.trans timed
      · simp only [counted, bind_ok]
        change (do
          let rows ← Tcp.held_text_waits_loop mem s.rows s.key s.micros (TcpLayerStepClock.effNow s now) _ 0#usize
          _) = _
        rw [(held_text_waits_loop_effect mem _ _ _ _ _ _ _).mpr walk, bind_tc_ok]
        rfl

/-- The lesson for IP stays. -/
theorem HeldTextWaits.too_big {s s' : Tcp M B E R O} {now : U64} (ran : HeldTextWaits mem now s s') :
    s'.too_big = s.too_big := by
  cases ran <;> rfl

end TcpEffect
