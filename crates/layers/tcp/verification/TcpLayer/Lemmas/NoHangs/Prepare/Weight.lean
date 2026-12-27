import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Effect.Conn.TimersNone

/-! # A row's weight in `nhSilent`, its deferral mark read as clear

`rowWeight e row`: what `rowSilent e marks row` counts of a row whose
deferral mark is not in force (`coldAt marks row = false`), less the
deferral bit, which is then 1: 8 per timer reached at `e`, 8 per probe bit,
4 for the reset bit, and `flightPart`. A row that `tick` runs on has no
deferral mark, or is closed at its user timeout (`tick_if_not_deferred_timed_out`),
so the tick proofs compare weights.

`rowWeight_closed`: a CLOSED row with its timers stopped weighs its probe
and reset bits only. `rowWeight_ge_live`: a row in any other state weighs at
least 8 more than those. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- What a row weighs in `nhSilent` at `e` with no deferral mark in force,
less its deferral bit. -/
def rowWeight {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) : Nat :=
  8 * tickingAt e false row + 8 * probeAnsBit row + 4 * resetBit row + flightPart e false row

/-- A row's deferral mark is clear. -/
def markClear {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0

theorem coldAt_of_clear {Bf Rn : Type} (m : Bool) {row : conn.Conn Bf Rn} (h : markClear row) :
    coldAt m row = false := by
  unfold coldAt markClear at *; simp [h]

theorem rowSilent_of_clear {Bf Rn : Type} (e : Nat) (m : Bool) {row : conn.Conn Bf Rn}
    (h : markClear row) : rowSilent e m row = 1 + rowWeight e row := by
  unfold rowSilent rowWeight
  rw [coldAt_of_clear m h]
  simp only [or_true, ↓reduceIte]
  omega

/-- `reachedAt` at a clock's value is `timerReached` at that clock. -/
theorem reachedAt_val (t now : U64) : reachedAt t now.val = timerReached t now := rfl

theorem reachedAt_far (e : Nat) : reachedAt seq.FAR e = 0 := by
  unfold reachedAt; simp

/-- The resend cursor's part. -/
def resendPart {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.resend with
  | .No => 0
  | .First => 1
  | .Lost => 1 + min (row.incarnation.send.max.val -
        max row.incarnation.send.una.val row.incarnation.send_cold.rxt.val) (rowFlight row)

/-- An owed ACK. -/
def ackBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  if row.incarnation.ack_owed then 1 else 0

/-- An owed keep-alive. -/
def kaBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0

theorem ackBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : ackBit row ≤ 1 := by
  unfold ackBit; split <;> omega

theorem kaBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : kaBit row ≤ 1 := by
  unfold kaBit; cases row.incarnation.keep_alive_owed <;> decide

/-- The cursor and a due timeout's move back. -/
def cursorRto {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  min (row.incarnation.send.una.val + rowFlight row - row.incarnation.send.next.val)
      (rowFlight row) +
    (if cold then 0 else reachedAt row.incarnation.timers.retransmit e *
      min (row.incarnation.send.next.val - row.incarnation.send.una.val) (rowFlight row))

/-- The parts of `flightPart` of a row that sends. -/
def fpBody {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  cursorRto e cold row + resendPart row + repairPart row + 2 * ackBit row + 2 * kaBit row +
    2 * synUnsentBit row + 2 * finUnsentBit row

/-- The row sends: not CLOSED, not LISTEN. -/
def sends {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  match row.incarnation.state with
  | .Closed | .Listen => false
  | _ => true

theorem flightPart_eq {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    flightPart e cold row = if sends row then fpBody e cold row else 0 := by
  unfold flightPart sends fpBody cursorRto resendPart ackBit kaBit
  cases row.incarnation.state <;> rfl

theorem flightPart_of_not_sends {Bf Rn : Type} (e : Nat) (cold : Bool) {row : conn.Conn Bf Rn}
    (h : sends row = false) : flightPart e cold row = 0 := by
  rw [flightPart_eq, h]; rfl

theorem sends_closed {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.state = .Closed) : sends row = false := by
  unfold sends; rw [h]

theorem sends_listen {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.incarnation.state = .Listen) : sends row = false := by
  unfold sends; rw [h]

/-- What `tickingAt` counts for a live row beside its timers. -/
def liveBit {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) : Nat :=
  liveCount (reachedAt row.incarnation.timers.retransmit e) (1 - reachedAt row.incarnation.timers.idle e) row

/-- The TIME-WAIT-at-FAR bit of `tickingAt`. -/
def twFarBit {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.state with
  | conn.State.TimeWait =>
    if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧
      e = seq.FAR.val then 1 else 0
  | _ => 0

theorem tickingAt_false {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) :
    tickingAt e false row =
      reachedAt row.incarnation.timers.time_wait e + twFarBit e row +
      reachedAt row.incarnation.timers.idle e + reachedAt row.incarnation.timers.retransmit e +
      reachedAt row.incarnation.timers.ack e + liveBit e row := rfl

/-- Below `FAR` the TIME-WAIT-at-FAR bit is 0. -/
theorem twFarBit_below {Bf Rn : Type} {e : Nat} (row : conn.Conn Bf Rn) (he : e < seq.FAR.val) :
    twFarBit e row = 0 := by
  unfold twFarBit
  cases row.incarnation.state <;> simp only []
  split
  · rename_i h; omega
  · rfl

theorem liveBit_of_ne {Bf Rn : Type} (e : Nat) {row : conn.Conn Bf Rn}
    (h : row.incarnation.state ≠ .Closed) : 1 ≤ liveBit e row :=
  liveCount_pos _ _ h

/-- A CLOSED row with its timers stopped weighs its probe and reset bits only. -/
theorem rowWeight_closed {Bf Rn : Type} (e : Nat) {row : conn.Conn Bf Rn}
    (hst : row.incarnation.state = .Closed) (htm : row.incarnation.timers = conn.Timers.NONE) :
    rowWeight e row = 8 * probeAnsBit row + 4 * resetBit row := by
  have hf := flightPart_of_not_sends e false (sends_closed hst)
  unfold rowWeight
  rw [hf, tickingAt_false]
  have hl : liveBit e row = 0 := liveCount_closed _ _ hst
  have htw : twFarBit e row = 0 := by unfold twFarBit; rw [hst]
  rw [htm, conn.Timers.NONE_eq, hl, htw]
  simp only [reachedAt_far]
  omega

/-- A LISTEN row with its timers stopped weighs its live bit, probe and reset bits. -/
theorem rowWeight_listen {Bf Rn : Type} (e : Nat) {row : conn.Conn Bf Rn}
    (hst : row.incarnation.state = .Listen) (htm : row.incarnation.timers = conn.Timers.NONE) :
    rowWeight e row = 8 + 8 * probeAnsBit row + 4 * resetBit row := by
  have hf := flightPart_of_not_sends e false (sends_listen hst)
  unfold rowWeight
  rw [hf, tickingAt_false]
  have hl : liveBit e row = 1 :=
    liveCount_else _ _ (by rw [hst]; exact conn.State.noConfusion) (by rw [hst]; exact conn.State.noConfusion)
  have htw : twFarBit e row = 0 := by unfold twFarBit; rw [hst]
  rw [htm, conn.Timers.NONE_eq, hl, htw]
  simp only [reachedAt_far]
  omega

/-- A row in any state but CLOSED weighs 8 more than its probe and reset bits. -/
theorem rowWeight_ge_live {Bf Rn : Type} (e : Nat) {row : conn.Conn Bf Rn}
    (h : row.incarnation.state ≠ .Closed) :
    8 + 8 * probeAnsBit row + 4 * resetBit row ≤ rowWeight e row := by
  unfold rowWeight
  rw [tickingAt_false]
  have live := liveBit_of_ne e h
  omega

/-- A row weighs at least its probe and reset bits. -/
theorem rowWeight_ge {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) :
    8 * probeAnsBit row + 4 * resetBit row ≤ rowWeight e row := by
  unfold rowWeight; omega

/-- A row whose retransmission timer is reached has its cursor and that
timeout's part at one flight. -/
theorem cursor_rto_reached (una next F : Nat) :
    min (una + F - next) F + 1 * min (next - una) F = F := by
  omega

end TcpLayerNoHangs
