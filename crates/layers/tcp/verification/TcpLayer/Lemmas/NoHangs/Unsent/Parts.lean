import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.Unsent.RetryLe

/-! # The parts of a row's `rowSilent`

`flightPart` of a row with a four-tuple is the sum of its cursor, the due
timeout's move back, the resend cursor, the path repair and the control
bits (`flightPart_live`). `rowSilent_lt_of`: a row whose deferral mark and
owing do not rise, whose timers and probe bits together do not rise, whose
reset bit is kept and whose `flightPart` falls, falls. `repairPart` does not
rise when the flight keeps or ends the repair (`RetryLe`), and falls when a
repair segment moves the cursor past octets it still owed, or a FIN the
repair owed ends it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {Bf Rn : Type}

theorem ite_pos' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]


/-- The cursor: SND.UNA + `rowFlight` - SND.NXT, at most the row's largest flight. -/
def cursorP (row : conn.Conn Bf Rn) : Nat :=
  min (row.incarnation.send.una.val + rowFlight row - row.incarnation.send.next.val)
    (rowFlight row)

/-- A due timeout's move back of the cursor. -/
def rtoP (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  if cold then 0 else reachedAt row.incarnation.timers.retransmit e *
    min (row.incarnation.send.next.val - row.incarnation.send.una.val) (rowFlight row)

/-- The resend cursor. -/
def resendP (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.resend with
  | .No => 0
  | .First => 1
  | .Lost => 1 + min (row.incarnation.send.max.val -
        max row.incarnation.send.una.val row.incarnation.send_cold.rxt.val) (rowFlight row)

/-- The ACK owed. -/
def ackP (row : conn.Conn Bf Rn) : Nat := if row.incarnation.ack_owed then 1 else 0

/-- The keep-alive owed. -/
def kaP (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0

theorem flightPart_live (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn)
    (live : HasFourTuple row.incarnation.state) :
    flightPart e cold row = cursorP row + rtoP e cold row + resendP row + repairPart row +
      2 * ackP row + 2 * kaP row + 2 * synUnsentBit row + 2 * finUnsentBit row := by
  unfold flightPart
  split
  · rename_i h; rw [h] at live; exact live.elim
  · rename_i h; rw [h] at live; exact live.elim
  · rfl

/-- A row falls when its parts do. -/
theorem rowSilent_lt_of {e : Nat} {marks : Bool} {c r : conn.Conn Bf Rn}
    (cold : coldAt marks r = coldAt marks c)
    (owes : r.owes = true → c.owes = true)
    (tp : tickingAt e (coldAt marks c) r + probeAnsBit r ≤
      tickingAt e (coldAt marks c) c + probeAnsBit c)
    (reset : resetBit r = resetBit c)
    (flight : flightPart e (coldAt marks c) r < flightPart e (coldAt marks c) c) :
    rowSilent e marks r < rowSilent e marks c := by
  unfold rowSilent
  rw [cold]
  have bit : (if r.owes = true ∨ coldAt marks c = false then 1 else 0) ≤
      (if c.owes = true ∨ coldAt marks c = false then 1 else 0) := by
    by_cases hc : c.owes = true ∨ coldAt marks c = false
    · rw [ite_pos' hc]; split <;> omega
    · rw [ite_neg' hc]
      have hr : ¬ (r.owes = true ∨ coldAt marks c = false) := by
        rintro (o | k)
        · exact hc (Or.inl (owes o))
        · exact hc (Or.inr k)
      rw [ite_neg' hr]
  omega

/-! ## `repairPart` -/

theorem u64_val_zero_iff (x : U64) : x.val = 0 ↔ x = 0#u64 := by
  constructor
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  · intro h; rw [h]; rfl

theorem repairPart_mono {c a : conn.Conn Bf Rn}
    (una : a.incarnation.send.una = c.incarnation.send.una)
    (le : RetryLe c.flight a.flight) (fl : rowFlight a ≤ rowFlight c) :
    repairPart a ≤ repairPart c := by
  unfold repairPart
  rcases le with z | ⟨e, at_, fn⟩
  · rw [ite_pos' ((u64_val_zero_iff _).mpr z)]; exact Nat.zero_le _
  · rw [e, una]
    split
    · exact le_refl _
    · have hf : (if a.flight.retry_fin then 1 else 0) ≤ (if c.flight.retry_fin then 1 else 0) := by
        cases ha : a.flight.retry_fin
        · simp
        · rw [fn ha]
      have hm : max c.flight.retry_at.val c.incarnation.send.una.val ≤
          max a.flight.retry_at.val c.incarnation.send.una.val := max_le_max at_ (le_refl _)
      omega

/-- A repair segment `[s, t)` past the cursor and within the repair, after
which the cursor is at `t` or past it (or the repair ended), lowers the
repair part. -/
theorem repairPart_lt_data {c a : conn.Conn Bf Rn} {s t : Nat}
    (una : a.incarnation.send.una = c.incarnation.send.una)
    (active : c.flight.retry_end ≠ 0#u64)
    (cur : c.flight.retry_at.val ≤ s) (hu : c.incarnation.send.una.val ≤ s) (hst : s < t)
    (hE : t ≤ c.flight.retry_end.val) (hU : t ≤ c.incarnation.send.una.val + rowFlight a)
    (fl : rowFlight a ≤ rowFlight c)
    (after : a.flight.retry_end = 0#u64 ∨ (a.flight.retry_end = c.flight.retry_end ∧
      t ≤ a.flight.retry_at.val ∧ (a.flight.retry_fin = true → c.flight.retry_fin = true))) :
    repairPart a < repairPart c := by
  have cne : ¬ c.flight.retry_end.val = 0 := fun h => active ((u64_val_zero_iff _).mp h)
  unfold repairPart
  rw [ite_neg' cne]
  have hf0 : 0 ≤ (if c.flight.retry_fin then 1 else 0) := Nat.zero_le _
  rcases after with z | ⟨e, at_, fn⟩
  · rw [ite_pos' ((u64_val_zero_iff _).mpr z)]
    have : max c.flight.retry_at.val c.incarnation.send.una.val ≤ s := max_le cur hu
    omega
  · rw [e, una, ite_neg' cne]
    have hf : (if a.flight.retry_fin then 1 else 0) ≤ (if c.flight.retry_fin then 1 else 0) := by
      cases ha : a.flight.retry_fin
      · simp
      · rw [fn ha]
    have h1 : max c.flight.retry_at.val c.incarnation.send.una.val ≤ s := max_le cur hu
    have h2 : t ≤ max a.flight.retry_at.val c.incarnation.send.una.val :=
      le_trans at_ (le_max_left _ _)
    omega

/-- A FIN the repair owed, after which the repair ended or stayed as it was
while its work fell, lowers the repair part. -/
theorem repairPart_lt_fin {c a : conn.Conn Bf Rn}
    (active : c.flight.retry_end ≠ 0#u64) (fin : c.flight.retry_fin = true)
    (kept : RetryKept c.flight a.flight)
    (work : TcpLayerFlight.flightRetryWork a.flight < TcpLayerFlight.flightRetryWork c.flight) :
    repairPart a < repairPart c := by
  have cne : ¬ c.flight.retry_end.val = 0 := fun h => active ((u64_val_zero_iff _).mp h)
  rcases kept with k | z
  · exfalso
    have : TcpLayerFlight.flightRetryWork a.flight = TcpLayerFlight.flightRetryWork c.flight :=
      TcpLayerFlight.flightRetryWork_congr k.upper k.cursor k.fin
    omega
  · unfold repairPart
    rw [ite_pos' ((u64_val_zero_iff _).mpr z), ite_neg' cne, fin]
    simp

end TcpLayerNoHangs
