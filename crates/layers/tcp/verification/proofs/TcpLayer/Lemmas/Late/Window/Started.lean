import TcpLayer.Effect.Output.StartWait
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Timers.Waits

/-! # The wait for the window that `start_wait` starts -/

open fictionet_layer_tcp
open TcpEffect (rtoMs persistMsOf)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- With its SYN acknowledged and nothing in flight, what waits goes one persist timeout from now at the latest, unless
a first segment was put off or a probe has gone or is owed. -/
def Started (row : conn.Conn Bf Rn) : Prop :=
  row.retrans.first_handoff = .None → row.retrans.probe_ms = 0#u64 → row.retrans.probe_owed = .No → row.send.max = row.send.una →
    row.send.iss.val < row.send.una.val → TcpLayerTopTimersWaits.Waits row →
    row.timers.persist.val ≤ row.now.val + (persistMsOf row (rtoMs row)).val

theorem Started.of_waited (row : conn.Conn Bf Rn) : Started (TcpEffect.waitedRow row) := by
  intro first unprobed unowed idle acked waits
  have waits : TcpEffect.waitsWith row (TcpEffect.unsentOf row) = true :=
    (TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mpr waits
  have from_ := TcpEffect.persistFrom_le row row.now
  have first : row.incarnation.retrans.first_handoff = .None := first
  change (TcpEffect.waitTimers row).persist.val ≤ row.now.val + (persistMsOf row (rtoMs row)).val
  unfold TcpEffect.waitTimers TcpEffect.waitTimersFrom
  rw [first]
  dsimp only
  split
  · exact from_
  · rename_i still
    exact (Nat.le_of_not_lt fun later => still ⟨idle, unprobed, unowed, acked, waits, later⟩).trans from_

/-- With nothing that waits `start_wait` leaves the row as it was. -/
theorem waitedRow_unwaited {row : conn.Conn Bf Rn} (none_ : ¬ TcpLayerTopTimersWaits.Waits row) :
    TcpEffect.waitedRow row = row := by
  have same : TcpEffect.waitTimers row = row.incarnation.timers := by
    unfold TcpEffect.waitTimers
    split
    · exact ite_eq_right fun started =>
        none_ ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mp started.2.2.2.2.1)
    · rfl
  unfold TcpEffect.waitedRow
  rw [same]

end TcpLayerTopInv
