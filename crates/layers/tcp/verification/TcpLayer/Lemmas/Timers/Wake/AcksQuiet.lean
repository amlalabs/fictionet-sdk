import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Wake

/-! # When no ACK is due before a time

`AcksQuiet t`: every row in use was deferred at the host's clock, or owes no ACK now and has its delayed
ACK at `t` or later. The walks of `wake` and `prepare` leave this, and with it the log can still be
finished at `t` (`recoverable_of_rel_due_at_sync`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersWake (Hot planOf)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing)

set_option autoImplicit false

namespace TcpLayerTopTimersWakeStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}

variable (deviceMtu laws s cs l t) in
/-- Every row in use was deferred by the layer below at the clock, or has no ACK to send before `t`. -/
def AcksQuiet : Prop :=
  ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    (CallsEv.deferred s.clock.val (slotRecordId i row) ∈ l) ∨
    ((row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
        ¬ (row.incarnation.ack_owed = true ∧ RowReadyOrDeferred row)) ∧
     (row.incarnation.timers.ack ≠ seq.FAR → t ≤ row.incarnation.timers.ack.val))

/-- A walk that found no row with work now, and `m` no later than any row's next work. -/
theorem acksQuiet_of_least (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timed : NotBeforeInv deviceMtu mem laws s cs l) {m : U64} (low : m = seq.FAR ∨ t ≤ m.val)
    (walked : ∀ i row, SlotSome mem s i row → row.incarnation.state ≠ .Closed →
      (CallsEv.deferred s.clock.val (slotRecordId i row) ∈ l) ∨
      ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        (∀ p, planOf mem row = ok p → row.owes = true → p = output.Planned.Nothing) ∧
        m.val ≤ row.incarnation.timers.wake.val)) :
    AcksQuiet deviceMtu laws s cs l t := by
  intro i row inc active
  refine (walked i row active.1 active.2.1).imp_right fun ⟨here, idle, least⟩ => ⟨?_, fun armed => ?_⟩
  · rintro open_ notListen notSent ⟨owed, ready⟩
    have owes := ready.resolve_right (absurd here)
    obtain ⟨p, plan⟩ := planOf_total mem laws config key rows active.1
    exact ack_owed_plan_not_nothing mem row p plan owed open_ notListen notSent (idle p plan owes)
  · have wake := timed.timers_wake_eq i row active.1
    simp only [conn.Conn.timers] at wake
    have below : m.val ≤ row.incarnation.timers.ack.val := by omega
    rcases low with rfl | low
    · refine absurd (UScalar.eq_of_val_eq ?_) armed
      have most : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
      omega
    · omega

/-- The hypothesis of `recoverable_of_rel_due_at_sync`. -/
theorem AcksQuiet.rows (quiet : AcksQuiet deviceMtu laws s cs l t) :
    ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
      (CallsEv.deferred s.clock.val (slotRecordId i row) ∈ l) ∨
      ((row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
          ¬ (row.incarnation.ack_owed = true ∧ row.owes = true)) ∧
       (row.incarnation.timers.ack ≠ seq.FAR → t ≤ row.incarnation.timers.ack.val)) :=
  fun i row inc active => (quiet i row inc active).imp_right fun ⟨idle, later⟩ =>
    ⟨fun open_ notListen notSent ⟨owed, owes⟩ => idle open_ notListen notSent ⟨owed, .inl owes⟩, later⟩

end TcpLayerTopTimersWakeStep
