import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.TickBodyBurstLe
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstRows

private theorem timerReached_mono_ge (t1 t2 clk : U64) (hle : t1.val ≤ t2.val) :
    timerReached t2 clk ≤ timerReached t1 clk := by
  unfold timerReached
  split
  · rename_i h2
    have h1 : t1.val < seq.FAR.val ∧ t1.val ≤ clk.val := ⟨by omega, by omega⟩
    simp [h1]
  · exact Nat.zero_le _

/-- The actual idle rearm after an RTO increase cannot create a new due idle timer. -/
theorem waiting_idle_rearm_preserves_due {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (rtt : fictionet_core.rtt.Tcp) (retransmit now : U64)
    (old : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (grows : row.incarnation.rtt.rto.val ≤ rtt.rto.val)
    (run : alive.Conn.arm_idle iR iM eR eM
      { row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit } = ok after) :
    row.incarnation.timers.idle.val ≤ after.incarnation.timers.idle.val ∧
    timerReached after.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exactIdle, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM _ after run
  obtain ⟨keepLater, userLater⟩ := idleDeadlines_mono_rto row rtt retransmit grows
  have adjusted : row.incarnation.timers.idle.val ≤ after.incarnation.timers.idle.val := by
    rw [exactIdle]
    exact le_trans old (min_le_min keepLater userLater)
  refine ⟨adjusted, ?_⟩
  unfold timerReached
  split
  · rename_i afterDue
    have beforeDue : row.incarnation.timers.idle.val < seq.FAR.val ∧
        row.incarnation.timers.idle.val ≤ now.val :=
      ⟨lt_of_le_of_lt adjusted afterDue.1, le_trans adjusted afterDue.2⟩
    rw [ite_eq_left beforeDue]
  · exact Nat.zero_le _

end TcpLayerTopTimersBurstRows
