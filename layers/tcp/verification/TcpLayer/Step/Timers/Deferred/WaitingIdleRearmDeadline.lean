import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

open TcpLayerTopTimersBurstRows

/-- Exact idle rearming cannot move the cached idle timer earlier when the RTO increases. -/
theorem waiting_idle_rearm_deadline {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (rtt : fictionet_core.rtt.Tcp) (retransmit : U64)
    (sender : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (grows : row.rtt.rto.val ≤ rtt.rto.val)
    (run : alive.Conn.arm_idle iR iM eR eM
      { row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit } = ok after) :
    row.timers.idle.val ≤ after.timers.idle.val := by
  let backed := { row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit }
  obtain ⟨ka, ut, idle, _, actual, kaRead, utRead, idleRead, _⟩ :=
    TcpLayerTopTimersTickRow.arm_idle_spec iR iM eR eM backed sender
  have same := ok_inj (run.symm.trans actual)
  have kaLater := (idleDeadlines_mono_rto row rtt retransmit grows).1
  have utLater := (idleDeadlines_mono_rto row rtt retransmit grows).2
  change kaDeadline row ≤ kaDeadline backed at kaLater
  change utDeadline row ≤ utDeadline backed at utLater
  rw [same]
  change row.timers.idle.val ≤ idle.val
  rw [idleRead, kaRead, utRead, ← kaDeadline_eq_keepAliveDeadline,
    ← utDeadline_eq_userTimeoutDeadline backed sender]
  exact le_trans cached (min_le_min kaLater utLater)

end TcpLayerTopTimersBurstHost
