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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle

/-! # `arm_idle` with its deadlines spelled out, for the burst measure

`arm_idle_spec_with_far` states the deadlines `arm_idle` sets, with `FAR` for a
timer that is off; `arm_idle_cache_bound` is what the burst proofs read of it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

/-! ## Helper arithmetic & timer lemmas -/

/-! ## 3. Exact `arm_idle` / `user_timeout_deadline` model (`IdleDeadlineOk`) -/

theorem arm_idle_spec_with_far {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.incarnation.state = row.incarnation.state ∧
    row'.incarnation.cold_mask = row.incarnation.cold_mask ∧
    (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
    row'.incarnation.probe_answered = row.incarnation.probe_answered ∧
    row'.reset = row.reset ∧
    row'.incarnation.isn = row.incarnation.isn ∧
    row'.incarnation.send = row.incarnation.send ∧
    row'.incarnation.resend = row.incarnation.resend ∧
    row'.incarnation.send_cold = row.incarnation.send_cold ∧
    row'.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed ∧
    row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
    row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
    row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
    row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
    row'.incarnation.keep_alive_at.val = kaDeadline row ∧
    row'.incarnation.user_timeout_at.val = userTimeoutDeadline row ∧
    row'.incarnation.timers.idle.val = min (kaDeadline row) (userTimeoutDeadline row) ∧
    row'.incarnation.rtt = row.incarnation.rtt ∧
    row'.incarnation.rtt_config = row.incarnation.rtt_config := by
  rw [TcpEffect.arm_idle_eq] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    TcpLayerTopTimersTickRow.keepAliveAt_val_eq row, TcpLayerTopTimersTickRow.userTimeoutAt_val_eq row hiss, ?_, rfl, rfl⟩
  dsimp only [TcpEffect.armed, TcpEffect.idleAt]
  rw [TcpEffect.lesser_val, TcpLayerTopTimersTickRow.keepAliveAt_val_eq row, TcpLayerTopTimersTickRow.userTimeoutAt_val_eq row hiss]

theorem arm_idle_cache_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (run : alive.Conn.arm_idle iR iM eR eM row = ok after) :
    after.timers.idle.val ≤ min (kaDeadline after) (userTimeoutDeadline after) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, idleRead, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM row after hiss run
  obtain ⟨ka, ut, idle, wake, actual, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM row
  have same := ok_inj (run.symm.trans actual)
  rw [same] at idleRead ⊢
  change idle.val ≤ min (kaDeadline row) (userTimeoutDeadline row)
  exact le_of_eq idleRead

end TcpLayerTopTimersBurstRows
