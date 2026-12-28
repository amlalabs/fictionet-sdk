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
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Effect.Conn.TimersNone

/-! # `close_row` stops every ticking timer

`close_row_ticking_zero`: a closed row's ticking count in the burst measure is 0. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

theorem close_row_ticking_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk : U64) (row row' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM row = ok row') :
    probeAnsBit row' ≤ probeAnsBit row ∧
    tickingCount clk row' = 0 ∧
    resetBit row' = resetBit row ∧
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
    row'.incarnation.state = conn.State.Closed ∧
    row'.incarnation.timers = conn.Timers.NONE := by
  obtain ⟨rs, row1, _, hcl, hrow1, hcm0, _, hftw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM row
  rw [hcl] at h; obtain rfl := ok_inj h
  refine ⟨?_, ?_, ?_, hcm0, by rw [hrow1], by rw [hrow1]⟩
  · rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
    cases row.reopen.from_tw <;> simp
  · unfold tickingCount
    rw [probeWork_of_no_tuple (by rw [hrow1]; exact id)]
    rw [hrow1] at hcm0 ⊢
    simp [hcm0, conn.Timers.NONE_eq, timerReached_far, liveCount]
  · rw [hrow1]; rfl

end TcpLayerTopTimersBurstRows
