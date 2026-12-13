import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Lemmas.PathRetry.PlanFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- If a row at `at_` has `COLD_DEFERRED` set before `Tcp.offer` returns `none`, then the
resulting row at `at_` STILL has `COLD_DEFERRED` set. -/
theorem offer_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff, _, h⟩ := bind_ok_inv h
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_preserves_deferred mem hRows
        ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row row'
        (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hrow' hdef h
    · simp only [hle, ↓reduceIte] at h
      exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 hmut0 hrow' hdef h
  · simp only [hwfar, ↓reduceIte] at h
    exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 hmut0 hrow' hdef h

end QuietHost
end TcpLayerTopTimersQuiet
