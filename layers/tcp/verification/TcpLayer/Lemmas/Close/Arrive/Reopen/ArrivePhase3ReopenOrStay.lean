import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ArrivePhase3ReopenTaken
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopen

theorem arrive_phase3_reopen {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (htarg : TargetsRow mem s b i row hasFin)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (retransmitUnarmed : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (hcan_all : ∀ decoded seg, ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ 0 < reopenSendRoom row decoded seg) :
    ArriveObl mem laws config key s l h now b :=
  by
    obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
    exact (arrive_phase3_reopen_taken mem laws config key now b hrel htarg htw hnot_tw
      hnot_ut retransmitUnarmed offerRead hR hRows hNb hDue hcan_all).toTaken.toArriveObl

/-- Dispatch a live TIME-WAIT arrival using the actual decoded reopen eligibility,
SYN freshness, and effective MSS for that datagram. -/
theorem arrive_phase3_reopen_or_stay {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b i row hasFin) (timeWait : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notUserTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (retransmitUnarmed : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (stay : (∀ decoded seg, ReopenInput mem s b i decoded seg → reopenTwScope row seg = false) →
      ArriveObl mem laws config key s l h now b)
    (stale : (∀ decoded seg, ReopenInput mem s b i decoded seg →
        reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false) →
      ArriveObl mem laws config key s l h now b)
    (noRoom : (∀ decoded seg, ReopenInput mem s b i decoded seg →
        canReopenTw row seg = true ∧ reopenSendRoom row decoded seg = 0) →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  exact timeWait_reopen_cases target stay stale noRoom
    (arrive_phase3_reopen mem laws config key now b rel target timeWait notDue notUserTimeout
      retransmitUnarmed offerRead)

#print axioms TcpLayerTopCloseArriveReopen.arrive_phase3_reopen
#print axioms TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_or_stay
end TcpLayerTopCloseArriveReopen
