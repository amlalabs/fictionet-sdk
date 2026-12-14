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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Abort.Records.CallAbort
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWait
import TcpLayer.Lemmas.Close.Call.Records.CallClose
import TcpLayer.Lemmas.Close.Pull.Step.PullStep
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeArriveBase TcpLayerTopCloseArriveCommon

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivalRoute

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Dispatch the public close arrival. TIME-WAIT uses the translated deadline
checks and the live hand-off or donor receive. -/
private theorem arrive_phase_three_unicast
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (phase : IsPhase3Arrival mem s b)
    (inputs : CloseArrivalInputs mem laws config key cookieKey deviceMtu s l h now b)
    (unicast : DestinationUnicast b)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨i, row, hasFin, target, kind⟩ := phase
  have four : HasFourTuple row.state := by
    rcases kind with closing | ⟨openRow, _⟩
    · cases state : row.state <;> simp_all [IsClosingState, HasFourTuple]
    · cases state : row.state <;> simp_all [IsOpenDataState, HasFourTuple]
  have selected := selectedCloseArrival rel target four
  rcases kind with closing | ⟨openRow, flag⟩
  · cases state : row.state
    case Closing => exact inputs.closing i row hasFin selected state
    case LastAck => exact inputs.last_ack i row hasFin selected state
    case TimeWait =>
      by_cases due : TimeWaitArrivalDue s row now
      · exact inputs.time_wait_due i row hasFin selected state due
      · have timeWait := Bool.eq_false_of_not_eq_true due
        have userTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
            row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val) := by
          rw [timeWaitUserTimeout selected state]
          exact fun expired => Nat.lt_irrefl _ expired.1
        exact arrive_phase3_timeWait_live (v6ev := v6ev) mem laws config key now b rel target state timeWait
          userTimeout unicast (inputs.time_wait_retransmit i row hasFin selected state)
          (inputs.time_wait_timestamp i row hasFin selected state)
          (inputs.time_wait_challenge i row hasFin selected state)
          (inputs.time_wait_stay i row hasFin selected state due)
    all_goals simp [state, IsClosingState] at closing
  · subst hasFin
    exact inputs.peer_fin i row selected openRow

/-- Dispatch the unicast close branches and the native group discard. -/
theorem arrive_phase_three
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (phase : IsPhase3Arrival mem s b)
    (inputs : CloseArrivalInputs mem laws config key cookieKey deviceMtu s l h now b)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  arrive_close_transport now b rel phase (arrive_phase_three_unicast (v6ev := v6ev) now b rel phase inputs)

/-- Assemble the close phase once its remaining receive producers are given. -/
theorem phase_three_close
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (receive : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      IsPhase3Arrival mem s b → CloseArrivalInputs mem laws config key cookieKey deviceMtu s l h now b) :
    Phase3Close mem laws config key cookieKey deviceMtu where
  arrive_close_fin :=
  fun now b rel phase v6ev => arrive_phase_three (v6ev := v6ev) now b rel phase (receive now b rel phase)
  call_close := TcpLayerTopCloseCall.call_close
  call_release := TcpLayerTopCloseCall.call_release
  call_abort := TcpLayerTopCloseAbort.call_abort
  pull_step := TcpLayerTopClosePullStep.pull_step

#print axioms arrive_phase_three
#print axioms phase_three_close

end TcpLayerTopCloseArrivalRoute
