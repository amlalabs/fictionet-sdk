import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Tw.Stay
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # A staying TIME-WAIT row meets `TwStayOpen`

`twStay_of_recordsInv`, `twStay_of_plus`: the stay facts of a live TIME-WAIT row
(`TcpLayerTopCloseArriveTimeWait.TwStayOpen`) from the row records carried by `RecordsInv` /
`TcpTopInvPlus`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerArrive (ok_inj)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- Discharge `TwStayOpen` on a post-tick live `TIME-WAIT` host directly from
`RecordsInv` (`RowReads.tw_probes_zero` and `RowReads.ecn_off_quiet`). -/
theorem twStay_of_recordsInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs0 cs1 : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row c' : conn.Conn Bf Rn}
    {inc0 inc1 : Inc Msg} {rx : Rx} {clk : U64}
    (hrec : RecordsInv laws s cs0)
    (hlast0 : (cs0 (slotRecordId slot row)).getLast? = some inc0)
    (hact : ActiveRowInc mem laws s cs1 l slot row inc1)
    (htw : row.state = .TimeWait)
    (hstay : TcpLayerTopCloseArriveTwClassify.TwStayRel row c' clk inc1 rx) :
    TcpLayerTopCloseArriveTimeWait.TwStayOpen row c' inc1 rx := by
  have hr0 : RowReads row inc0 := ((hrec slot row hact.1).last inc0 hlast0).2.1
  have four : HasFourTuple row.state := by rw [htw]; trivial
  have quiet : row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false :=
    hr0.ecn_off_quiet four
  exact
    { probes_idle_off := fun _ _ => hr0.tw_probes_zero htw
      ce_ignored := fun unmarked _ echo =>
        TcpLayerTopCloseTwStay.ce_ignored_of_stay hact htw hstay quiet unmarked echo
      zero_window_ack := fun process outside _ => hstay.ack_owed_outside process outside
      ece_ecn_off := fun _ off => quiet off }

/-- A staying TIME-WAIT row meets `TwStayOpen`, from `TcpTopInvPlus`. -/
theorem twStay_of_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {current c' : conn.Conn Bf Rn}
    {cs1 : Nat → List (Inc Msg)} {inc1 : Inc Msg} {rx : Rx} {clk : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey after l' h)
    (hact : ActiveRowInc mem laws after cs1 l' slot current inc1)
    (htw : current.state = .TimeWait)
    (hstay : TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx) :
    TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx := by
  obtain ⟨cs0, _, rowsPlus0, _, _⟩ := H.witness
  have four : HasFourTuple current.state := by rw [htw]; trivial
  obtain ⟨inc0, hlast0, _, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hact.1 four
  exact twStay_of_recordsInv rowsPlus0.2 hlast0 hact htw hstay

#print axioms twStay_of_plus

end TcpLayerTopHandshakeSynRecvDuePlus
