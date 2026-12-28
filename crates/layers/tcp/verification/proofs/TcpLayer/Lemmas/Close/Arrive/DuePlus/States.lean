import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Rto
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The states of the close and data arrivals

`IsCloseOrOpenState`: the four data states, `CLOSING` and `LAST-ACK`. -/

/-- The six synchronized non-TIME-WAIT states handled by Phase-3 close and peer-`<FIN>`
arrivals: the four open-data states plus `CLOSING` and `LAST-ACK`. -/
def IsCloseOrOpenState (st : conn.State) : Prop :=
  IsOpenDataState st ∨ st = .Closing ∨ st = .LastAck

theorem IsCloseOrOpenState.of_open {st : conn.State} (h : IsOpenDataState st) :
    IsCloseOrOpenState st := Or.inl h

theorem IsCloseOrOpenState.of_closing {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    IsCloseOrOpenState st := Or.inr h

theorem IsCloseOrOpenState.four {st : conn.State} (h : IsCloseOrOpenState st) :
    HasFourTuple st := by
  rcases h with ho | hcl | hla
  · exact open_data_has_four_tuple ho
  · rw [hcl]; trivial
  · rw [hla]; trivial

theorem IsCloseOrOpenState.ne_closed {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Closed := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_listen {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Listen := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_synSent {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .SynSent := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.2.2
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_synReceived {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .SynReceived := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_timeWait {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .TimeWait := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

/-- The five states a closing or open-data row is not, in the order `open_data_state_ne` gives them. -/
theorem IsCloseOrOpenState.ne_all {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .Listen ∧ st ≠ .SynReceived ∧ st ≠ .SynSent :=
  ⟨h.ne_closed, h.ne_timeWait, h.ne_listen, h.ne_synReceived, h.ne_synSent⟩

variable {M Bf Rn Rw Ow : Type}

theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

end TcpLayerTopCloseArriveDuePlus
