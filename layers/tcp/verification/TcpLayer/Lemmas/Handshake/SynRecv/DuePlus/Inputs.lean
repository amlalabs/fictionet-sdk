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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvDueInputs
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeSynRecvDuePlus: SynRecvDuePlusInputs and the selected due tick -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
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
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Named post-tick continuations for `arrive_synRecv_due_sent_plus` over
`TcpTopInvPlus` — eliminating `hco`, `hnc`, and `hchallenge` from
`SynRecvDueInputs`, and handing `TcpTopInvPlus` directly to the post-tick
continuations on `after`. -/
structure SynRecvDuePlusInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputsCs` for any due sent `SYN-RECEIVED` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
    TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey deviceMtu cs slot row (effNow s now)
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host `after`. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
    0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now))
  /-- Open `Outcome.process` arm (taken) for a ticked quiet `SYN-RECEIVED` row over `TcpTopInvPlus`. -/
  hprocTaken : (SynRecvProcArmTakenPlus cookieKey deviceMtu)

variable {M Bf Rn Rw Ow : Type}

def SelectedSynRecvDueTick
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (condition : conn.Conn Bf Rn → Prop) : Prop :=
  ∀ {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l0 : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn},
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    SlotSome mem s slot row →
    TcpTopRel mem laws config key cookieKey deviceMtu s0 l0 h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l0) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l0 →
    NotBeforeInv deviceMtu mem laws s0 cs l0 → DueInv deviceMtu mem laws s0 cs l0 →
    s0.clock = effNow s now → SlotSome mem s0 slot row → row.state = .SynReceived →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR) →
    condition row →
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l0 ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l0 ++ events)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l0 ++ events) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l0 ++ events) ∧
      DueInv deviceMtu mem laws after cs' (l0 ++ events) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l0 events (effNow s now).val
        (effNow s now).val ∧
      SynRecvDueTickOutcome row (effNow s now) closed current ∧
      (row.send.iss.val < row.send.max.val ∨
        (row.send.una = row.send.max ∧ row.retrans.first_handoff = .Deferred)) ∧
      (current.state = .SynReceived → (SynRecvProcArmTakenPlus cookieKey deviceMtu))

end TcpLayerTopHandshakeSynRecvDuePlus
