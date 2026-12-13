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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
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

/-- The translated TIME-WAIT deadline is reached at the arrival clock. -/
def TimeWaitArrivalDue
    (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = true

theorem timeWaitUserTimeout
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin)
    (state : row.state = .TimeWait) : row.user_timeout_at = seq.FAR := by
  obtain ⟨_, _, _, _, notBefore, _, active⟩ := selected.active
  have deadlines := notBefore.idle_deadlines_exact i row active.1
  have timeout : userTimeoutDeadline row = seq.FAR.val := by
    unfold userTimeoutDeadline
    simp [state]
  cases idle : row.idle
  · exact (deadlines.2.2.1 idle).2.1
  · exact UScalar.eq_of_val_eq ((deadlines.2.2.2.1 idle).2.trans timeout)

/-- The unresolved receive continuations, each indexed by the actual native
selected row. Live TIME-WAIT uses its observer facts. -/
structure CloseArrivalInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop where
  time_wait_due : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait → TimeWaitArrivalDue s row now → ArriveObl mem laws config key cookieKey deviceMtu s l h now b
  time_wait_stay : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
    ∀ cs inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
      ActiveRowInc deviceMtu mem laws s cs l i row inc → TwStayRel deviceMtu row after clock inc rx → TwStayOpen row after inc rx
  time_wait_retransmit : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait → row.incarnation.timers.retransmit = seq.FAR
  time_wait_timestamp : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait → ∀ cs inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened
  time_wait_challenge : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait →
    ∃ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s cs l ∧
      NotBeforeInv deviceMtu mem laws s cs l ∧ DueInv deviceMtu mem laws s cs l ∧
      ∀ inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val
  prepare_owed : 0 < s.owed_len.val → (Machines.Calls.OwesPrepare (tcpTakes mem) s now ∨ Machines.Calls.HeldBack (tcpTakes mem) s now)
  closing : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .Closing → ArriveObl mem laws config key cookieKey deviceMtu s l h now b
  last_ack : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .LastAck → ArriveObl mem laws config key cookieKey deviceMtu s l h now b
  peer_fin : ∀ i row, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row true →
    IsOpenDataState row.state → ArriveObl mem laws config key cookieKey deviceMtu s l h now b

end TcpLayerTopCloseArrivalRoute
