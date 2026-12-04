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
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ArrivePhase3ReopenTaken
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWaitResetFull
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWaitTaken
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.ArrivePhase3TimeWaitNoRoomTaken
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopFrame (Fld Obs Part RxQuiet TxQuiet appendOwn_agreed appendOwn_start)
open TcpLayerTopHandshakeSynRecvEndNextResumed (restoredRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwNoRoom

section top
open TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTimeWait

theorem arrive_phase3_timeWait_noRoom {M Bf Rn Rw Ow : Type}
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
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (noRoom : ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0)
    (room : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed))
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
  exact (arrive_phase3_timeWait_noRoom_taken mem laws config key now b hrel htarg htw
    hnot_tw hnot_ut unicast farRto noRoom room offerRead hR hRows hNb hDue).toTaken.toArriveObl

/-- An empty reset ring has room for a refused reopen. An inbound reset
uses the ordinary TIME-WAIT path without consulting that room. Each exit carries the
records step from the witness `cs`. -/
theorem arrive_phase3_timeWait_empty_or_rst_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b) (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (emptyOrRst : s.owed_len.val = 0 ∨
      ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (ordinary : (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      reopenTwScope row seg = false) → TimeWaitTakenRecords mem laws config key s cs l h now b) :
    TimeWaitTakenRecords mem laws config key s cs l h now b := by
  rcases emptyOrRst with empty | rst
  · have room : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) := by
      intro full
      have positive := rel.clock_inv.owed_cap_pos
      have capacity := congrArg UScalar.val full
      rw [empty, Slice.len_val] at capacity
      omega
    exact TcpLayerTopCloseArriveReopen.timeWait_reopen_cases target ordinary
      (fun stale => arrive_phase3_timeWait_stale_taken mem laws config key now b rel target
          state notDue notTimeout unicast farRto stale offerRead hR hRows hNb hDue)
      (fun zero => arrive_phase3_timeWait_noRoom_taken mem laws config key now b rel target
          state notDue notTimeout unicast farRto zero room offerRead hR hRows hNb hDue)
      (fun can => TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_taken mem laws config key now b
          rel target state notDue notTimeout farRto offerRead hR hRows hNb hDue can)
  · exact ordinary (fun decoded seg input =>
      TcpLayerTopCloseArriveReopen.reopenTwScope_false_of_rst row seg (rst decoded seg input))

#print axioms arrive_phase3_timeWait_noRoom

/-- A selected live TIME-WAIT arrival before its deadline, at a named witness `cs`
(`TcpLayerTopCloseArriveReopen.timeWait_reopen_cases`): an ordinary segment
(`arrive_phase3_timeWait_taken`), a stale SYN (`arrive_phase3_timeWait_stale_taken`), a
fresh SYN with no send room with the reset ring full (`arrive_phase3_timeWait_reset_full`)
or not (`arrive_phase3_timeWait_noRoom_taken`), and a reopen
(`arrive_phase3_reopen_taken`). Each exit carries the records step from `cs`. -/
theorem arrive_phase3_timeWait_live_records {M Bf Rn Rw Ow : Type}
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
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hchal_cs : ∀ inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val)
    (hopen_all : ∀ cs inc (c' : conn.Conn Bf Rn) (x : Rx) (now1 : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row c' now1 inc x → TwStayOpen row c' inc x) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b :=
  TcpLayerTopCloseArriveReopen.timeWait_reopen_cases htarg
    (fun ordinary => (arrive_phase3_timeWait_taken mem laws config key now b hrel htarg htw hnot_tw
      hnot_ut unicast farRto offerRead hR hRows hNb hDue hchal_cs ordinary
      hopen_all).toArriveOblRecords)
    (fun stale => (arrive_phase3_timeWait_stale_taken mem laws config key now b hrel htarg htw
      hnot_tw hnot_ut unicast farRto stale offerRead hR hRows hNb hDue).toArriveOblRecords)
    (fun zero => by
      by_cases full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)
      · exact arrive_phase3_timeWait_reset_full mem laws config key now b hrel htarg htw hnot_tw
          hnot_ut unicast farRto zero full prepare hR hRows hNb hDue
      · exact (arrive_phase3_timeWait_noRoom_taken mem laws config key now b hrel htarg htw hnot_tw
          hnot_ut unicast farRto zero full offerRead hR hRows hNb hDue).toArriveOblRecords)
    (fun can => (TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_taken mem laws config key now b
      hrel htarg htw hnot_tw hnot_ut farRto offerRead hR hRows hNb hDue can).toArriveOblRecords)

#print axioms arrive_phase3_timeWait_live_records
end top
end TcpLayerTopCloseArriveTwNoRoom
