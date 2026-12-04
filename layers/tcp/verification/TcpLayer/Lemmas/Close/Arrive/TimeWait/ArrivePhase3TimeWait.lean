import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Close.Arrive.Reopen.ArrivePhase3ReopenOrStay
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWaitResetFull
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWaitTaken
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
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
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

theorem arrive_phase3_timeWait_stale {M Bf Rn Rw Ow : Type}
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
    (staleInput : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false)
    (offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened) :
    ArriveObl mem laws config key s l h now b :=
  by
    obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
    exact (arrive_phase3_timeWait_stale_taken mem laws config key now b hrel htarg htw
      hnot_tw hnot_ut unicast farRto staleInput offerRead hR hRows hNb hDue).toTaken.toArriveObl

theorem arrive_phase3_timeWait {M Bf Rn Rw Ow : Type}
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
    (challengeRead : ∃ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧
      NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
      ∀ inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val)
    (hno_reop_all : ∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i)) →
      reopenTwScope row seg = false)
    (hopen_all : ∀ cs inc (c' : conn.Conn Bf Rn) (x : Rx) (now1 : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row c' now1 inc x → TwStayOpen row c' inc x) :
    ArriveObl mem laws config key s l h now b :=
  by
    obtain ⟨cs, hR, hRows, hNb, hDue, hchal_cs⟩ := challengeRead
    exact (arrive_phase3_timeWait_taken mem laws config key now b hrel htarg htw hnot_tw
      hnot_ut unicast farRto offerRead hR hRows hNb hDue hchal_cs hno_reop_all
      hopen_all).toTaken.toArriveObl

/-- A live TIME-WAIT arrival takes the verified reopen path or the stay path,
using the guard computed from the received segment. -/
theorem arrive_phase3_timeWait_live {M Bf Rn Rw Ow : Type}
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
    (noRoom : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
      ArriveObl mem laws config key s l h now b)
    (ordinary : (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        reopenTwScope row seg = false) → ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_or_stay now b hrel htarg htw hnot_tw
    hnot_ut farRto offerRead ?_ ?_ ?_
  · exact ordinary
  · intro stale
    exact arrive_phase3_timeWait_stale mem laws config key now b hrel htarg htw hnot_tw hnot_ut
      unicast farRto stale offerRead
  · intro zero
    by_cases full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)
    · obtain ⟨cs, hR, hRows, hNb, hDue⟩ := hrel.witness
      exact (arrive_phase3_timeWait_reset_full mem laws config key now b hrel htarg htw
        hnot_tw hnot_ut unicast farRto zero full prepare hR hRows hNb hDue).toArriveObl
    · exact noRoom full zero

#print axioms TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait
#print axioms TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_live

end TcpLayerTopCloseArriveTimeWait
