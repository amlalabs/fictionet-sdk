import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRouteQuiet
import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited.Agree
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.ClassifySynReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Inputs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.OutcomeTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SentDue.SynRecvDueTickPlus
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.GeneralKeepsAwaited
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeSynRecvDuePlus: arrive_synRecv_due_sent_plus and the due arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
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
open TcpLayerTopRowsInvPlusTimers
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

theorem arrive_synRecv_due_selected_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
      0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now)))
    (condition : conn.Conn Bf Rn → Prop)
    (tickSelected : SelectedSynRecvDueTick mem laws config key cookieKey deviceMtu s l h now condition) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => condition row ∧
        row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨conditionRow, hwake_le, hwake_lt⟩ v6ev
  have rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, hroute⟩ :=
    TcpLayerCookieStash.take_with_mtu_route now net bytes sy ce decoded wireSeg rel hdec
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (fun _ => ⟨hwake_le, hwake_lt⟩))
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes sy ce (effNow s now) deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s final now proto dg
      haddr hnet hbytes hsy ceRead (hroute r final htg) hunicast
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv deviceMtu laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome, origin,
    procTaken⟩ :=
    tickSelected reads rowsPlus hslot s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0
      hsr ⟨by rw [heff_val]; exact hwake_le, hwake_lt⟩ conditionRow
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hR_after : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) := by simpa only [events, List.append_assoc] using afterReads
  have hRowsPlus_after : RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus
  have hRows_after : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events) := hRowsPlus_after.1
  have hNB_after : NotBeforeInv deviceMtu mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterNB
  have hDue_after : DueInv deviceMtu mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterDue
  have hfour_s : HasFourTuple row.state := by rw [hsr]; trivial
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  have hcontrol (notReset : ((sg.flags &&& arrive.RST) != 0#u8) = false) :
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rcases origin with sent | ⟨empty, marker⟩
    · exact synRecv_sent_controlOnly (proto := proto) rel hslot hsr sent haddr hnet hbytes hdec hsg
        hfind notReset
    · obtain ⟨inc, last, matched, _⟩ :=
        TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot hfour_s
      have recovery := rowsPlus.recovery hslot last
      have position := (recovery.retryDeferred hfour_s empty marker).1
      exact synRecv_controlOnly_of_rto_or_ack (proto := proto) reads hslot hsr last matched
        haddr hnet hbytes hdec hsg hfind (.inl ⟨_, position⟩) notReset
  cases outcome with
  | closed _ hcl =>
    exact finish_synRecv_due_closed_case_of_control (v6ev := v6ev) rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hsr hcontrol
      (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hRel_after hAt hOT hpublic
  | listen _ hlis _ _ hport hbound hpassive _ =>
    have htakes_after := listenerTakes_after_return_listen steppedReads s0Rows hframe hslot_s0
      hsr hpassive hslot_after hlis hport hbound hfind_s0
    exact finish_synRecv_due_listen_case_of_control (v6ev := v6ev) prepare haddr hnet hbytes hdec hsg
      hsy hign hign_sg hunicast hcontrol hs0_clk_eq hs0_owed_len hfind_s0
      htick hframe htakes_after hslot_after hlis hafter_clk heff_clk hRel_after hAt hOT hpublic
  | synRecv _ hsr1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_sr1 : HasFourTuple current.state := by rw [hsr1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_sr1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hsr1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hsr1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hnotWakeMax : ¬ (current.timers.wake.val ≤ max (Machines.callTime (effNow s now)) after.clock.val ∧
        current.timers.wake < seq.FAR) := by rw [hafter_clk]; clock_max; exact hnotWake
    let metadata : CallsBelow Msg → Prop
      | .host (.segment source _ item) =>
          item.facts.returnRoute = none ∧
          item.facts.sourceUnspecified = unspecifiedSource source ∧
          item.facts.ce =
            (decide (dg.traffic_class.val % 4 = 3))
      | _ => True
    have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
      rw [← below]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
    have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ceRead
    obtain ⟨eff', after0, after2, back2, sg', ends', F⟩ :=
      TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front (effNow s now) dg src dst net bytes sy ce
        input decoded wireSeg slot current hRel_after hnet hdec hsy hign hfind_after hslot_after hsr1
        hnotWakeMax hrec_raw hseg_hdr inputBytes sourceMatch (broadcast.trans hunicast) broadcast
        sourceValid pairNet
    have htake_arr_after : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem after net bytes sy true (effNow s now)
         else Tcp.take mem after net bytes sy (effNow s now)) = ok (r, s') →
        (tcpTakes mem).arrive after (effNow s now) (.Upward (.Transport proto dg)) = ok (.Done, s') := by
      intro r s' ht
      refine TcpLayerArriveSynMtu.takes_arrive_of_ceRoute (r := r)
        (TcpLayerArriveSynMtu.ceRoute_of_quiet hRel_after
          ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
            hfind_after, hslot_after, rfl⟩ (by rw [hsr1]; nofun) (by rw [hsr1]; nofun) (by rw [hsr1]; nofun) hnotWakeMax)
        haddr hnet hbytes hsy ceRead ?_ hunicast
      rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
    obtain ⟨inc', hgl', hm', -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows_after hslot_after hfour_sr1
    obtain ⟨init', hcs_nm'⟩ := List.getLast?_eq_some_iff.mp hgl'
    have hwf' := (hRows_after.slot_wf slot current hslot_after).connected hfour_sr1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hmax_lt := hwf'.max_lt_limit
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.una_le_next hwf'.next_le_max
      omega
    obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := by
      obtain ⟨b, hb, _⟩ :=
        TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
          mem after2 slot { current with now := eff' } sg' F.at2 hsr1 huna'
      exact ⟨b, hb⟩
    have hrw : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) →
        Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := fun _ => hwr_ok
    by_cases hU : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) ∧ wr = true
    · obtain ⟨hfull2, rfl⟩ := hU
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after2.owed_len = s.owed_len :=
          F.owed_len.trans (hframe.owed_len.trans hs0_owed_len)
        have howedEq : (owedLaw laws).view after2.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (F.owed.trans (hframe.owed.trans hs0_owed))
        have h1 := congrArg UScalar.val hfull2
        rw [Slice.len_val, hlenEq, howedEq] at h1
        rw [h1]; exact rel.clock_inv.owed_cap_pos
      have huntaken := TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel_after
        hslot_after hsr1 (prepareAfter hPlus_after) hfull2 hwr_ok hrec_raw hseg_hdr inputBytes
        below htake_arr_after
      have hnoRst' : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        have hflEq : sg'.flags = sg.flags := F.sg_fields.2.2.1.trans hsg_fl.symm
        rw [← hflEq]
        exact TcpLayerRowWouldOweReset.noRst_of_owes mem hwr_ok
      exact arriveObl_of_open_tick_owed_pos hpos_s prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
        hAt hOT hpublic
        (fun _ => hcontrol hnoRst') huntaken
    ·
      have hn' : current.now.val ≤ eff'.val := by
        rw [F.eff_eq]; exact Nat.le_trans (hRel_after.clock_inv.row_now_le slot current hslot_after)
          (Nat.le_max_right _ _)
      obtain ⟨rs', env'⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows_after hR_after
        hRel_after.no_wire_close hslot_after hsr1 hgl' hm' hsent1 (synRecv_crossingOffers_of_match hsr1 hm') eff' hn'
      have timedSlot' := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
        (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows_after hslot_after) hn'
      obtain ⟨reply', c'', hopen'⟩ :=
        TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
          { current with now := eff' } decoded sg' bytes ce (TcpEffect.rowSynOffer current sg') hsr1 timedSlot'
          F.text_fit F.text_limit
      obtain ⟨hseq', hack', hflags', hwin', hurg', _, htext', hstamp'⟩ := F.sg_fields
      have hsegRel' := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg' bytes
        wireSeg (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
        hseq' hack' hflags' hwin' hurg' htext' hstamp' F.text_limit
      have hrecvR' : Received (netSwap (netOf net)) input.bytes
          (.accept (arrOf src dst input wireSeg).arrival.segment) := by
        rw [inputBytes]; exact received_swap _ _ _ hrec_raw
      have hdisc' : (discardsSyn (arrOf src dst input wireSeg).arrival ||
          ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
            (netSwap (netOf net)).localGroup)) = false := by
        rw [F.disc, Bool.false_or]
        have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
        rw [localUnicast, Bool.and_false]
      have htaken : TakenArriveObl mem laws config key cookieKey deviceMtu after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) := by
        by_cases hawaited : current.incarnation.send_cold.crossing = .Awaited
        · obtain ⟨sack, sackLen, ce', run, hce', hceOn⟩ :=
            TcpLayerTopHandshakeSynRecvAwaited.arrive_open_with_awaited_run
              (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
              (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
              (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
              (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
              { current with now := eff' } decoded sg' bytes ce (TcpEffect.rowSynOffer current sg') hsr1 hawaited
          have splitRun := hopen'
          rw [run] at splitRun
          obtain ⟨c1, general, final⟩ := TcpLayerTopHandshakeSynRecvAwaited.awaited_split splitRun
          have mark : ∀ x : Rx, x.arrival = (arrOf src dst input wireSeg).arrival →
              x.d.verdict = rxVerd { current with now := eff' } (arrOf src dst input wireSeg).arrival.segment →
              x.d.action = .replyAck → c1.ack_owed = true → crossingSynAck inc'.proto x = true →
              ({ current with now := eff' } : conn.Conn Bf Rn).send_cold.crossing = .Awaited ∧
              seq.wire current.recv.irs = ok sg'.seq ∧
              (∃ ack, seq.lift_seq current.send.iss sg'.ack = ok ack ∧
                current.send.iss < ack ∧ ack ≤ current.send.max) := by
            intro x hx _ _ _ cross
            have reads := hRowsPlus_after.reads hslot_after hgl'
            have active := (reads.awaited_open hsr1 hawaited).1.1
            have hxseg : SegRel sg' x.seg := by
              show SegRel sg' x.arrival.segment
              rw [hx]; exact hsegRel'
            obtain ⟨peer, own⟩ :=
              reads.awaited_syns hsr1 active hawaited
            have unaIss := congrArg UScalar.val env'.una_iss
            have issUna := env'.send_iss_una
            have unaNext := env'.send_una_nxt
            have nextMax := env'.send_nxt_max
            have span := env'.send_span
            obtain ⟨irs, covering⟩ :=
              TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck
                { current with now := eff' } inc'.proto sg' x hxseg cross (by omega)
                env'.send_max_lim (by omega) peer own
            exact ⟨hawaited, irs, covering⟩
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              mark general
              (by have := TcpLayerStepClock.callTime_lt_far (effNow s now); have := hRel_after.clock_inv.clock_lt_far; show eff'.val < seq.FAR.val; rw [F.eff_eq]; omega) with ⟨classified, _⟩ | crossing
          · have unmarked : c1.incarnation.send_cold.crossing ≠ .Arrived :=
              TcpLayerTopHandshakeSynRecvAwaited.outcome_unmarked
                (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
                (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
                (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
                (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
                (rb := config.receive_bytes) (key := key) (net := netSwap (netOf net))
                (c := { current with now := eff' }) (c1 := c1)
                (a := inc'.agreed) (p := inc'.proto) (rs := rs') (t := eff'.val)
                (bts := input.bytes) (arv := (arrOf src dst input wireSeg).arrival)
                (sg := sg') (bytes := bytes) (sack := sack) (sack_len := sackLen)
                (ce := ce') (reply := reply') hsegRel' hsr1 hawaited
                TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited general classified
            have rowEq := TcpLayerTopHandshakeSynRecvAwaited.unmarked_final final unmarked
            rw [rowEq] at hopen'
            exact synRecv_of_outcome_taken_plus F hPlus_after hR_after hRowsPlus_after hNB_after
              hDue_after hslot_after hsr1 hcs_nm' hm' haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' hopen' hce' hceOn general classified (procTaken hsr1)
          · exact TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingTaken
              F hRel_after hR_after hRows_after hNB_after hDue_after hslot_after hsr1
              hcs_nm' hm' (hRowsPlus_after.reads hslot_after hgl')
              haddr hnet hbytes hsy ceRead ceEq hunicast (by rw [hseg_hdr]) inputLocal
              returnRoute below pairNet htake_arr_after wr hrw hU env' hsegRel'
              (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
              hopen' hce' general crossing final
              ⟨hm'.settings_reads.2.1, hm'.settings_reads.2.2.1,
                ((hRowsPlus_after.reads hslot_after hgl').challenge_sync hfour_sr1).2
                  config.receive_bytes key⟩
        ·
          obtain ⟨sack, sackLen, ce', hgen_eq, hce', hceOn⟩ :=
            TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              { current with now := eff' } decoded sg' bytes ce (TcpEffect.rowSynOffer current sg') hsr1 hawaited
          have hgen' : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { current with now := eff' } sg' bytes sack sackLen ce' = ok (reply', c'') := by
            rw [← hgen_eq]; exact hopen'
          have ordinary : ∀ y : Rx, y.arrival = (arrOf src dst input wireSeg).arrival →
              crossingSynAck inc'.proto y = false := by
            intro y _
            cases initial : (ourSyns inc'.proto).any (·.isInitialSyn) with
            | false => exact TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn y initial
            | true =>
              rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
                synRecv_crossingTaken_of_rowsInvPlus hRowsPlus_after hslot_after hsr1 hawaited hgl' initial]
              simp
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              (fun y hy _ _ _ cross => absurd cross (by rw [ordinary y hy]; decide)) hgen'
              (by have := TcpLayerStepClock.callTime_lt_far (effNow s now); have := hRel_after.clock_inv.clock_lt_far; show eff'.val < seq.FAR.val; rw [F.eff_eq]; omega) with
              ⟨classified, _⟩ | crossing
          ·
            exact synRecv_of_outcome_taken_plus F hPlus_after hR_after hRowsPlus_after hNB_after
              hDue_after hslot_after hsr1 hcs_nm' hm' haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' hopen' hce' hceOn hgen' classified (procTaken hsr1)
          · exact (hawaited crossing.awaited).elim
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken

/-- **Main theorem (sent `<SYN,ACK>`, carried `TcpTopInvPlus`):** a decoded unicast
transport segment arriving for a `SYN-RECEIVED` row whose `<SYN,ACK>` has already
been sent and whose timer is due at `max now s.clock` satisfies `ArriveObl`,
carrying `TcpTopInvPlus` across all five branches of `Tcp.tick_row_for_take` and
discharging `hco`, `hnc`, and `hchallenge` directly from `TcpTopInvPlus`. -/
theorem arrive_synRecv_due_sent_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (inputs : SynRecvDuePlusInputs mem laws config key cookieKey deviceMtu s l h now) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) := by
  refine arrive_synRecv_due_selected_plus H prepare inputs.prepareAfter
    (fun row => row.send.iss.val < row.send.max.val) ?_
  intro s0 cs l0 slot row reads rowsPlus selected rel steppedReads steppedRows nb due clock
    steppedSlot state wake sent
  have tickInputs := inputs.tickInputs cs slot row reads rowsPlus selected state sent
  obtain ⟨closed, after, current, events, cs', tick, frame, occupied, afterInv, afterReads, afterRows,
    afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synRecv_due_tick_plus rel steppedReads steppedRows nb due clock steppedSlot state sent wake
      tickInputs
  exact ⟨closed, after, current, events, cs', tick, frame, occupied, afterInv, afterReads, afterRows,
    afterNB, afterDue, atTick, onTimeTick, outcome, .inl sent, fun _ => inputs.hprocTaken⟩

/-- **Full due `SYN-RECEIVED` arrival dispatcher over `TcpTopInvPlus`:**
the `due` route of `connected_synRecv_crossing_plus_joined`, dispatching
unsent rows (`send.max ≤ send.iss`) to `unsent` and sent due rows to
`arrive_synRecv_due_sent_plus`. -/
theorem synRecv_due_arrive_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (unsent : SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)))
    (inputs : SynRecvDuePlusInputs mem laws config key cookieKey deviceMtu s l h now) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr hwake v6ev
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synRecv_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
      slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨hsent, hwake⟩ v6ev
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hsr ⟨Nat.le_of_not_gt hsent, hwake⟩ v6ev

#print axioms arrive_synRecv_due_sent_plus

#print axioms synRecv_due_arrive_plus

end TcpLayerTopHandshakeSynRecvDuePlus
