import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.WaitReceipt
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Due.DueClosedCase
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.SynSentDueTickPlus
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckReactOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.ProcRow.SynAckTextTakenOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.UnsentPlus
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.ArriveSynSentCrossingPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.ArriveSynSentProcessTakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.ArriveSynSentZeroMssBarePlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.ArriveSynSentQuietPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.FinishSynSentDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Folds.SynRecvArmUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Dispatch.FreeKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_phase3_to_general take_no_match_eq)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusProc TcpLayerTopDataPhaseSelectPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynSentFolded TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentDuePlus TcpLayerTopHandshakeSynSentProcess
open TcpLayerTopHandshakeSynSentZeroMss TcpLayerTopHandshakeSynSentZeroMssAbort
open TcpLayerTopHandshakeSynSentCrossingArrive TcpLayerTopHandshakeSynSentCrossingStep
open TcpLayerTopHandshakeSynSentEstArrive TcpLayerTopHandshakeSynSentEstReact
open TcpLayerTopHandshakeSynSentDropStep TcpLayerTopHandshakeSynSentResetStep
open TcpLayerTopHandshakeSynSentDropRow TcpLayerTopHandshakeSynSentConnRstRow
open TcpLayerTopHandshakeConnRstStep
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Full quiet `SYN-SENT` peer-`<SYN>` process dispatcher over `ArriveOblPlus`
(covering both room and full reset ring). -/
theorem arrive_synSent_process_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
  · exact arriveOblPlus_of_takenArriveOblPlus
      (arrive_synSent_process_taken_plus H room addresses network datagram decode syns
        admitted find selected state sent quiet process)
  · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
      Nat.le_antisymm H.clock_inv.owed_len_le (Nat.le_of_not_gt room)
    obtain ⟨v, mssRead⟩ := send_mss_for_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps)
    by_cases zero : v = 0#u64
    · subst zero
      exact TcpLayerTopRowsInvPlusFolds.arrive_synSent_zeroMss_full_plus H prepare addresses network datagram decode unicast
        syns admitted find selected state sent quiet process mssRead full
    · have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row
          ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
          syns, admitted, find, selected, rfl⟩
      have controls := same_decoded_loc (proto := proto) addresses network datagram decode
      obtain ⟨synSet, noRst, acceptable⟩ := process
      by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
      · obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
        obtain ⟨sg, segRun, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
        by_cases text : TcpLayerTopHandshakeSynSentEstText.Textual sg = true
        · exact arriveOblPlus_of_takenArriveOblPlus (TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextTakenOk (cookieKey := cookieKey) (deviceMtu := deviceMtu)
            (synSentFactsOk_of_records (cookieKey := cookieKey) (deviceMtu := deviceMtu)) (synAckReactOk (cookieKey := cookieKey) (deviceMtu := deviceMtu)) H target state sent quiet
            (controls (fun bs d => SynSentSynAckTextGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row d bs)
              ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
                fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact text⟩))
        · exact arrive_synSent_synAck_bare_plus H target state sent quiet
            (controls (fun bs d => SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row d bs)
              ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
                fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact Bool.eq_false_iff.mpr text⟩)
      · exact arrive_synSent_crossing_plus H target state sent quiet
          (controls (fun _ d => SynSentCrossingGuard mem row d)
            ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, v, mssRead, zero⟩)

/-- Full due-timer sent `SYN-SENT` arrival over `ArriveOblPlus`, threading
`TcpTopInvPlus` through `synSent_due_tick_plus` into both closed-port and quiet
post-tick arms. -/
theorem arrive_synSent_due_sent_plus_obl
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv} (now0 : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      0 < s0.owed_len.val → OwesReply mem s0 now0)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem s slot row) (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hdue : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, traffic, input, addrRead, netRead,
    dataRead, synsRead, ceRead, _, _, _, _, _, _, _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, hroute⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy traffic decoded wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain ⟨_, _, _, r1⟩ := hsj; obtain ⟨_, _, _, r2⟩ := hslot
        rw [r1] at r2; obtain rfl := Option.some.inj (ok_inj r2)
        rw [hss]; exact conn.State.noConfusion)
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (by simp [hss]))
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now; rw [hstep_s] at hs1; exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic (effNow s now) deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem s final now proto dg haddr hnet hbytes hsy ceRead
        rel.clock_inv.device_mtu_eq (hroute.trans htg) hunicast
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  obtain ⟨_, sameRowsS, _, clockTimeS, steppedRel, steppedReads, steppedRows, steppedNB, steppedDue,
    atClock, onTimeClock⟩ := TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rowsPlus.1 nb due
  have steppedRec : RecordsInv deviceMtu laws (stepped s now) cs := recordsInv_of_rows_eq rowsPlus.2 sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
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
  have free := free.of_same_rows hrowsSame0 heq0.cookies heq0.cookieSentAt
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synSent_due_tick_plus s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hss hsent
      ⟨by rw [heff_clk]; exact hdue.1, hdue.2⟩
      (TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now rel reads rowsPlus
        hslot)
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t0 ht0
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t0 ht0
    · exact atTick e h2 t0 ht0
  have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec; simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus.1
  have hfour_s : HasFourTuple row.state := by rw [hss]; trivial
  cases outcome with
  | closed _ hcl =>
    refine TcpLayerTopJoin.synSent_waits_redispatch hslot_after hcl (hframe.count.trans hrowsSame0.1)
      (fun j other => (hframe.other j other).trans (hrowsSame0.2 j)) ?_
    exact finish_synSent_due_closed_plus (v6ev := v6ev) rel (prepare now H) haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast
      (fun noRst => synSent_sent_controlOnly (proto := proto) rel hslot hss hsent
        haddr hnet hbytes hdec hsg hfind noRst) hfour_s
      hs0_clk_eq hs0_owed hs0_owed_len s0RowsPlus.1
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hPlus_after hAt hOT hpublic
  | synSent _ hss1 hnowEq hsent1 hends hnotWake hnotFar =>
    refine TcpLayerTopJoin.synSent_waits_retained H haddr hnet hbytes hdec hunicast hfind hslot hss
      (TcpLayerTopJoin.tick_run_of_slots laws hslot_s0 hslot_after htick) hss1 ?_
    have hfour_ss1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_ss1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
    have hwf' := (hRows_after.slot_wf slot current hslot_after).connected hfour_ss1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have hmax_lt := hwf'.max_lt_limit
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.una_le_next hwf'.next_le_max
      omega
    rcases quiet_synSent_partition hsent1 hnotWake huna' hRel_after.clock_inv.owed_len_le
        (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment)
        (stamps := decodedStamps decoded) with
        quiet | full | process
    · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      obtain ⟨action, outcomeQuiet⟩ := quiet.2.2
      have htaken := arrive_synSent_quiet_taken_plus (outcome := action) hPlus_after htarg_after
        hss1 (Or.inl hsent1) (by rw [hclkAfter]; exact hnotWake)
        (same_decoded_loc (proto := proto) haddr hnet hbytes hdec
          (fun _ d => SynSentQuietOutcome laws after
            ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now)) current
            d.fields.flags d.fields.acknowledgment (decodedStamps d) action)
          (by rw [hclkAfter]; exact outcomeQuiet))
      exact arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hPlus_after hAt hOT hpublic htaken
    · have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
        have howedEq : (owedLaw laws).view after.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (hframe.owed.trans hs0_owed)
        have hfullVal : after.owed_len.val = ((owedLaw laws).view after.owed).length := full.1
        rw [hlenEq, howedEq] at hfullVal; rw [hfullVal]; exact rel.clock_inv.owed_cap_pos
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [hsg_fl]; exact full.2.2.2.2.1
      have hfull_after : QuietSynSentFullReset laws after
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now))
          current decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) := by
        rw [hclkAfter]; exact full
      have hobl := TcpLayerTopRowsInvPlusFolds.arrive_synSent_full_reset_plus (proto := proto) hPlus_after
        (prepare (effNow s now) hPlus_after) haddr hnet hbytes hdec hunicast hsy hign
        hfind_after hslot_after hss1 hfull_after
      exact arriveOblPlus_of_open_tick_owed_pos hpos_s (prepare now H)
        (synSent_sent_controlOnly (proto := proto) rel hslot hss hsent haddr hnet hbytes hdec hsg
          hfind hnoRst)
        hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg
        hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal
        hnotFar hnowEq hPlus_after hAt hOT hpublic hobl
    · have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [hsg_fl]; exact process.2.1
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      have hproc_after : SynSentProcessGuard current
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now))
          decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) := by
        rw [hclkAfter]; exact process
      by_cases hpos_s : 0 < s.owed_len.val
      · have hobl := arrive_synSent_process_plus (proto := proto) hPlus_after (prepare (effNow s now) hPlus_after)
          haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1 hsent1
          (by rw [hclkAfter]; exact hnotWake) hproc_after
        exact arriveOblPlus_of_open_tick_owed_pos hpos_s (prepare now H)
          (synSent_sent_controlOnly (proto := proto) rel hslot hss hsent haddr hnet hbytes hdec hsg
            hfind hnoRst)
          hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg
          hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal
          hnotFar hnowEq hPlus_after hAt hOT hpublic hobl
      · have hroom_after : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have h0 : after.owed_len.val = 0 := by rw [hlenEq]; omega
          rw [h0]; exact hRel_after.clock_inv.owed_cap_pos
        have htaken := arrive_synSent_process_taken_plus (proto := proto) hPlus_after hroom_after
          haddr hnet hbytes hdec hsy hign hfind_after hslot_after hss1 hsent1
          (by rw [hclkAfter]; exact hnotWake) hproc_after
        exact arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast
          hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after
          hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hPlus_after hAt hOT hpublic htaken

/-! ## Section 5: Top-level drop-in `synSent` leaf for `recordsPreserved_arrive_of_leaves` -/

/-- **Drop-in `synSent` leaf for `TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves`:**
discharges a decoded unicast transport arrival matching a `SYN-SENT` row over
`TcpTopInvPlus` (`ArriveOblPlus`). -/
theorem arrive_synSent_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv} (now0 : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      0 < s0.owed_len.val → OwesReply mem s0 now0)
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  classical
  by_cases sent : row.send.iss.val < row.send.max.val
  · by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
        row.timers.wake < seq.FAR
    · exact arrive_synSent_due_sent_plus_obl (v6ev := v6ev) H prepare
        addresses network datagram decode unicast
        syns admitted find selected state sent due
    · obtain ⟨_, tick, kept⟩ := TcpLayerTopJoin.synSent_quiet_tick H selected state due
      refine TcpLayerTopJoin.synSent_waits_retained H addresses network datagram decode unicast find selected state tick kept ?_
      obtain ⟨_, _, rows, _, _, _⟩ := H.witness_records
      have tuple : HasFourTuple row.state := by rw [state]; trivial
      have unaNext := ((rows.slot_wf slot row selected).connected tuple).una_le_next
      have nextMax := ((rows.slot_wf slot row selected).connected tuple).next_le_max
      have limitBound := ((rows.slot_wf slot row selected).connected tuple).max_lt_limit
      have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have unaBound : row.send.una.val < 2 ^ 62 := by rw [limit] at limitBound; omega
      rcases quiet_synSent_partition sent due unaBound H.clock_inv.owed_len_le
          (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment)
          (stamps := decodedStamps decoded) with
          quiet | full | process
      · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
        have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
          ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
            syns, admitted, find, selected, rfl⟩
        obtain ⟨action, outcome⟩ := quiet.2.2
        exact arrive_synSent_quiet_plus (outcome := action) H target state (Or.inl quiet.1) quiet.2.1
          (same_decoded_loc (proto := proto) addresses network datagram decode
            (fun _ d => SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
              row d.fields.flags d.fields.acknowledgment (decodedStamps d) action)
            outcome)
      · exact TcpLayerTopRowsInvPlusFolds.arrive_synSent_full_reset_plus H (prepare now H) addresses network datagram decode
          unicast syns admitted find selected state full
      · exact arrive_synSent_process_plus H (prepare now H) addresses network datagram
          decode unicast syns admitted find selected state sent due process
  · exact TcpLayerTopHandshakeSynSentPlusJoin.arrive_synSent_unsent_plus H (prepare now H)
      (fun hP hpos => prepare (effNow s now) hP hpos) unheld proto dg src dst net bytes decoded
      sy slot row addresses network datagram decode unicast syns admitted find selected state
      (Nat.le_of_not_gt sent) v6ev free

end

#print axioms arrive_synSent_process_plus
#print axioms arrive_synSent_due_sent_plus_obl
#print axioms arrive_synSent_plus

end TcpLayerTopRowsInvPlusArriveSynSent
