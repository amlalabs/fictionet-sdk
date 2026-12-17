import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Rst.Host
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Classify
import TcpLayer.Lemmas.Handshake.SynSent.ConnRstRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.UnsentEcho
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.CloseRelOfRecords
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Trace.NoRoomAbortCloseTrace
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseInc
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentZeroMssAbort

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` with an acceptable
ACK that leaves no send room: RFC 9293 §3.10.7.3 with `noSendRoom` (§3.7.1).
`<SEQ=SEG.ACK><CTL=RST>` is queued and the row is reset; the record's log gains
the segment and the reset (`connRstOwe`), then the abort in response to the
segment (`.wire (.closed t .abort)`, `synSentNoRoomAbort`) and its `.aborted`
report. `hpath`: the row's path MSS leaves room past the Timestamps option. -/
theorem arrive_synSent_zeroMss_synAck_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroSynAckGuard laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded) :
    TcpLayerTopHandshakeSynSentDue.TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast_taken rel target ?_ (TcpLayerArriveSynMtu.ceRoute_of_row rel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, acceptable, zero, originalRoom⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  rw [← ackBits] at acceptable
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec, specAck, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    omega
  have zeroAt : ∀ (n : U64) (o : Bool), arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n, owes := o }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    intro n o
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact zero
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := rxRcvNxt row
          rcvWnd := rxRcvWnd row
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := .replyRst
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have cycle := bound.iss_min
  have issUna := bound.iss_le_una
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have flight := bound.send_room
  have cycleValue : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  -- The native arrival: the row is reset and the reply is `<SEQ=SEG.ACK><CTL=RST>`.
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  obtain ⟨ackL, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  have acceptableAt : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps) = false := by
    intro ack hlift
    rw [callTime, stampsEq]
    exact acceptable ack hlift
  obtain ⟨inRange, echoOff⟩ := Bool.or_eq_false_iff.mp (acceptableAt ackL lifted)
  have accepts : ((row.send.una < ackL) && (ackL <= row.send.max)) = true := by
    have inRange' := inRange
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inRange'
    change (¬ ackL.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ackL.val at inRange'
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ackL.val ∧ ackL.val ≤ row.send.max.val
    rw [una]
    omega
  let rowC : conn.Conn Bf Rn := { row with now := nativeClock }
  have matchedC := TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock
  have notSynRecv : ({ rowC with owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [state]
    intro impossible
    cases impossible
  obtain ⟨cm0, resetRun0, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowC with owes := true } notSynRecv
  have nativeArrive := TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_synAck_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowC decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes 0#u8
    ackL ackSet lifted inRange echoOff accepts noRst synSet (zeroAt nativeClock true)
  rw [resetRun0, bind_ok, TcpLayerTopHandshakeSynSentProcessStep.reset_for_ack_spec sg ackSet noRst,
    bind_ok] at nativeArrive
  have phaseSent := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have hours : TcpLayerUser.connSynTimestampOffer rowC = true → ourTsOffered inc.proto = true :=
    TcpLayerTopHandshakeSynSentZeroMss.ourTsOffered_of_row matchedC state phaseSent
  have hechoUnsent : x.seg.header.flags.ack = true →
      TcpEffect.echoesUnsent rowC sg.stamps =
        ((tcpLocalConfigOf config.receive_bytes deviceMtu key).checkSynSentTsEcho &&
          TcpProtoSpec.synSentUnsentEcho (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.proto x) :=
    fun _ => TcpLayerTopHandshakeSynSentUnsentEcho.echoesUnsent_eq_synSentUnsentEcho
      reads rows slot list matched state sent callTime optionsRep.ts segment
  have hseqX : x.seg.header.seq = UInt32.ofNat sg.seq.val := seqSpec
  have hackX : x.seg.header.ack = UInt32.ofNat sg.ack.val := specAck
  have hflagX : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := flagSpec
  have ackOn : x.seg.header.flags.ack = true := wireAck.trans ackSet
  have rstOff : x.seg.header.flags.rst = false := wireRst.trans noRst
  have synOn : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have clean := (rows.pre_sync_clean at_ row slot).2.2 state
  obtain ⟨act, actOk, -, replied, -, processed⟩ := TcpLayerTopHandshakeSynSentClassify.classify_synSent (net := netSwap (TcpSegmentRfc.netOf net))
    config.receive_bytes key matchedC decoded sg bytes 0#u8 _ x state sent
    (by omega) (by rw [cycleValue]; exact cycle) (by have := maxLimit; rw [limit] at this ⊢; omega)
    una clean.1 clean.2.2.2.2 hseqX hackX hflagX textEq textBound (Slice.len bytes) optionsRep segment
    hpath
    (by revert reverseNetwork; cases net <;> cases row.ends.network <;> intro h <;> first | rfl | exact h.elim)
    hours hechoUnsent nativeArrive
  have actCases : act = .process ∨ act = .replyRst :=
    action_of_actionOk_synSent_synAck _ inc.agreed inc.proto { x with d := { x.d with action := act } }
      phaseSent ackOn rstOff synOn actOk
  have isRst : act = .replyRst := by
    rcases actCases with isProc | isRst
    · cases (processed isProc).1
    · exact isRst
  subst isRst
  have action : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x := actOk
  have abort : synSentNoRoomAbort (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x := by
    rcases (replied rfl).2 with same | ⟨_, ab⟩
    · have closedState := congrArg (fun c : conn.Conn Bf Rn => c.state) same
      change conn.State.Closed = row.state at closedState
      rw [state] at closedState
      cases closedState
    · exact ab
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _
    intro impossible
    cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same
    rw [pairNetwork] at same
    cases same
    exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [callTime] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot
      ⟨notTimeWait, Or.inl (by rw [state]; exact conn.State.noConfusion)⟩).2
    rw [twFar] at flag
    cases flag
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    cases ce
    · have eq := baseObservation.1.1
      have owedEq : base.owed = s.owed :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
      have lenEq : base.owed_len = s.owed_len :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
      rw [owedEq, lenEq]
      exact originalRoom
    · have eq := baseObservation.1
      subst base
      exact originalRoom
  have geometry := baseRel.clock_inv
  obtain ⟨after, closed, rowsFinal, ends, present, ecr, tos, hop, item, closedRun, _, take, frame,
    count, atRow, other, ⟨cap, len, older, queuedItem⟩, endRead, _, resetMarks, itemEnds,
    itemTos, itemHop, itemPresent, itemStamp, itemEcho, itemMss, itemSeq, itemAck, itemFlags⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_synAck
      mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state sent
      clockAtMax oldClock quietAtClock far unaLimit una ackSet noRst synSet acceptableAt
      (zeroAt nativeClock true)
      geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
  -- The reset row.
  let replyRow : conn.Conn Bf Rn := { row with now := nativeClock, owes := true }
  have replyNotSynRecv : replyRow.state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [state]
    intro impossible
    cases impossible
  obtain ⟨cm, resetRun, deferred, sound⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    replyRow replyNotSynRecv
  have closedEq : closed = resetRow replyRow cm := TcpLayerArrive.ok_inj (closedRun.symm.trans resetRun)
  subst closedEq
  obtain ⟨tosZero, hopNone⟩ := resetMarks.1 (Or.inl rfl)
  have endMatch : ends = row.ends :=
    TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
      sourceEq.symm destEq.symm))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  let more : SendMore := { rstMore inc x m with diffserv := 0 }
  have itemMatches := owedItem_rstTx_closed item x m t present ecr hold matched fourTuple pairNetwork
    ackOn (itemEnds.trans endMatch) (itemTos.trans tosZero) (itemHop.trans hopNone) itemPresent
    itemStamp itemEcho (by rw [itemSeq]; exact hackX) itemAck itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) := fun hack => by rw [ackOn] at hack; cases hack
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have notCrossing :=
    TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
    (readAction _ pairNetwork) rfl outside
  have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseSent]; decide
  have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases pending : base.reports_owed
    · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases pending : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have bounds : TcpLayerTopFrame.RowBounds row :=
    TcpLayerTopFrame.rowBounds_of_rowsInv rows slot fourTuple
  have timeEq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prelude) effective = t := clock
  have stateFacts := matched.state_sync fourTuple
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
    omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← callTime, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨readsRst, -, noPending, protoRst⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (stamp := rstStamp present ecr) (hold := hold) (more := more)
    reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
    matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
    matched.no_pending_obl phaseStarted flightBound matched.path_room
    (by
      cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen, netSwap, TcpSegmentRfc.netOf]
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
          baseRel.clock_inv.device_mtu_range (fun e => nomatch e)
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
          baseRel.clock_inv.device_mtu_range
          (fun _ => (matched.v6_version fourTuple pairNetwork rfl).imp id
            (fun _ => by omega))) rfl
    challenge receive rfl stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
      (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched)⟩)
      (fun _ h => (h rfl).elim)
    notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip rows.handOffs_complete
  have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
    (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl rfl bounds noPending
  -- The host between the two halves: the reset queued, the row still in SYN-SENT.
  obtain ⟨finalRead, backFinal, readFinal, mutFinal⟩ := laws.rows.1 rowsFinal at_
  rw [atRow] at readFinal
  obtain rfl := TcpLayerArrive.ok_inj readFinal
  obtain ⟨midCount, midRows⟩ := laws.rows.2.1 rowsFinal at_ _ backFinal mutFinal replyRow
  let sMid : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := backFinal (some replyRow)
      owed := after.owed
      owed_len := after.owed_len }
  have afterRows : after.rows = rowsFinal := by rw [frame]
  have midAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sMid.rows at_ = ok (some replyRow) := by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backFinal (some replyRow)) at_ = _
    rw [midRows, ite_eq_left rfl]
  have midOther : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sMid.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j := by
    intro j ne
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backFinal (some replyRow)) j = _
    rw [midRows, ite_eq_right ne]
    exact other j ne
  have midCnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sMid.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows := midCount.trans count
  have stepA := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx
    (s' := sMid) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (more := more) (item := item) (ow := true)
    baseRel reads rows notBefore due slot (Or.inl state) list matched phaseStarted pairNetwork
    rfl stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
      (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched)⟩)
      (fun _ h => (h rfl).elim)
    notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip clockAtMax rfl cap len room
    older queuedItem (by rw [timeEq]; exact itemMatches) rfl rfl rfl rfl rfl rfl
    midCnt midOther nativeClock oldClock (Nat.le_refl _) midAt
    (fun _ => rfl) (by rw [timeEq]; exact matchedAfter)
  obtain ⟨relA, atA, onTimeA⟩ := stepA
  rw [clock] at relA atA onTimeA
  -- The record logs after the reset half, as the reset step builds them.
  let nm := slotRecordId at_ row
  let specNet := netSwap (TcpSegmentRfc.netOf net)
  let txA := rstTx specNet x.seg t (rstStamp present ecr) hold
  let evA : CallsEv Msg := .connRstOwe t nm inc.pair x m txA more
  let inc2 := TcpLayerTopHandshakeConnRstStep.rstInc inc x m txA more
  let csA : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have readsA : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ prelude ++ [evA])) csA (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst]
    exact readsRst
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent txA] := protoRst
  have hne : x.d.action ≠ .process := by change RxAction.replyRst ≠ .process; decide
  have hinc_mem : inc ∈ cs nm := by rw [list]; simp
  have hquiet_tx := TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx specNet x.seg t (rstStamp present ecr) hold
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx specNet
    inc.agreed inc.proto x t (rstStamp present ecr) hold _ rfl matched.no_owed_rst rfl matched.not_ended
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne notCrossing]
    exact rows.all_syns_ws nm matched.in_names inc hinc_mem
  have hlive : row.state ≠ .Closed := by rw [state]; intro impossible; cases impossible
  have H : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws base sMid cs csA (l ++ prelude) [evA] x.t at_ row
      replyRow init inc inc2 :=
    { slot := slot, at_row := midAt, count := midCnt, other := midOther,
      generation_eq := rfl, cs_nm := list, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := matched, quiet := TcpLayerTopHandshakeConnRstHost.quietOf_connRst rfl,
      clk_le := by show base.clock.val ≤ nativeClock.val; rw [clockAtMax]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => h0 }
  have matchedReply : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ prelude ++ [evA]) nm replyRow inc2 :=
    TcpLayerTopFrameHost.rowMatchesInc_owes true matchedAfter
  have rowsA := TcpLayerTopFrameHostRows.rowsInv_after H reads rows readsA relA.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes H rows hlive oldClock matchedReply hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same H rows rfl rfl) hlive (fun _ => rfl)
    TcpLayerTopHandshakeConnRstHost.noHandOff_connRst
  have notBeforeA := TcpLayerTopFrameHostDue.notBefore_after H rows notBefore
    (TcpLayerTopFrameHostDue.changedNotBefore_now H notBefore oldClock
      (fun htw => by rw [state] at htw; cases htw))
  have dueA := TcpLayerTopFrameHostDue.due_after H rows due
    (TcpLayerTopFrameHostDue.changedDue_now_owes H due (fun _ => rfl)
      (by rw [hproto2']; exact howed2) (by rw [hproto2']; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := txA) rfl
        (by rw [hproto2']; simp) hne))
  -- The abort half: the reset row written back CLOSED.
  obtain ⟨midRead, backMid, readMid, mutMid⟩ := laws.rows.1 sMid.rows at_
  rw [midAt] at readMid
  obtain rfl := TcpLayerArrive.ok_inj readMid
  have midSlot : SlotSome mem sMid at_ replyRow := by
    obtain ⟨n0, hn0, hlt0, _⟩ := slot
    exact ⟨n0, by rw [midCnt]; exact hn0, hlt0, midAt⟩
  have replyTuple : HasFourTuple replyRow.state := fourTuple
  have replyReset : replyRow.reset = .None := rows.live_no_reset at_ row slot hlive
  have midClock : sMid.clock = nativeClock := rfl
  have entriesA : entries inc2.log = entries inc.log ++ [.received x m, .sent txA more] := by
    show entries (TcpLayerTopRecoverable.extendLast { inc with own := inc.own ++ [.entry (.received x m)] }
      (.entry (.sent txA more))).log = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry]
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) ++ [.sent txA more] = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
    simp; rfl
  obtain ⟨relB, atB, -, -, -, -, -, -, -, onTimeB⟩ := TcpLayerTopTimersTickCloseRel.tick_close_rel_of_cs (notHandOff := by decide)
    (adv := false) (fresh := false) (expired := false) (cause := .abort) (r := .aborted)
    (crRow := .Aborted) (row1 := resetRow replyRow cm)
    relA readsA rowsA notBeforeA dueA midClock midSlot mutMid replyTuple rfl rfl rfl rfl rfl
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl rfl rfl rfl rfl rfl (Bool.or_false _).symm
    (by intro same; cases same) (fun _ same => by cases same)
    ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    (fun cs0 hold0 cs' l' => reset_slot_inv hold0 replyTuple replyReset
      (fun same => by simp at same) (fun same => (Bool.or_eq_false_iff.1 same).1)
      sound deferred)
    (by
      intro inc' net' _ lastInc rmi netInc traceInc timesInc
      have lastEq : (csA (slotRecordId at_ replyRow)) = init ++ [inc2] := ite_eq_left rfl
      rw [lastEq] at lastInc
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at lastInc
      subst lastInc
      have netEq : net' = specNet := by
        have samePair : HostForm.network inc2.pair = some specNet := pairNetwork
        rw [samePair] at netInc
        exact (Option.some.inj netInc).symm
      subst netEq
      have stateSync := rmi.state_sync replyTuple
      have replyState : replyRow.state = .SynSent := state
      have twA := stateSync.1
      have laA := stateSync.2.2.1
      rw [replyState] at twA laA
      have phaseReply : phase inc2.agreed inc2.proto = .synSent :=
        TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row rmi state sent
      rw [entriesA] at traceInc timesInc
      have shape : entries inc2.log ++ closeEntries nativeClock.val false false false .abort .aborted =
          entries inc.log ++ [.received x m, .sent txA more, .wire (.closed nativeClock.val .abort),
            .report nativeClock.val .aborted] := by
        rw [entriesA]; simp [closeEntries]
      rw [shape]
      have noPend : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (entries inc.log ++ [.received x m, .sent txA more]) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
        rw [← entriesA]; exact noPending
      obtain ⟨t1, t2, -, -, -, t6, t7⟩ := TcpLayerTopHandshakeSynSentZeroMssTrace.noRoomAbort_close_trace
        (tcpLocalConfigOf config.receive_bytes deviceMtu) key specNet 0 tcpEndpointConfig inc.agreed (entries inc.log)
        inc.start.isReopened x m txA more nativeClock.val traceInc (by exact_flag noPend) timesInc abort
        (by rw [← entriesA]; exact rmi.not_ended) (by rw [← entriesA]; exact rmi.not_awaiting_rst)
        (by rw [← entriesA]; exact phaseReply)
        (by rw [← entriesA]; exact laA) (by rw [← entriesA]; exact twA)
      exact ⟨t1, t2, t6, t7⟩)
  -- The host the Rust leaves reads the same as the one the abort half ends in.
  obtain ⟨finCount, finRows⟩ := laws.rows.2.1 sMid.rows at_ _ backMid mutMid (resetRow replyRow cm)
  have obs : TcpLayerTopDataGeneralDefs.TcpObsEq mem after
      (raiseFlags (resetRow replyRow cm) { sMid with rows := backMid (some (resetRow replyRow cm)) }) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [frame]; rfl
    · show _ = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (backMid (some (resetRow replyRow cm)))
      rw [afterRows, finCount, midCnt, count]
    · intro j
      show _ = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backMid (some (resetRow replyRow cm))) j
      rw [afterRows, finRows]
      by_cases same : j = at_
      · rw [ite_eq_left same, same, atRow]
      · rw [ite_eq_right same, midOther j same, other j same]
  have related := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq obs relB
  rw [callTime] at related
  rw [callTime] at atB
  rw [callTime] at onTimeB
  refine ⟨at_, after, evA :: (closeEntries t false false false .abort .aborted).map
    (closeEv (slotRecordId at_ replyRow) (endsToPair replyRow.ends)), take, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc, List.singleton_append] using related
  · intro e member te recorded
    rcases List.mem_cons.mp member with rfl | inner
    · exact atA _ (List.mem_singleton_self _) te recorded
    · exact atB e inner te recorded
  · intro recoverable
    have both := onTimeB (onTimeA recoverable)
    simpa only [List.append_assoc, List.singleton_append] using both

theorem arrive_synSent_zeroMss_synAck
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroSynAckGuard laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  (arrive_synSent_zeroMss_synAck_taken rel target state sent quiet hpath controls).toArriveObl

#print axioms arrive_synSent_zeroMss_synAck

end TcpLayerTopHandshakeSynSentZeroMssAbort
