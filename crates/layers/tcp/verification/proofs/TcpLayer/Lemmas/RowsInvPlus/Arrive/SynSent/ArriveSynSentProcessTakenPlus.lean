import TcpLayer.Effect.Arrive.SynSentTimerStep
import TcpLayer.Lemmas.Handshake.SynSent.FirstValues
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare.Run
import TcpLayer.Lemmas.Handshake.SynSent.Est.Burst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Host
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Handshake.SynSent.Est.NoProc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Out
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.SynAckProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckReactOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Lemmas.Handshake.SynSent.Est.Records.RowRecordsSynAck
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Ten
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.ProcRow.SynAckTextTakenOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.UnsentEcho
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.CloseRelOfRecords
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynSentResend
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.ArriveSynSentCrossingPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.ArriveSynSentZeroMssBarePlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.ArriveSynSentZeroMssSynAckPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.SynSentCrossingStepRecords
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.PathRetry.Unacked
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_with_ce_phase3_to_general_received take_with_ce_no_match_eq)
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

/-- Quiet `SYN-SENT` bare `<SYN,ACK>` (`SYN-SENT` -> `ESTABLISHED`),
as `TakenArriveOblPlus`, discharging host step, `SavedEst`, `RowPathCong`, and `RowSackCong`. -/
theorem arrive_synSent_synAck_bare_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes) :
    TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  refine arrive_selected_of_general_step_unicast_taken_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H target ?_ (TcpLayerArriveSynMtu.ceRoute_of_row H.toRel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective cs r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due baseRecords clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, netSel, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by cases input.symm.trans hb; rfl
  subst packet
  rw [addresses] at addr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr)
  rw [netRead] at netSel; obtain rfl := Option.some.inj (ok_inj netSel)
  rw [datagram] at data; obtain rfl := ok_inj data
  rw [synsRead] at syns; obtain rfl := ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, positive⟩, bareAll⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  have bare := bareAll sg segment
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, textLen, stampsEq,
    flagSpec, specSeq, specAck, specWindow, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))
  have wireUrg : spec.header.flags.urg = ((sg.flags &&& arrive.URG) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_urg sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.URG))
  have wireFin : spec.header.flags.fin = ((sg.flags &&& arrive.FIN) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_fin sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.FIN))
  have wireEce : spec.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [flagSpec]; exact wire_bit_loc sg.flags arrive.ECE 6 (by simp [arrive.ECE_eq])
  have wireCwr : spec.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [flagSpec]; exact wire_bit_loc sg.flags arrive.CWR 7 (by simp [arrive.CWR_eq])
  have bareParts : ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ sg.text.val = 0 ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    have hb' := bare
    unfold TcpLayerTopHandshakeSynSentEstText.Textual at hb'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb'
    obtain ⟨⟨hu, ht⟩, hf⟩ := hb'
    refine ⟨hu, ?_, hf⟩
    have : ¬ (0 < sg.text.val) := fun hpos => ht (by scalar_tac)
    omega
  have specAckOn : spec.header.flags.ack = true := wireAck.trans ackSet
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have specUrgOff : spec.header.flags.urg = false := wireUrg.trans bareParts.1
  have specFinOff : spec.header.flags.fin = false := wireFin.trans bareParts.2.2
  have specDataNil : spec.data.length = 0 := by rw [← textLen]; exact bareParts.2.1
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addrRead)
  rw [netRead] at matchedNet; obtain rfl := Option.some.inj (ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ := pair_addrs_and_network_of_match families reverseNetwork
  rw [netSwap_eq_untaken] at pairNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ := TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
  let c : conn.Conn Bf Rn := { row with now := nativeClock }
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c
  let x : Rx := withSample (crossingRx c t (tcpOcts bytes.val)
    (dgArrival dg net spec) (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (synAckSample c sg tv)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, withSample, crossingRx, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]; cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]; cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  rw [netSwap_eq_untaken] at localAdmitted
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival; cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have boundUnaNext := bound.una_le_next
  have boundNextMax := bound.next_le_max
  have boundRoom := bound.send_room.1
  have cycle := bound.iss_min
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have shiftBound := bound.receive_shift_le
  have rttValid := bound.config_valid
  have rttBounded := bound.estimate_bounded
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  obtain ⟨rfin0, rbuf0, maxBound, shiftWanted, early0⟩ := (rows.pre_sync_clean at_ row slot).2.2 state
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due0, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due0
    rw [nativeAt] at dueTime; exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by simp [ClosingTimerInactive, state])).2
    rw [twFar] at flag; cases flag
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [send_mss_for_frame, stampsEq, isSome_map]; exact room0
  have roomAll : ∀ w, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { c with owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w → w ≠ 0#u64 := by
    intro w hw; rw [room] at hw; obtain rfl := ok_inj hw; exact positive
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  obtain ⟨good, echoRaw⟩ := Bool.or_eq_false_iff.mp (goodAll ack (by rw [← ackBits]; exact lifted))
  have echoOk : TcpEffect.echoesUnsent c sg.stamps = false := by
    change TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps = false
    rw [nativeAt, stampsEq]
    exact echoRaw
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have ackVal : ack.val = row.send.iss.val + 1 := by
    have h1 : row.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ row.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [una]
    exact ⟨by show row.send.iss.val < ack.val; omega, by show ack.val ≤ row.send.max.val; omega⟩
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.take_general_synSent_synAck_bare mem laws (bufLaw laws) base
      net bytes sy ce effective decode segment notIgnored nativeFind slot state sent clockAtMax
      oldClock quietAtClock far unaLimit ackSet lifted good echoOk accepts noRst synSet room positive
      shiftBound rttValid rttBounded
      (.of_wf (rows.slot_wf at_ row slot).planning.bounds maxLimit.le)
      (rows.slot_wf at_ row slot).recv_ring.2.1 bare
  have hwf := (rows.slot_wf at_ row slot).recv_ring
  obtain ⟨fx, sackCong⟩ := synSentFactsOk_of_records (cookieKey := cookieKey) (deviceMtu := deviceMtu) baseRel reads rows baseRecords slot state sent list matched
  have fxc : SynSentFacts c inc :=
    { ack_far := fx.ack_far, unacked_zero := fx.unacked_zero, urgent_clear := fx.urgent_clear,
      no_owed := fx.no_owed, ts_bytes_zero := fx.ts_bytes_zero,
      ts_bytes_at_le := fx.ts_bytes_at_le.trans oldClock, prev_loss_zero := fx.prev_loss_zero,
      ece_clear := fx.ece_clear, hold_clear := fx.hold_clear, early_far := fx.early_far,
      recovery :=
        TcpLayerTopRowRecovery.rowRecovery_frame fx.recovery [] (by rr_parts_by [])
          TcpLayerTopRowRecovery.RFld.all
          (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f) (by rr_fields),
      bytes_zero := fx.bytes_zero, contains := fx.contains, stamps_off := fx.stamps_off }
  have matchedC := TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock
  have noPeer := peerSyn_none_of_synSent state matched
  have phaseEq := phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨netPair, netPairEq, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  let net' := netSwap (TcpSegmentRfc.netOf net)
  have netEq : netPair = net' := Option.some.inj (netPairEq.symm.trans pairNetwork)
  subst netEq
  have eventsOld := traceOld.events_ok
  have noProc := TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have hfin0 := TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none matched state sent
    maxBound una traceOld
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProc
  have hnoCong := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_take_none_of_noProc traceOld noProc
  have hcn := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_none_of_noProc traceOld noProc
  have hnoLoss := TcpLayerTopHandshakeSynSentEstPreLog.no_lossDetected_of_noProc traceOld noProc
  have hrp := TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint fx.recovery state sent
    maxBound una
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hs := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matchedC state sent maxBound una
  have hlt : sg.text.val < 4294967296 := by rw [bareParts.2.1]; omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by rw [atEq, textEq]; omega
  obtain ⟨-, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf, hirsv,
      hnxtv, lower, upper, hkf, hsmss⟩ :=
    synAck_bare_after (lwB := bufLaw laws) (runsLaw laws) (c := c) state maxBound early0 rfin0
      fx.early_far hwf rttValid rttBounded ackSet lifted good echoOk accepts noRst synSet roomAll shiftBound
      hlt hfit arrival bare
  have hwfC := (rows.slot_wf at_ row slot).connected fourTuple
  have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hackmod : ack.val % 4294967296 = sg.ack.val := by
    have hl : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
      obtain ⟨ack', lifted', hv⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
      rw [lifted] at lifted'
      obtain rfl := ok_inj lifted'
      exact hv
    rw [hl]
    have hsb : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    exact TcpLayerTopDataProcPos.lifted_mod_eq _ _ (by rw [una]; omega) hsb
  have hackw : x.seg.header.ack = UInt32.ofNat ack.val := by
    show spec.header.ack = _
    rw [specAck]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hiss' : (sndState inc.agreed inc.proto).iss = some (sndState inc.agreed inc.proto).una := by
    rw [hs.iss, hs.una]
  have hnxt' : (sndState inc.agreed inc.proto).nxt = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hs.nxt, hs.una]
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, ackVal, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ]
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]; rfl
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice spec.mssValues (decoded.options.mss.map (·.val)) := by
    rw [optionsRep.mss]; exact choice spec.mssValues
  have wsHead : decoded.options.window_scale.map (·.val) = spec.wsValues.head? := optionsRep.ws
  have tsChoice : OptionChoice spec.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice spec.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [optionsRep.ts]; exact choice spec.tsValues
  have tsHead : decoded.options.timestamps.map TcpSegmentRfc.tsPair = spec.tsValues.head? := optionsRep.ts
  have stampsSome : sg.stamps.isSome = !spec.tsValues.isEmpty := by
    rw [stampsEq, Option.isSome_map]
    have h0 := congrArg Option.isSome tsHead
    rw [Option.isSome_map] at h0; rw [h0]; cases spec.tsValues <;> rfl
  let a' : Agreed := TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c decoded.options.mss
    decoded.options.window_scale row.agreed.receive_shift sg
  have oursNe : ourSyns inc.proto ≠ [] := by
    intro syns0; have ph := phaseEq; unfold phase at ph; rw [syns0] at ph
    split at ph; · cases ph
    · split at ph; · cases ph
      · simp at ph
  have hinit : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true :=
    fun o member => ourSyns_initial_of_noProc _ _ _ _ eventsOld noProc o member
  have hpeerDef : TcpLayerTier1.peerSendMss row.ends.network none = defaultSendMss net'.version := by
    have hrev := reverseNetwork
    cases net <;> cases hrow : row.ends.network <;> rw [hrow] at hrev <;> unfold NetMatches at hrev <;>
      first | exact False.elim hrev | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]; rfl)
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_agreedOk net'.version _ c decoded.options.mss
      decoded.options.window_scale row.agreed.receive_shift sg noProc rfl specSynOn oursNe
      (fun o member => ⟨hinit o member,
        by rw [(matched.syn_sent_syns state o member).1, shiftWanted]; rfl,
        (matched.syn_sent_syns state o member).2.1⟩)
      mssChoice hpeerDef wsHead (by rw [shiftWanted]; rfl) stampsSome
  have hest : established a' (inc.proto ++ [.received x]) = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_established inc.agreed a' noProc rfl specSynOn
      specAckOn hiss' hnxt' hak
  have hacks : acksNew a' inc.proto x = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_acksNew inc.agreed a' noProc rfl specAckOn hiss'
      hnxt' hak
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      a' (entries inc.log) x := by simp [ChallengeArrivalOk, x, withSample, crossingRx]
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t; rw [← nativeAt, clockAtMax]; exact Nat.le_trans before (Nat.le_max_right _ _)
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matched.in_names inc incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (cookieKey := cookieKey) (deviceMtu := deviceMtu) reads matched.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have hloc : m.localAddress = net'.localAddress := by
    refine ports.2.2.trans ?_
    have hp := pairNetwork
    unfold HostForm.network at hp
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hp <;> dsimp only [net'] <;> rw [← hp] <;> rfl
  have hcap : ∀ cap, (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).maxSndWndCap = some cap →
      (sndState a' (inc.proto ++ [.received x])).maxWnd ≤ cap :=
    fun cap hcap => by simp [tcpLocalConfigOf] at hcap
  obtain ⟨dataRtt, hdata, _⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
  have htsHead : x.seg.tsValues.head? =
      sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) := by
    show spec.tsValues.head? = _
    rw [← tsHead, stampsEq, Option.map_map]
    rfl
  have htsv : x.d.tsVal = sg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
    show decoded.options.timestamps.map _ = _
    rw [stampsEq, Option.map_map]
    rfl
  have hours : ∀ o ∈ ourSyns inc.proto,
      (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer c :=
    fun o member => (matched.syn_sent_syns state o member).2.1
  have htsOk : tsOkNow a' (inc.proto ++ [.received x]) =
      TcpLayerTopHandshakeSynSentEstFacts.stampedBy c sg :=
    synAck_tsOkNow (c := c) (mss := decoded.options.mss) (ws := decoded.options.window_scale)
      (shift := row.agreed.receive_shift) (seg := sg) (x := x) noProc rfl specSynOn oursNe hours
      stampsSome
  have hsndA : sndState inc.agreed inc.proto = sndState a' inc.proto :=
    TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a' inc.proto noProc
  have hafterSnd := TcpLayerTopHandshakeSynSentEstLog.sndState_synAck (a := inc.agreed) (a' := a')
    (p := inc.proto) (x := x) noProc rfl specAckOn hiss' hs.synAcked hnxt' hak
  have hadv : lt32 (sndState a' inc.proto).una (sndState a' (inc.proto ++ [.received x])).una =
      true := by
    rw [hafterSnd, ← hsndA]
    exact TcpLayerTopHandshakeSynSentEstKept.lt32_succ _
  have offset0 := TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair rows slot fourTuple pair
    pairNetwork ports.1 ports.2.1
  have offset : TcpLayerUser.connSynTimestampOffer c = true → c.send_cold.ts_offset.val =
      tcpTsOffset key net' x.seg.header.dstPort x.seg.header.srcPort % 4294967296 :=
    fun ho => offset0 (Or.inr ⟨state, ho⟩)
  have rttm : RttmOk net' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) a' inc.proto x :=
    synAck_rttmOk (c := c) (a := a') (p := inc.proto) (x := x) (seg := sg) (config.receive_bytes (slotRecordId at_ row))
      key net' rfl htv offset nativeAt.symm rfl specAckOn
      specRstOff (fun hon => htsOk.trans hon) hadv htsHead htsv
  have receive : RecvOk net' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) a' inc.proto x :=
    recvOk_synAck_rttm net' _ a' inc.proto x noProc
      (by rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' (p := inc.proto) noProc]
          exact phaseEq)
      (by rw [← hsndA, hs.iss, hs.una]) (by rw [← hsndA, hs.nxt, hs.una])
      (by rw [← hsndA]; exact hak) rfl rfl rfl rfl rttm rfl rfl rfl specSynOn specRstOff
      specAckOn received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
      (fun _ => (TcpLayerTopHandshakeSynSentUnsentEcho.echoesUnsent_eq_synSentUnsentEcho (cookieKey := cookieKey) (deviceMtu := deviceMtu) (x := x)
        reads rows slot list matched state sent nativeAt optionsRep.ts segment).symm.trans echoOk)
  obtain ⟨rtt, hobs, hrttSome, hrttNone, hkarnIdle, hcgSmss⟩ :=
    synAckReactOk (cookieKey := cookieKey) (deviceMtu := deviceMtu) (m := m) (a' := a') (x := x)
      (rowRecords_of_bump nativeClock oldClock ((baseRecords.records at_ row slot).last inc last))
      matchedC state sent maxBound una fxc noProc traceOld pairNetwork
      (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel (cookieKey := cookieKey) (deviceMtu := deviceMtu) baseRel reads list matched) ackSet lifted
      good hf rttValid rttBounded (rows.slot_wf at_ row slot).planning.bounds
      maxLimit.le
      (clockAtMax.trans_lt (Nat.max_lt.mpr
        ⟨TcpLayerStepClock.callTime_lt_far _, baseRel.clock_inv.clock_lt_far⟩)) hdata rfl rfl specAckOn specSynOn rfl hackw
      nativeAt.symm htsHead htv rfl htsOk entryTimes offset hports
  let cg := congOf after
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl)) ⟨rfl, rfl⟩
  have hurgNone : rxUrgentOffset a' inc.proto x = none := by
    unfold rxUrgentOffset rxUrgent
    rw [show x.seg.header.flags.urg = false from specUrgOff]; rfl
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key a' _ rfl fx.bytes_zero)
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg none traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone (fun n hn => by cases hn)
    (fun _ _ uOff hu => by change rxUrgentOffset a' inc.proto x = some uOff at hu; rw [hurgNone] at hu; cases hu)
  obtain ⟨htr', -⟩ :=
    TcpLayerTopHandshakeSynSentAgreed.endpointTraceUntimed_agreed_of_peerSyn_none (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key a' _ rfl fx.bytes_zero)
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 tcpEndpointConfig inc.agreed a'
      inc.start.isReopened traceOld matched.no_pending_obl noPeer
  have validNew : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 a'
      (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu)
      key net' 0 a' inc.proto x htr'.2.2.2.2.1
      (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj entryTimes) matched.not_ended
      matched.not_awaiting_rst
      (by
        have hpa : pendingAbort a' inc.proto = pendingAbort inc.agreed inc.proto :=
          TcpLayerTopHandshakeSynSentAgreedEventCommon.pendingAbort_agreed a' inc.agreed noProc
        rw [hpa]; exact matched.not_pending_abort)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.lastAck_false a' noProc)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false a' noProc) hports hcap agreedOk receive
  have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
  have hle : nxt.val ≤ after.recv.next.val := by
    show nxt.val ≤ after.incarnation.recv.next.val; rw [o_recv]
  have hedge : after.recv.edge.val - nxt.val ≤ 1073741824 := by
    show after.incarnation.recv.edge.val - nxt.val ≤ _; rw [o_recv]; show edge.val - nxt.val ≤ _; omega
  have hnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1; rw [o_recv]; exact hnxtv
  have hfinR : after.recv.fin = false := by
    show after.incarnation.recv.fin = false; rw [o_recv]; exact rfin0
  have heq : after.send.una = after.send.max := by
    show after.incarnation.send.una = after.incarnation.send.max
    rw [hf.send]; apply UScalar.eq_of_val_eq; show ack.val = row.send.max.val; omega
  have htaken : x.taken = true := rfl
  have hlen : x.seg.segLen = 1 := by
    show spec.data.length + (if spec.header.flags.syn then 1 else 0) +
      (if spec.header.flags.fin then 1 else 0) = 1
    rw [specDataNil, specSynOn, specFinOff]; rfl
  have hws : OptionChoice x.seg.wsValues (decoded.options.window_scale.map (·.val)) := by
    show OptionChoice spec.wsValues _; rw [wsHead]; exact choice _
  have hseqb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1 := by
    show _ = spec.header.seq + 1
    rw [specSeq, hnxtv, hirsv, hc]; apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]; omega
  have hseqw : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show spec.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [o_recv, specSeq]; show _ = UInt32.ofNat irs.val
    rw [hirsv, hc]; apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega
  have hwin : x.seg.header.window.toNat = sg.window.val := by
    show spec.header.window.toNat = _
    rw [specWindow, UInt16.toNat_ofNat']
    have := sg.window.hBounds; simp only [UScalarTy.U16_numBits_eq] at this; omega
  have hflags : x.seg.isEcnSetupSynAck =
      (((sg.flags &&& arrive.ECE) != 0#u8) && !((sg.flags &&& arrive.CWR) != 0#u8)) := by
    show (spec.header.flags.syn && spec.header.flags.ack && spec.header.flags.ece &&
      !spec.header.flags.cwr) = _
    rw [specSynOn, specAckOn, wireEce, wireCwr]; rfl
  let es : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
    TcpLayerTopHandshakeSynSentEstOut.synAckRest (slotRecordId at_ row) x.t rtt cg
  have hten := TcpLayerTopHandshakeSynSentEstTen.synAck_ten (l' := (l ++ prelude) ++ es)
    (rtt := rtt) (cg := cg) (urg := none) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_zero fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal hle hedge hnext hfinR hkf heq
    ⟨rfl, rfl, rfl⟩ hobs noProc fx.bytes_zero hsa0 hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn htaken hlen rfl rfl nativeAt.symm hws optionsRep.sp htsv hlas
    hseqw hackw hwin
    hflags
    (fun h hv => by rw [stampsSome] at h; change spec.tsValues = [] at hv; rw [hv] at h; cases h)
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte, core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  obtain ⟨-, -, matchedAfter⟩ :=
    TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc
      (hres0 := TcpLayerTopRowSynSentResend.resend_no (row := row) (((baseRecords.records at_ row slot).last inc last).2.1.syn_sent state)
        ((baseRecords.records at_ row slot).last inc last).2.1.timer_resend_cursor ((baseRecords.records at_ row slot).last inc last).2.2.2.first_owed ((baseRecords.records at_ row slot).last inc last).1.lost_owed state una sent
        ((rows.slot_wf at_ row slot).connected (by rw [state]; trivial)).una_le_next)
      (hnext0 := ((rows.slot_wf at_ row slot).connected (by rw [state]; trivial)).next_le_max) (hnoCong := hnoCong) (es := es) matchedC state
      sent maxBound una maxLimit early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded ackSet lifted good
      echoOk accepts noRst synSet roomAll shiftBound hlt hfit arrival bare noProc phaseEq hfin0 hrs rfl
      specAckOn specUrgOff htaken hlen hackw specSeq hw specWindow.symm validNew hest fx.ack_far
      fx.unacked_zero fx.urgent_clear fx.no_owed hten
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have traceAll : ∀ n, network inc.pair = some n →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key n 0 tcpEndpointConfig a'
        (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg none)
        inc.start.isReopened
        (hostStaleOffer (toHostLog (l ++ prelude)) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog (l ++ prelude)) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) :=
    fun n hn => by
      rw [pairNetwork] at hn; obtain rfl := Option.some.inj hn
      exact traceNew
  have rowClauses := TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk (cookieKey := cookieKey) (deviceMtu := deviceMtu) (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far fx.hold_clear oldClock ackSet lifted good
    echoOk accepts noRst synSet roomAll rfl hlt hfit arrival bare hdata hobs noProc traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names; rw [list] at hrecs
    exact start_fresh_or_listen_of_noProc hrecs noProc
  have out := fun est => TcpLayerTopHandshakeSynSentEstOut.synAck_procOut (values := TcpLayerTopHandshakeSynSentFirstValues.synAck_firstOf optionsRep.mss wsHead stampsSome) (cookieKey := cookieKey) (deviceMtu := deviceMtu) (complete := rows.handOffs_complete) (hsettle := by
      intro off _ act
      cases hr : rtt with
      | some r => exact ⟨r, rfl⟩
      | none =>
        exfalso
        have key := hkarnIdle hr
        change after.incarnation.agreed.stamps = .Off at off
        rw [hf.agreed, TcpLayerTopHandshakeSynSentEstFacts.synAckAgreed_stamps] at off
        dsimp only at off
        split at off
        · cases off
        · rename_i hsb
          have k0 : c.incarnation.karn.active = false := key (by simpa using hsb)
          have k1 : row.incarnation.karn.active = false := k0
          change row.incarnation.karn.active = true at act
          rw [k1] at act; cases act) (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    ports dispatch traceAll clock.symm matched.our_syns_ws.1
    hf.generation hf.ends (Or.inl hf.state)
    (by show after.now.val = _; rw [clock, hf.now]; exact nativeAt)
    (TcpEffect.arrive_syn_sent_timer arrival state una bound.una_le_next bound.next_le_max).at_now
    hf.cold_deferred hf.reports (by show after.incarnation.retrans.negative_advice_owed = _; rw [hf.retrans])
    rowClauses est
  have repEq : afterHost.reports_owed = (base.reports_owed || row.reports.pending || after.reports.pending) := by
    show (after.reports.pending || (row.reports.pending || base.reports_owed)) = _
    cases after.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
  have advEq : afterHost.advice_owed = base.advice_owed := by
    show (row.retrans.negative_advice_owed || base.advice_owed) = _
    cases hadv : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound hadv at_ row slot]; rfl
    · simp
  have rtoEst := (TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync (l' := l ++ prelude)
    (m := m) (cg := cg) (urg := none) matchedC state noProc hest hdata
    (notBefore.rtt_min_floor at_ row slot).2 fx.contains hobs).2
  have hrecStep : RowRecords deviceMtu (runsLaw laws) row inc →
      RowRecords deviceMtu (runsLaw laws) after
        (TcpLayerTopHandshakeSynSentEstKept.synAckInc inc a' x m rtt cg none) := fun oldRec =>
    TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
      (rowRecords_of_bump nativeClock oldClock oldRec) matchedC state hs maxEq una noProc hf ackVal
      hsmss (roomAll _ hf.send_mss) rfl specAckOn specSynOn hackw hacks hflags oursNe hkarnIdle hfinR rtoEst
  obtain ⟨related, atTime, onTime, recStep⟩ :=
    TcpLayerTopRowsInvPlusProc.arrive_process_step_records_of_out (cookieKey := cookieKey) (deviceMtu := deviceMtu) (b := b) (now := effective)
      (hss := Or.inr ⟨(fun h0 => nomatch hf.state.symm.trans h0), (fun h0 => nomatch hf.state.symm.trans h0)⟩) baseRel
      reads rows notBefore due slot fourTuple list matched reading (out (fun _ => rtoEst)) clockAtMax rfl rfl rfl rfl rfl
      repEq advEq rfl rfl count other atRow
      (fun old => ⟨hrecStep old,
        .of_state (by rw [show after.state = .Established from hf.state]; exact conn.State.noConfusion)⟩)
      (TcpLayerPathRetry.RowRetry.of_unacked (rows.slot_wf at_ row slot).flight fourTuple
        (le_of_eq (congrArg UScalar.val una)) (by omega) hf.flight
        (fun _ at_ sent _ => by
          have finEq : after.incarnation.send.fin = row.incarnation.send.fin := by rw [hf.send]
          rw [finEq] at sent
          exact (TcpLayerPathRetry.fin_unsent_of_ourFinSeq_none matched fourTuple hfin0 at_
            sent).elim)
        (fun _ _ pos low high => by
          rw [heq] at low
          omega))
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, recStep⟩

theorem arrive_synSent_synAck_bare_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    (arrive_synSent_synAck_bare_taken_plus H target state sent quiet controls)

/-- Full quiet `SYN-SENT` peer-`<SYN>` process dispatcher over `TakenArriveOblPlus`
whenever the reset ring has room (`s.owed_len.val < cap`). -/
theorem arrive_synSent_process_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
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
    TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row
      ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have controls := same_decoded_loc (proto := proto) addresses network datagram decode
  obtain ⟨synSet, noRst, acceptable⟩ := process
  obtain ⟨v, mssRead⟩ := send_mss_for_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps)
  by_cases zero : v = 0#u64
  · subst zero
    by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · exact arrive_synSent_zeroMss_synAck_taken_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H target state sent quiet
        (controls (fun _ d => SynSentZeroSynAckGuard laws s
            ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row d)
          ⟨ackSet, noRst, synSet, acceptable ackSet, mssRead, room⟩)
    · exact arrive_synSent_zeroMss_bare_taken_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H target state sent quiet
        (controls (fun _ d => SynSentZeroBareGuard laws s row d)
          ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, mssRead, room⟩)
  · by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
      obtain ⟨sg, segRun, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
      by_cases text : TcpLayerTopHandshakeSynSentEstText.Textual sg = true
      · exact TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextTakenOk (cookieKey := cookieKey) (deviceMtu := deviceMtu) (synSentFactsOk_of_records (cookieKey := cookieKey) (deviceMtu := deviceMtu))
          (synAckReactOk (cookieKey := cookieKey) (deviceMtu := deviceMtu)) H target state sent quiet
          (controls (fun bs d => SynSentSynAckTextGuard mem
              ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row d bs)
            ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
              fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact text⟩)
      · exact arrive_synSent_synAck_bare_taken_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H target state sent quiet
          (controls (fun bs d => SynSentSynAckBareGuard mem
              ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row d bs)
            ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
              fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact Bool.eq_false_iff.mpr text⟩)
    · exact arrive_synSent_crossing_taken_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H target state sent quiet
        (controls (fun _ d => SynSentCrossingGuard mem row d)
          ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, v, mssRead, zero⟩)

end

#print axioms arrive_synSent_synAck_bare_taken_plus
#print axioms arrive_synSent_synAck_bare_plus
#print axioms arrive_synSent_process_taken_plus
end TcpLayerTopRowsInvPlusArriveSynSent
