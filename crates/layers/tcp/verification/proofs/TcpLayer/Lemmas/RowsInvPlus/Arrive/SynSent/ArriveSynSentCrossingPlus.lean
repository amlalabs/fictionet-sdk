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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingRecovery
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Recv
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingHrow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentDeferredRetryWaitingFields
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.SynSentCrossingStepRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Retry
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
open TcpLayerTopHandshakeSynSentDuePlus
open TcpLayerTopHandshakeSynSentZeroMss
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

/-! ### Peer-`<SYN>` process arms (crossing `<SYN>` and valid `<SYN,ACK>`) over `TcpTopInvPlus` -/

/-- Quiet `SYN-SENT` simultaneous-open `<SYN>` (`SYN-SENT` -> `SYN-RECEIVED`),
as `TakenArriveOblPlus`, completely discharging host step, `RowRecovery`, `RowReads`,
`SavedEst`, `RowPathCong`, and `RowSackCong` with zero residual. -/
theorem arrive_synSent_crossing_taken_plus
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
      SynSentCrossingGuard mem row decoded) :
    TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  refine arrive_selected_of_general_step_unicast_taken_plus H target ?_ (TcpLayerArriveSynMtu.ceRoute_of_row H.toRel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective cs r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due baseRecords clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by cases input.symm.trans hb; rfl
  subst packet
  rw [addresses] at addr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr)
  rw [netRead] at network; obtain rfl := Option.some.inj (ok_inj network)
  rw [datagram] at data; obtain rfl := ok_inj data
  rw [synsRead] at syns; obtain rfl := ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, v, room0, positive⟩ := controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, _, stampsEq, flagSpec, _, _, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))
  have specAckOff : spec.header.flags.ack = false := wireAck.trans noAck
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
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
  let x : Rx := crossingRx { row with now := nativeClock } t (tcpOcts bytes.val)
    (dgArrival dg net spec) (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, crossingRx, m, dgArrival, source]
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
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := bound.una_le_next; have := bound.next_le_max
    rw [limit] at maxLimit; omega
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have shiftWanted := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.2.1
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due0, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due0
    rw [nativeAt] at dueTime; exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerFindFor.find_for_same find rfl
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
  have readsWindow := TcpLayerTopHandshakeSynSentCrossingRow.crossing_window_of_ring
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := nativeClock } (rows.slot_wf at_ row slot).recv_ring
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.take_general_synSent_crossing mem laws base net bytes sy
      ce effective decode segment notIgnored nativeFind slot state sent clockAtMax oldClock
      quietAtClock far unaLimit una noAck noRst synSet room positive shiftBound readsWindow
  obtain ⟨after', arrival', stateAfter, genAfter, endsAfter, _, nowAfter, _, _, _, reportsAfter, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound readsWindow
  rw [arrival] at arrival'
  obtain rfl := (Prod.mk.inj (ok_inj arrival')).2
  obtain ⟨deferredAfter, adviceAfter⟩ := crossing_row_frames
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound after arrival
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, arrival''⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound readsWindow
  obtain ⟨_, _, _, arrival''⟩ := arrival''
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at arrival''
  rw [arrival] at arrival''
  have afterShape := (Prod.mk.inj (ok_inj arrival'')).2
  have agreedAfter : after.agreed =
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags then
        { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed) := by rw [afterShape]
  have receiveShiftAfter : after.agreed.receive_shift = c2.agreed.receive_shift := by
    rw [agreedAfter]; split <;> rfl
  have sendShiftAfter : after.agreed.send_shift = c2.agreed.send_shift := by
    rw [agreedAfter]; split <;> rfl
  have stampsAfter : after.agreed.stamps = c2.agreed.stamps := by rw [agreedAfter]; split <;> rfl
  have wsParts := TcpLayerTopHandshakeSynSentCrossingArrive.agree_crossing_parts _ _ _ _ _ _ _ _ _ _ _ hagree
  have tsParts := (TcpLayerTier1.agree_parts _ _ _ _ _ _ _ _ _ _ _ hagree).2
  have heardParts : c1.send_cold = row.send_cold ∧ c1.sacked = row.sacked ∧ c1.reopen = row.reopen ∧
      TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row ∧
      c1.ends.network = row.ends.network ∧ c1.settings = row.settings := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := nativeClock } : conn.Conn Bf Rn) with owes := true } nativeClock
    rw [hheard] at hd; obtain rfl := ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨tm, heq, -⟩ := hon hid; rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  have noPeer := peerSyn_none_of_synSent state matched
  have phaseEq := phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨_, _, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  have eventsOld := traceOld.events_ok
  have noProc := TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have oursNe : ourSyns inc.proto ≠ [] := by
    intro syns0; have ph := phaseEq; unfold phase at ph; rw [syns0] at ph
    split at ph; · cases ph
    · split at ph; · cases ph
      · simp at ph
  have offerAll : ∀ o ∈ ourSyns inc.proto, (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row :=
    fun o member => (matched.syn_sent_syns state o member).2.1
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let a' : Agreed := crossingAgreed decoded.options.mss net'.version after
  have specSyn : spec.isSyn = true := specSynOn
  rw [stampsEq] at tsParts
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    crossing_agreedOk net'.version _ after (TcpLayerUser.connSynTimestampOffer row)
      decoded.options.mss decoded.options.window_scale decoded.options.timestamps noProc rfl specSyn
      oursNe
      (fun o member => ⟨ourSyns_initial_of_noProc _ _ _ _ eventsOld noProc o member,
        by rw [(matched.syn_sent_syns state o member).1, shiftWanted]; rfl, offerAll o member⟩)
      mssChoice wsHead tsHead
      (fun hw => by rw [sendShiftAfter, receiveShiftAfter]; exact wsParts.2.1 hw)
      (fun sh hw => by
        rw [sendShiftAfter, receiveShiftAfter]
        obtain ⟨h1, h2⟩ := wsParts.2.2 sh hw; exact ⟨h1, by rw [h2]; exact shiftWanted⟩)
      (fun ho => by rw [stampsAfter]; exact (tsParts.1 (heardParts.2.2.2.1.trans ho)).1)
      (fun ho ht => by
        rw [stampsAfter]; exact (tsParts.2 (heardParts.2.2.2.1.trans ho)).1 (by rw [ht]; rfl))
      (fun ho t0 ht => by
        rw [stampsAfter]; exact ((tsParts.2 (heardParts.2.2.2.1.trans ho)).2 t0.value t0.echo (by rw [ht]; rfl)).1)
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      a' (entries inc.log) x := by simp [ChallengeArrivalOk, x, crossingRx]
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]; rfl
  have receive : RecvOk net' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) a' inc.proto x :=
    TcpLayerTopHandshakeSynSentCrossingRecv.recvOk_crossingSyn net' _ a' inc.proto x noProc noPeer
      ((TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' inc.agreed noProc).trans phaseEq)
      rfl rfl rfl rfl rfl rfl rfl rfl specSynOn specRstOff specAckOff received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro _; have sync := matched.snd_sync fourTuple sent
    have hroom := bound.send_room.1
    have hun := bound.una_le_next
    have hnm := bound.next_le_max
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t; rw [← nativeAt, clockAtMax]; exact Nat.le_trans before (Nat.le_max_right _ _)
  have readsAfter := crossing_hostReads (m := m)
    (hzero := ((baseRecords.records at_ row slot).last inc last).2.1.syn_sent state |>.bytes_zero) a' reads matched.in_names list pairNetwork
    hostTimes noPeer (Or.inl phaseEq) matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call matched.no_pending_obl flightBound rfl rfl rfl
    (by show spec.isInitialSyn = true; simp [Segment.isInitialSyn, specSynOn, specAckOff])
    rfl ports dispatch challenge agreedOk receive rows.handOffs_complete
  have rowClauses := TcpLayerTopHandshakeSynSentPlusJoin.crossingRowOk_of_records
    (x := x) (m := m) baseRel reads rows notBefore due baseRecords slot state sent list matched
    (by rw [clockAtMax]; exact Nat.le_max_right _ _) oldClock nativeAt.symm quietAtClock decode
    segment received header optionsRep rfl rfl ports arrival
    (controls hb addresses netRead datagram decode) reverseNetwork pairNetwork agreedOk receive count atRow other
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hreopen_after, -, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound state una after arrival
  have hreopen_false : row.reopen.from_tw = false := by
    cases hftw : row.reopen.from_tw
    · rfl
    · exfalso
      have hsr := (rows.reopen_saved_sync at_ row inc
        ⟨slot, by rw [state]; exact conn.State.noConfusion, last, matched⟩ hftw).1
      rw [state] at hsr; cases hsr
  have hrecStep : RowRecords deviceMtu (runsLaw laws) row inc →
      RowRecords deviceMtu (runsLaw laws) after (crossingInc inc a' x m) := by
    intro oldRec
    have hrecoverIss : row.congestion.recover = row.send.iss :=
      TcpLayerTopHandshakeSynSentEstPreLog.synSent_recover_iss
        matched oldRec.1 state sent maxBound una noProc traceOld
    have hR1 : RowRecovery after (crossingInc inc a' x m) :=
      TcpLayerTopHandshakeSynSentCrossingCompose.selected_crossing_recovery (a := a') (more := m)
        matched state sent maxBound una oldRec.1 (oldRec.2.1.syn_sent state).stamps_off
        hrecoverIss noProc rfl specAckOff
        (by show spec.isInitialSyn = true; simp [Segment.isInitialSyn, specSynOn, specAckOff])
        noAck noRst synSet room positive shiftBound arrival
        (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row nativeClock oldClock decoded.options.mss decoded.options.window_scale
          decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
          room positive shiftBound after arrival .timersRetransmit (by decide))
        (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row nativeClock oldClock decoded.options.mss decoded.options.window_scale
          decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
          room positive shiftBound after arrival .ecnState (by decide)).2.2.2.1
        (fun o member => ourSyns_initial_of_noProc _ _ _ _ eventsOld noProc o member)
        (oldRec.2.1.syn_sent state).not_fast
    have hfin0 : ourFinSeq inc.proto = none :=
      TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none
        matched state sent maxBound una traceOld
    have hR2 : RowReads deviceMtu after (crossingInc inc a' x m) :=
      TcpLayerTopHandshakeSynSentCrossingCompose.selected_crossing_row_reads (a := a') (more := m)
        matched state sent oldRec.2.1 maxEq una hreopen_false noProc hfin0
        (fun o member => ourSyns_initial_of_noProc _ _ _ _ eventsOld noProc o member)
        (oldRec.1.syn_resent_timeout state)
        oldClock decode segment header rfl noAck noRst synSet room positive shiftBound arrival
    exact ⟨hR1, hR2, crossing_path_sack state stampsEq noAck noRst synSet room positive shiftBound
      arrival oldRec.2.2.1 oldRec.2.2.2 noProc una (rows.slot_wf at_ row slot).sack_board hR2⟩
  obtain ⟨related, atTime, onTime, recStep⟩ :=
    synSent_crossing_step_records (s' := afterHost)
      (values := TcpLayerTopHandshakeSynSentFirstValues.crossing_firstOf optionsRep.mss wsHead
        (fun sh hw => by rw [sendShiftAfter]; exact (wsParts.2.2 sh hw).1)
        fun on => TcpLayerTopHandshakeSynSentFirstValues.stamped_of_agree hagree stampsEq tsHead (stampsAfter ▸ on)) (x := x) (m := m)
      baseRel reads rows notBefore due slot state list matched
      clock.symm reading readsAfter clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other
      atRow genAfter endsAfter stateAfter (by rw [nowAfter]) (TcpEffect.arrive_syn_sent_timer arrival state una bound.una_le_next bound.next_le_max).at_now deferredAfter
      reportsAfter adviceAfter rowClauses hrecStep
      (TcpLayerTopHandshakeSynSentCrossingRetry.crossing_retry noAck noRst synSet room positive
        shiftBound state arrival (rows.slot_wf at_ row slot).flight una maxBound matched
        (TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none
          matched state sent maxBound una traceOld) specAckOff)
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, recStep⟩

theorem arrive_synSent_crossing_plus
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
      SynSentCrossingGuard mem row decoded) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    (arrive_synSent_crossing_taken_plus H target state sent quiet controls)

end

#print axioms arrive_synSent_crossing_taken_plus
#print axioms arrive_synSent_crossing_plus
end TcpLayerTopRowsInvPlusArriveSynSent
