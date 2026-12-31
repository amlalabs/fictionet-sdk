import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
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
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.ConnRstRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SeatUnsentSynSentOnBase
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.SynSentCrossingStepRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `TakenArriveOblPlus` for a quiet unsent `SYN-SENT` row receiving a bare `<SYN>`
with effective send MSS `0` and room in the reset ring. -/
theorem arrive_synSent_unsent_zeroMss_bare_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      TcpLayerTopHandshakeSynSentZeroMss.SynSentZeroBareGuard laws s row decoded) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot0, _⟩ := target
  have hRed : row.isn = .Due → row.ecn.reduced_until.val < seq.CYCLE.val := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    have bounds := (rowsPlus0.1.slot_wf _ row hslot0).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, inc0, last0, _⟩ := bounds four0
    exact fun due => ((rowsPlus0.reads hslot0 last0).seat_reads (Or.inl state) maxIss0 due).1
  have noHandoff : row.isn = .Due → row.retrans.first_handoff = .None := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hslot0 four0
    exact fun due => ((rowsPlus0.reads hslot0 last0).seat_reads (Or.inl state) maxIss0 due).2.1
  have hpath : 12 < row.send_cold.path_mss.val :=
    TcpLayerTopHandshakeSynSentProcess.pathRoomOk_of_plus H hslot0 state
  have stampsOff : row.agreed.stamps = .Off ∧ row.send_cold.active_ts_offer = .Current := by
    obtain ⟨_, _, rowsPlus0, _, _⟩ := H.witness
    have four0 : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨maxIss0, _, _, _⟩ := unsent_synSent_send_eqs rowsPlus0.1 hslot0 state unsent
    obtain ⟨_, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hslot0 four0
    have fresh0 := (rowsPlus0.reads hslot0 last0).syn_sent state
    exact ⟨fresh0.stamps_off, fresh0.unsent_ts_offer maxIss0⟩
  refine TcpLayerTopRowsInvPlusArriveSynSent.arrive_selected_of_general_step_unicast_taken_plus H target
    (TcpLayerTopRowsInvPlusArriveSynSent.general_step_of_ticked ?_) (TcpLayerArriveSynMtu.ceRoute_of_row H.toRel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective cs _ t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due baseRecords clock selected
  obtain ⟨_, packet, _, _, _, _, decoded, _,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by have equal := input.symm.trans hb; cases equal; rfl
  subst packet
  rw [addresses] at addr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data; obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns; obtain rfl := TcpLayerArrive.ok_inj syns
  obtain ⟨maxIss, _, _, _⟩ := unsent_synSent_send_eqs rows slot state unsent
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, zero, originalRoom⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec,
    _, _, sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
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
  have ackOff : spec.header.flags.ack = false := wireAck.trans noAck
  have rstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have synOn : spec.header.flags.syn = true := wireSyn.trans synSet
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨dueT, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := dueT
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by simp [ClosingTimerInactive, state])).2
    rw [twFar] at flag; cases flag
  obtain ⟨baseSeated, rowSeat, sb⟩ :=
    seat_unsent_synSent_on_base (decoded := decoded) (bytes := bytes) (net := net) (ce := ce)
      baseRel reads rows notBefore due slot state maxIss
      quietAtClock noAck noRst synSet hRed
      (fun due inc hl => (((baseRecords.records at_ row slot).last inc hl).2.1.seat_reads (Or.inl state)
        maxIss due).2.2.2.1)
      (by
        rw [nativeAt, baseRel.clock_inv.clock_eq]
        exact (TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now)
          rfl).ge)
  have fourSeat : HasFourTuple rowSeat.state := by rw [sb.state_eq]; trivial
  obtain ⟨inc, last, matchedSeat, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc sb.rows sb.slot fourSeat
  obtain ⟨_, listSeat⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, noPeer, phaseStart, listensFalse, actOpen, _⟩ :=
    unsent_synSent_log_facts matchedSeat sb.state_eq sb.max_iss
  have activeCurSeat : rowSeat.send_cold.active_ts_offer = .Current :=
    sb.active_ts_offer_eq.trans stampsOff.2
  have tsOfferSeat := (unsent_ts_offer_eq_setting matchedSeat activeCurSeat).1
  have zeroSeat0 := sb.send_mss_eq _ 0#u64 zero
  have pathSeat : 12 < rowSeat.send_cold.path_mss.val := by rw [sb.path_mss_eq]; exact hpath
  have noRoom := fun (mmsS : Nat) =>
    (zeroMss_mss_head_and_noSendRoom (mmsS := mmsS) rowSeat decoded spec pathSeat
      (by
        rw [matchedSeat.receive_mss_ok fourSeat]
        apply TcpEffect.deviceMss_gt_12
        rcases baseRel.clock_inv.device_mtu_range with zero | ⟨low, _⟩
        · exact Or.inl zero
        · right
          -- an IPv6 row runs on a device of IP MTU at least 1280 (`v6_device`, RFC 8200 section 5)
          have dev := matchedSeat.v6_device fourSeat
          revert dev
          cases rowSeat.ends.network with
          | V4 _ _ => intro _; show 53 ≤ deviceMtu.val; omega
          | V6 _ _ =>
            intro dev
            show 73 ≤ deviceMtu.val
            rcases dev with z | big
            · rw [z] at low; simp at low
            · omega)
      optionsRep zeroSeat0).2
  have fourRow : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourRow
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pairSeat : endsToPair row.ends = inc.pair := by
    rw [← sb.ends_eq]; exact matchedSeat.pair_eq fourSeat
  rw [pairSeat] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := TcpLayerTopDataGeneralRx.rxRcvNxt rowSeat
          rcvWnd := TcpLayerTopDataGeneralRx.rxRcvWnd rowSeat
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := .replyRst
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none
          timestampOffer := TcpLayerUser.connSynTimestampOffer rowSeat } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pairSeat, destPort, ← destEq]; cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pairSeat, sourcePort, ← sourceEq]; cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads sb.rows inc.pair).mpr
    ⟨at_, rowSeat, sb.slot, fourSeat, matchedSeat.pair_eq fourSeat⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have action : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu key) inc.agreed inc.proto x := by
    unfold ActionOk
    rw [phaseStart]
    dsimp only [x, Rx.seg, dgArrival]
    simp only [Bool.false_eq_true, ↓reduceIte, ackOff, rstOff, synOn]
    exact Or.inr ⟨noRoom _, trivial⟩
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    simp [rstOff]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _; intro impossible; cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same; rw [pairNetwork] at same; cases same; exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent
      else ActionOk n (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found; cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn :
        (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicastSyn, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  have slotBounds := (rows.slot_wf at_ row slot).connected fourRow
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    omega
  obtain ⟨reply, resetRun, replyValue⟩ :=
    TcpLayerTopHandshakeSynSentZeroMss.reset_for_noAck_spec sg noAck noRst textBound
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerFindFor.find_for_same find rfl
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    have eq := baseObservation.1.1
    have owedEq : base.owed = s.owed :=
      (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
    have lenEq : base.owed_len = s.owed_len :=
      (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
    rw [owedEq, lenEq]; exact originalRoom
  have zeroSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact zeroSeat0
  have stampsOffSeat : rowSeat.agreed.stamps = .Off := by
    rw [sb.agreed_eq]; exact stampsOff.1
  have geometry := baseRel.clock_inv
  obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, reply', take, frame, count, atRow, other,
    ⟨cap, len, older, queuedItem⟩, endRead, marks, tosRead, replyRun, itemEnds, itemTos, itemHop,
    itemPresent, itemStamp, itemEcho, itemMss, itemSeq, itemAck, itemFlags⟩ :=
    take_general_synSent_unsent_zeroMss_bare mem laws base net bytes sy ce effective
      decode segment notIgnored nativeFind slot state sb.state_eq sb.hop_eq sb.reports_eq
      sb.retrans_eq clockAtMax oldClock quietAtClock far unaLimit
      ((sb.rows.syn_una_iss_sync at_ rowSeat sb.slot (by rw [sb.state_eq]; trivial)).1 (.inl sb.state_eq))
      textBound noAck noRst synSet
      (sb.arrive_row_eq (TcpEffect.rowSynOffer row sg)) zeroSeat geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt
      room stampsOffSeat
  have sameReply : reply' = reply := by
    have equal := TcpLayerArrive.ok_inj (replyRun.symm.trans resetRun)
    cases equal; rfl
  have revSeat : NetMatches net rowSeat.ends.network := by rw [sb.ends_eq]; exact reverseNetwork
  have endMatch : ends = rowSeat.ends :=
    TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends revSeat
      (by rw [sb.ends_eq]; exact sourceEq.symm) (by rw [sb.ends_eq]; exact destEq.symm)))
  have tosMatch : tos = rowSeat.tos &&& 252#u8 :=
    TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock, owes := true }))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  have ackField : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat item.ack.val := by
    rw [itemAck, sameReply]
    show spec.header.seq + UInt32.ofNat spec.segLen = UInt32.ofNat reply.val
    rw [replyValue]
    unfold Segment.segLen
    rw [seqSpec, ← textEq, flagSpec]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
    omega
  have itemMatches := TcpLayerTopHandshakeSynSentZeroMss.owedItem_rstTx_noAck item x m t present ecr
    hold matchedSeat fourSeat pairNetwork ackOff (itemEnds.trans endMatch) (itemTos.trans tosMatch)
    itemHop itemPresent itemStamp itemEcho itemSeq ackField itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) :=
    fun _ e same => TcpLayerTopHandshakeSynSentZeroMss.stamp_mem_tsValues optionsRep stampsEq marks same
  have notCrossing :=
    TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
    (readAction _ pairNetwork) rfl outside
  have openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true :=
    Or.inr ⟨listensFalse, actOpen⟩
  have reports : (row.reports.pending || base.reports_owed) = baseSeated.reports_owed := by
    rw [sb.reports_owed_eq]
    cases pending : base.reports_owed
    · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have advice : (row.retrans.negative_advice_owed || base.advice_owed) = baseSeated.advice_owed := by
    rw [sb.advice_owed_eq]
    cases pending : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have bounds : TcpLayerTopFrame.RowBounds rowSeat :=
    TcpLayerTopFrame.rowBounds_of_rowsInv sb.rows sb.slot fourSeat
  have timeEq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prelude) effective = t := clock
  have stateFacts := matchedSeat.state_sync fourSeat
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, sb.state_eq]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, sb.state_eq]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro presentIss
    have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
      (matchedSeat.unsent_syn_no_syns fourSeat (congrArg UScalar.val sb.max_iss)).1
    rw [absent] at presentIss; cases presentIss
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← nativeAt, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx_of_tcb
    (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
    reads matchedSeat.in_names listSeat pairNetwork hostTimes rfl matchedSeat.not_ended
    matchedSeat.not_awaiting_rst matchedSeat.not_pending_abort notLastAck notTw matchedSeat.no_abort_call
    matchedSeat.no_pending_obl openTcb flightBound matchedSeat.path_room
    (by
      cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf,
        fixedHeaderLen, netSwap, TcpSegmentRfc.netOf]
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
          baseRel.clock_inv.device_mtu_range (fun e => nomatch e)
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
          baseRel.clock_inv.device_mtu_range
          (fun _ => (matchedSeat.v6_version fourSeat pairNetwork rfl).imp id
            (fun _ => by omega))) rfl
    challenge receive rfl
    (fun _ _ => tsOfferSeat)
    stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _ noPeer⟩)
    (fun _ hh => (hh rfl).elim)
    notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip sb.rows.handOffs_complete
  have oldClockSeat : rowSeat.now.val ≤ nativeClock.val := by rw [sb.now_eq]; exact oldClock
  have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { rowSeat with now := nativeClock }) sb.state_eq
    (TcpLayerTopTimersTickRfc.rmi_now_bump matchedSeat oldClockSeat) rfl rfl bounds noPending
  have roomSeated : baseSeated.owed_len.val < ((owedLaw laws).view baseSeated.owed).length := by
    rw [sb.owed_len_eq, sb.owed_eq]; exact room
  obtain ⟨related, atTime, onTime, recStep⟩ := TcpLayerTopRowsInvPlusArriveSynSent.connRst_step_records_rstTx
    (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (hs'_gen := by rw [frame]; exact sb.host_generation.symm)
    (hs'_ck := by rw [frame]; exact sb.host_cookies.symm) (hs'_am := by rw [frame]; exact sb.host_cookie_ack_mtu.symm) (hs'_dev := by rw [frame]; exact sb.host_device_mtu.symm)
    (more := rstMore inc x m) (item := item) (ow := true)
    sb.rel reads sb.rows sb.notBefore sb.due sb.slot sb.state_eq listSeat matchedSeat
    openTcb pairNetwork rfl (fun _ _ => tsOfferSeat) stampEcho
    notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip
    (by rw [frame, sb.clock_eq]; exact clockAtMax)
    (by rw [frame, sb.owed_start_eq])
    (by rw [sb.owed_eq]; exact cap)
    (by rw [sb.owed_len_eq]; exact len)
    roomSeated
    (fun k hk => by
      rw [sb.owed_len_eq] at hk
      rw [sb.owed_eq, sb.owed_start_eq]
      exact older k hk)
    (by rw [sb.owed_eq, sb.owed_start_eq, sb.owed_len_eq]; exact queuedItem)
    (by rw [timeEq]; exact itemMatches)
    (by rw [frame, sb.key_eq]) (by rw [frame, sb.turn_eq])
    (by rw [frame]; exact reports) (by rw [frame]; exact advice)
    (by rw [frame, sb.deferred_mask_eq]) (by rw [frame, sb.deferred_at_eq])
    (by rw [frame, sb.count_eq]; exact count)
    (fun j ne => by rw [frame]; exact (other j ne).trans (sb.other_eq j ne).symm)
    nativeClock oldClockSeat (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
    (by rw [timeEq]; exact matchedAfter)
  rw [clock] at related atTime onTime recStep
  obtain ⟨csAfter, readsAfter, rowsAfter, notBeforeAfter, dueAfter, recordsAfter⟩ := recStep
  exact ⟨at_, after, _, take, related, atTime, onTime, ⟨csAfter, readsAfter, rowsAfter,
    notBeforeAfter, dueAfter, fun old => recordsAfter (sb.records noHandoff old)⟩⟩

end TcpLayerTopHandshakeSynSentPlusJoin
