import TcpLayer.Effect.Arrive.SynSentTimerStep
import TcpLayer.Lemmas.Handshake.SynSent.FirstValues
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ArriveSynSentUnsentCrossingTaken.Rest
import TcpLayer.Lemmas.Handshake.ReplyWithheld
import TcpLayer.Lemmas.Stream.Closed.Rx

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


open ArriveSynSentUnsentCrossingInternal

variable {M Bf Rn Rw Ow : Type}

theorem arrive_synSent_unsent_crossing_taken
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
      TcpLayerTopHandshakeSynSentCrossingArrive.SynSentCrossingGuard mem row decoded) :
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
  refine TcpLayerTopRowsInvPlusArriveSynSent.arrive_selected_of_general_step_unicast_taken_plus
    H target (TcpLayerTopRowsInvPlusArriveSynSent.general_step_of_ticked ?_) (TcpLayerArriveSynMtu.ceRoute_of_row H.toRel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective cs _ t prelude hb addresses netRead datagram
    unicast synsRead _ _ baseRel reads rows notBefore due baseRecords clock selected
  obtain ⟨_, packet, _, _, _, _, decoded, _,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by have equal := input.symm.trans hb; cases equal; rfl
  subst packet
  rw [addresses] at addr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data; obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns; obtain rfl := TcpLayerArrive.ok_inj syns
  have fourRow : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨maxIss, _, _, _⟩ := unsent_synSent_send_eqs rows slot state unsent
  obtain ⟨inc0, last0, matched0, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourRow
  have fresh0 := ((baseRecords.records at_ row slot).last inc0 last0).2.1.syn_sent state
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, v, room0, positive⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, header, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, specSeq,
    specAck, specWindow, sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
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
  have wireEce : spec.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerHas.has_bit sg.flags arrive.ECE 6
      (by simp [arrive.ECE_eq])).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ECE))
  have wireCwr : spec.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerHas.has_bit sg.flags arrive.CWR 7
      (by simp [arrive.CWR_eq])).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.CWR))
  have specAckOff : spec.header.flags.ack = false := wireAck.trans noAck
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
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
  have idSeat : slotRecordId at_ rowSeat = slotRecordId at_ row := by
    unfold slotRecordId; rw [sb.gen_eq]
  have lastSeat : (cs (slotRecordId at_ rowSeat)).getLast? = some inc0 := by
    rw [idSeat]; exact last0
  obtain ⟨init, listSeat⟩ := List.getLast?_eq_some_iff.mp lastSeat
  obtain ⟨inc, lastSeat', matchedSeat, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc sb.rows sb.slot fourSeat
  have hincEq : inc0 = inc := Option.some.inj (lastSeat.symm.trans lastSeat')
  subst inc0
  obtain ⟨noSyns, noPeer, phaseStart, listensFalse, actOpen, actOpening⟩ :=
    unsent_synSent_log_facts matchedSeat sb.state_eq sb.max_iss
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourRow
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  have revSeat : NetMatches net rowSeat.ends.network := by rw [sb.ends_eq]; exact reverseNetwork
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
  let x : Rx := TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx
    { rowSeat with now := nativeClock } t (tcpOcts bytes.val) (dgArrival dg net spec)
    (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx, m, dgArrival, source]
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
  have slotBounds := (rows.slot_wf at_ row slot).connected fourRow
  have maxLimit := slotBounds.max_lt_limit
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by
    have := slotBounds.una_le_next; have := slotBounds.next_le_max
    rw [limit] at maxLimit; omega
  obtain ⟨rfin0, rbuf0, _, _, early0⟩ := (sb.rows.pre_sync_clean at_ rowSeat sb.slot).2.2 sb.state_eq
  have boundSeat := (sb.rows.slot_wf at_ rowSeat sb.slot).connected fourSeat
  have shiftBound := boundSeat.receive_shift_le
  have unaSeat := (sb.rows.syn_una_iss_sync at_ rowSeat sb.slot fourSeat).1 (Or.inl sb.state_eq)
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have roomRow : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock }
      decoded.options.mss sg.stamps.isSome = ok v := by
    have hst : sg.stamps.isSome = core.option.Option.is_some decoded.options.timestamps := by
      rw [stampsEq]; cases decoded.options.timestamps <;> rfl
    rw [hst]; exact room0
  have roomSeat0 := sb.send_mss_eq _ v room0
  have roomSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact roomSeat0
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    take_general_synSent_unsent_crossing mem laws base net bytes sy ce effective
      decode segment notIgnored nativeFind slot state clockAtMax oldClock quietAtClock far
      unaLimit unaSeat sb.max_iss noAck noRst synSet sb.arrive_row_eq roomRow roomSeat positive shiftBound
  have unsent : ¬rowSeat.send.iss < rowSeat.send.max := by
    rw [sb.max_iss]
    exact lt_irrefl _
  have readsWindow : TcpLayerTopHandshakeSynSentCrossingRow.ReadsCrossingWindow
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock } := fun sent => (unsent sent).elim
  obtain ⟨after', arrival', stateAfter, genAfter, endsAfter, -, nowAfter, -, -, -, reportsAfter,
      issAfter, unaAfter, maxAfter, finAfter, nextAfter, windowAfter, maxWindowAfter, wl1After,
      wl2After, irsAfter, rnextAfter, edgeRun, urgentAfter, rfinAfter, rtAfter, -, -,
      ackTimerAfter, -, -, rbufAfter, earlyAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound readsWindow
  rw [arrival] at arrival'
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival')).2
  have edgeAfter : after.incarnation.recv.edge = after.incarnation.recv.next :=
    (Library.ok_inj (by simpa only [TcpEffect.synSentCrossingEdge, unsent, ↓reduceIte] using edgeRun)).symm
  obtain ⟨deferredAfter, adviceAfter⟩ := TcpLayerTopHandshakeSynSentCrossingArrive.crossing_row_frames
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound after arrival
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, arrival''⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound readsWindow
  obtain ⟨_, _, _, arrival''⟩ := arrival''
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at arrival''
  rw [arrival] at arrival''
  have afterShape := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival'')).2
  have settledAfter : after.send_cold.crossing = .Settled := by
    have hfr := TcpLayerArrive.heard_frame
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      _ _ _ hheard
    obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, hsnd2, -⟩ :=
      TcpLayerTopHandshakeConnOps.agree_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        _ decoded.options.mss decoded.options.window_scale sg.stamps decoded.options.sack_permitted
        rowSeat.agreed.receive_shift shiftBound
    rw [hagree] at ha
    obtain rfl := TcpLayerArrive.ok_inj ha
    have hsndEq : c2.incarnation.send = rowSeat.incarnation.send := hsnd2.trans hfr.2.2.1
    have hnotLt : ¬ (c2.incarnation.send.iss < c2.incarnation.send.max) := by
      change ¬ (c2.incarnation.send.iss.val < c2.incarnation.send.max.val)
      rw [hsndEq]
      have hm : rowSeat.incarnation.send.max = rowSeat.incarnation.send.iss := sb.max_iss
      rw [hm]; exact Nat.lt_irrefl _
    rw [afterShape]
    show (if c2.incarnation.send.iss < c2.incarnation.send.max then conn.Crossing.Awaited
      else conn.Crossing.Settled) = conn.Crossing.Settled
    simp [hnotLt]
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice spec.mssValues (decoded.options.mss.map (·.val)) := by
    rw [optionsRep.mss]; exact choice spec.mssValues
  have tsChoice : OptionChoice spec.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice spec.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [optionsRep.ts]; exact choice spec.tsValues
  have incMember : inc ∈ cs (slotRecordId at_ rowSeat) := by rw [listSeat]; simp
  obtain ⟨net0, hnet0, _, traceOld⟩ := (reads.1 _ matchedSeat.in_names).2.2.2.2.2.2.2.2 inc incMember
  rw [pairNetwork] at hnet0
  obtain rfl := Option.some.inj hnet0
  have eventsOld := traceOld.events_ok
  have noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  let a' : Agreed := TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed
    decoded.options.mss net'.version after
  have specSyn : spec.isSyn = true := specSynOn
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    crossing_agreedOk_unsent net'.version _ after decoded.options.mss noProc noSyns rfl specSyn mssChoice
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu key) tcpEndpointConfig
      a' (entries inc.log) x := by
    simp [ChallengeArrivalOk, x, TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx]
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]; rfl
  have receive : RecvOk net' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu key) a' inc.proto x :=
    TcpLayerTopHandshakeSynSentCrossingRecv.recvOk_crossingSyn_of_peerSyn_none net' _ a' inc.proto x
      noProc noPeer rfl rfl rfl rfl rfl rfl rfl rfl specSynOn specRstOff specAckOff received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro presentIss
    have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto noSyns
    rw [absent] at presentIss; cases presentIss
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t
    rw [← nativeAt, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  have hinit : x.seg.isInitialSyn = true := by
    show spec.isInitialSyn = true
    simp [Segment.isInitialSyn, specSynOn, specAckOff]
  have readsAfter := TcpLayerTopHandshakeSynSentCrossingArrive.crossing_hostReads (m := m)
    (hzero := fresh0.bytes_zero) a'
    reads matchedSeat.in_names listSeat pairNetwork hostTimes noPeer
    (Or.inr ⟨actOpening, listensFalse, actOpen⟩)
    matchedSeat.not_ended matchedSeat.not_awaiting_rst matchedSeat.not_pending_abort
    matchedSeat.no_abort_call matchedSeat.no_pending_obl flightBound rfl rfl rfl hinit rfl ports
    dispatch challenge agreedOk receive rows.handOffs_complete
  have oldClockSeat : rowSeat.now.val ≤ nativeClock.val := by rw [sb.now_eq]; exact oldClock
  have hrow := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow_unended
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowSeat nativeClock oldClockSeat matchedSeat.release_orphaned.2 decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound after arrival
  obtain ⟨hoffN, honN, hlasN, hkarnN, hkactN, hkoffN, htsN, hecnAN, hecnSN⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival
  obtain ⟨rmssN, scaleN, smssN, stampsN, unackN, urgN, efinN, ecnN, sackN⟩ :=
    TcpLayerTopHandshakeSynSentCrossingCompose.crossing_more_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival
  have hecnState := hrow .ecnState (by decide)
  have hrxAck := hrow .rxAckWindow (by decide)
  have hsendCold := hrow .sendColdTs (by decide)
  simp only [TcpLayerTopFrame.Part.Same] at hecnState hrxAck hsendCold
  have hidle := hrow .idle (by decide)
  have hpa := hrow .probeAnswered (by decide)
  have hbuf := hrow .sendBuffer (by decide)
  have hopen := hrow .opened (by decide)
  have htw := hrow .reopenFromTw (by decide)
  have fromTwSeat : rowSeat.reopen.from_tw = false := by
    cases hf : rowSeat.reopen.from_tw
    · rfl
    · have hs := (sb.rows.reopen_saved_sync at_ rowSeat inc
        ⟨sb.slot, (by rw [sb.state_eq]; intro hc; cases hc), (by rw [listSeat]; simp),
          matchedSeat⟩ hf).1
      rw [sb.state_eq] at hs; cases hs
  have hnotSentSeat : ∀ at', rowSeat.send.fin ≠ conn.Fin.Sent at' :=
    fin_not_sent_of_unsent_synSent matchedSeat eventsOld sb.state_eq sb.max_iss
  have hfin0 : ourFinSeq inc.proto = none :=
    TcpLayerTopHandshakeSynSentCrossingFields.crossing_ourFinSeq_none matchedSeat sb.state_eq
      hnotSentSeat
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matchedSeat.in_names
    rw [listSeat] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProc
  have hnoCong := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_take_none_of_noProc traceOld noProc
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hsyn : x.seg.isSyn = true := specSynOn
  have hact : x.d.action = .process := rfl
  have hactOpen : x.d.activeOpen = true := rfl
  have hreopen : x.d.reopen = false := rfl
  have hpass : passiveOpen (inc.proto ++ [.received x]) = false := by
    unfold passiveOpen peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      noPeer
    simp [Event.rx?, hnpNone, hsyn, hact, hactOpen]
  have hreo : reopenedLog (inc.proto ++ [.received x]) = false := by
    unfold reopenedLog peerSyn
    rw [TcpLayerTopHandshakeSynSentOwed.rxs_snoc]
    have hnpNone : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
      noPeer
    simp [Event.rx?, hnpNone, hsyn, hact, hreopen]
  have hdataLen : x.seg.data.length < 65536 := by
    have hle := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    change spec.data.length < 65536
    omega
  have hrcv := receiveState_crossing_unsent a' noProc noSyns hfin0 rfl rfl specSynOn hdataLen
  have hestFalse : established a' (inc.proto ++ [.received x]) = false := by
    have hsa := sndState_synAcked_false_of_ourSyns_nil a' (inc.proto ++ [.received x])
      (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns])
    simp [established, hsa]
  have hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none :=
    TcpLayerTopHandshakeSynSentCrossingCompose.rcvUpOffset_crossing noProc hestFalse hfin0
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matchedSeat.in_names inc
      incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matchedSeat.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have hloc : ∀ n, HostForm.network inc.pair = some n → m.localAddress = n.localAddress := by
    intro n hn
    rw [ports.2.2]
    unfold HostForm.network at hn
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hn
    · subst hn; rfl
    · subst hn; rfl
  obtain ⟨htr', hnoNew⟩ := TcpLayerTopHandshakeSynSentSynTrace.endpointTraceUntimed_crossingSyn (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu) key a' _ rfl fresh0.bytes_zero)
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ rowSeat)) deviceMtu) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m traceOld matchedSeat.no_pending_obl noPeer
    (Or.inr actOpening) matchedSeat.not_ended matchedSeat.not_awaiting_rst
    matchedSeat.not_pending_abort matchedSeat.no_abort_call flightBound entryTimes rfl rfl rfl
    challenge hinit (hloc _ pairNetwork) rfl hports (fun cap hcap => by simp [tcpLocalConfigOf] at hcap)
    agreedOk receive
  have hproj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
    have e := TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto inc a' x m
    have e2 : (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).proto =
        proj (entries inc.log ++ [Entry.received x m]) := by
      show proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log) = _
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    rw [e2] at e; exact e
  have hv := htr'.2.2.2.2.1
  rw [hproj] at hv
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have _ : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have _ : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have xHeader : x.seg.header = spec.header := rfl
  have hirs : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show x.seg.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [xHeader, specSeq, irsAfter, hcyc]
    apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega
  have hrnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [rnextAfter, irsAfter]
  have hnextU : UInt32.ofNat after.recv.next.val = x.seg.header.seq + 1 := by
    show UInt32.ofNat after.incarnation.recv.next.val = _
    rw [rnextAfter, xHeader, specSeq, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]; omega
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [efinN]
      have erEq : rowSeat.incarnation.recv_cold = row.incarnation.recv_cold := sb.recv_cold_eq
      rw [erEq, fresh0.early_far]; rewrite [seq.FAR_eq]; rfl
    have hed : after.recv.edge.val < 17179869184 := by
      show after.incarnation.recv.edge.val < _
      rw [edgeAfter, rnextAfter, hcyc]; omega
    unfold keptPeerFin
    split
    · rename_i hc; exfalso; obtain ⟨-, -, h3⟩ := hc; omega
    · rfl
  have hends : after.ends = rowSeat.ends := hrow .ends (by decide)
  have hsm : after.agreed.send_mss.val ≤
      min a'.sendMss (TcpEffect.deviceMss after.ends.network deviceMtu).val -
        (match after.agreed.stamps with | .On => 12 | .Off => 0) := by
    have ha : a'.sendMss = TcpLayerTier1.peerSendMss rowSeat.incarnation.ends.network
        decoded.options.mss := by
      show (match decoded.options.mss with
        | none => defaultSendMss net'.version | some mm => TcpProtoSpec.flooredMss mm.val) = _
      cases decoded.options.mss with
      | none =>
        have hdef : ∀ (n r : fictionet_proto_tcp.segment.Network), NetMatches n r →
            defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version =
              TcpLayerTier1.peerSendMss r none := by
          intro n r hm
          cases n <;> cases r <;> unfold NetMatches at hm <;>
            first
              | exact False.elim hm
              | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]; rfl)
        exact hdef net rowSeat.ends.network revSeat
      | some _ => rfl
    rw [ha, hends]
    show after.incarnation.agreed.send_mss.val ≤
      min (TcpLayerTier1.peerSendMss rowSeat.incarnation.ends.network decoded.options.mss)
        (TcpEffect.deviceMss rowSeat.incarnation.ends.network deviceMtu).val -
        (match after.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [smssN, stampsN]
    have hrm0 : rowSeat.incarnation.agreed.receive_mss = TcpEffect.deviceMss rowSeat.incarnation.ends.network deviceMtu :=
      matchedSeat.receive_mss_ok fourSeat
    rw [hrm0]
    cases (TcpLayerUser.connSynTimestampOffer rowSeat && sg.stamps.isSome) <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact TcpLayerTopHandshakeSynSentEstFields.sub_min_le _ _ _ _
  have hsack : after.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true := by
    have hsp : TcpSegmentRfc.isYes decoded.options.sack_permitted = x.seg.hasSackPermitted :=
      optionsRep.sp
    show after.incarnation.agreed.sack = _ ↔ _
    rw [sackN, ← hsp]
    cases decoded.options.sack_permitted <;>
      simp [TcpLayerTopHandshakeSynSentEstFacts.sackOf, TcpSegmentRfc.isYes]
  have hscale : after.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false := by
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    show after.incarnation.agreed.scaling = _ ↔ _
    rw [scaleN]
    cases hws : decoded.options.window_scale with
    | none =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => simp
      | cons _ _ => rw [hvs] at hw; cases hw
    | some _ =>
      rw [hws] at hw
      cases hvs : x.seg.wsValues with
      | nil => rw [hvs] at hw; cases hw
      | cons _ _ => simp
  have hshiftX : after.agreed.scaling = .On →
      ∃ sc ∈ x.seg.wsValues, after.agreed.send_shift.val = effectiveShift sc := by
    intro hon
    obtain ⟨sh, hsh, hval⟩ := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_shift_native
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival hon
    have hw : decoded.options.window_scale.map (·.val) = x.seg.wsValues.head? := optionsRep.ws
    rw [hsh] at hw
    cases hvs : x.seg.wsValues with
    | nil => rw [hvs] at hw; cases hw
    | cons h t =>
      rw [hvs] at hw
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hw
      refine ⟨h, List.mem_cons_self, ?_⟩
      show after.incarnation.agreed.send_shift.val = _
      rw [hval, ← hw]
      rfl
  have htsX : after.agreed.stamps = .On → x.seg.tsValues ≠ [] := by
    intro hon
    have h' : after.incarnation.agreed.stamps = .On := hon
    rw [stampsN] at h'
    cases hb : (TcpLayerUser.connSynTimestampOffer rowSeat && sg.stamps.isSome)
    · simp [hb] at h'
    · rw [Bool.and_eq_true] at hb
      have hsome := hb.2
      have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = x.seg.tsValues.head? :=
        optionsRep.ts
      rw [stampsEq] at hsome
      cases hd : decoded.options.timestamps with
      | none => simp [hd] at hsome
      | some t =>
        rw [hd] at hts
        intro hv; rw [hv] at hts; cases hts
  have ecnOffSeat : rowSeat.agreed.ecn = .Off := by rw [sb.agreed_eq]; exact fresh0.ecn_off
  have stampsOffSeat : rowSeat.agreed.stamps = .Off := by rw [sb.agreed_eq]; exact fresh0.stamps_off
  have openedSeat : rowSeat.opened = .Active := by rw [sb.opened_eq]; exact fresh0.active
  have eceClearSeat : rowSeat.ecn.ece_owed = false := by rw [sb.ecn_eq]; exact fresh0.ece_clear
  have holdClearSeat : rowSeat.ecn.timer_hold = false := by rw [sb.ecn_eq]; exact fresh0.hold_clear
  have urgentClearSeat : rowSeat.recv_cold.urgent_signaled = false := by
    rw [sb.recv_cold_eq]; exact fresh0.urgent_clear
  have unackZeroSeat : rowSeat.recv.unacknowledged = 0#u8 := by
    rw [sb.recv_eq]; exact fresh0.unacked_zero
  have ackFarSeat : rowSeat.timers.ack = seq.FAR := by
    rw [sb.timers_eq]; exact fresh0.ack_far
  have tsSmallSeat : rowSeat.send_cold.ts_bytes.val = 0 := by
    rw [sb.ts_bytes_eq]; exact fresh0.ts_bytes_zero
  have tsAtSeat : rowSeat.send_cold.ts_bytes_at.val ≤ rowSeat.now.val := by
    rw [sb.ts_bytes_at_eq, sb.now_eq]; exact fresh0.ts_bytes_at_le
  have hecn : after.agreed.ecn = .On → x.seg.isEcnSetupSyn = true := by
    intro hon
    rcases ecnN hon with hh | ⟨he, hc⟩
    · have h' : rowSeat.agreed.ecn = .On := hh
      rw [ecnOffSeat] at h'; cases h'
    · show x.seg.isInitialSyn && x.seg.header.flags.ece && x.seg.header.flags.cwr = true
      rw [xHeader, wireEce, wireCwr]
      simp [hinit, he, hc]
  let es : List (CallsEv Msg) :=
    [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ rowSeat) inc.pair x m]
  have hnowv : after.now.val = nativeClock.val := by rw [nowAfter]
  have hTs := TcpLayerTopHandshakeSynSentCrossingSync.crossing_ts_sync (deviceMtu := deviceMtu) (lwB := bufLaw laws)
    (lwE := runsLaw laws) (l' := (l ++ prelude) ++ es) (nm := slotRecordId at_ rowSeat)
    (a' := a') (x := x) (m := m) noProc rfl specSyn fresh0.bytes_zero
    (by show after.incarnation.send_cold.ts_bytes.val = 0; rw [hsendCold.1]; exact tsSmallSeat)
    (by
      show after.incarnation.send_cold.ts_bytes_at.val ≤ after.now.val
      rw [hsendCold.2, hnowv]
      exact Nat.le_trans tsAtSeat oldClockSeat)
    (by
      intro hon
      obtain ⟨p, hp, hrec, hat⟩ := htsN hon
      refine ⟨p.1, ?_, hrec,
        by show after.incarnation.recv_cold.ts_recent_at.val = t; rw [hat, nativeAt]⟩
      show decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val) = _
      rw [stampsEq] at hp
      cases hts : decoded.options.timestamps with
      | none => rw [hts] at hp; cases hp
      | some ts0 => rw [hts] at hp; obtain rfl := Option.some.inj hp; rfl)
    hlasN hnextU (by
      change after.incarnation.recv.edge.val - after.incarnation.recv.next.val ≤ 65535
      rw [edgeAfter, Nat.sub_self]
      exact Nat.zero_le _)
  have hEcn := crossing_ecn_sync_unsent (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    matchedSeat sb.state_eq noProc noSyns rfl specAckOff specSyn rfl eceClearSeat holdClearSeat
    hecnState.1 hecnState.2.1 hecnState.2.2.1 hecnState.2.2.2.1 hecnAN
    (fun he hset => by
      have hset' : spec.isEcnSetupSyn = true := hset
      unfold Segment.isEcnSetupSyn at hset'
      rw [wireEce, wireCwr] at hset'
      simp only [Bool.and_eq_true] at hset'
      exact hecnSN he hset'.1.2 hset'.2)
    unaAfter maxAfter finAfter issAfter
  have hAlive := TcpLayerTopHandshakeSynSentCrossingSync.crossing_alive_sync
    (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    matchedSeat sb.state_eq stateAfter noProc rfl unaSeat hidle hoffN
    (fun hi => by
      obtain ⟨h1, h2, h3⟩ := honN hi
      exact ⟨h1, by show after.incarnation.last_heard.val = t; rw [h2, nativeAt],
        by show after.incarnation.keep_alive_from.val = t; rw [h3, nativeAt]⟩)
    hpa
  have hKarn := TcpLayerTopHandshakeSynSentCrossingSync.crossing_karn_sync
    (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    matchedSeat sb.state_eq noProc unaAfter maxAfter hkarnN hkactN hkoffN stampsOffSeat
  have openCall : (entries inc.log).any Entry.openCall = true := by
    have hcl := (matchedSeat.live_sync fourSeat).1
    unfold connectionLive at hcl
    have hpE : phase inc.agreed (proj (entries inc.log)) = .start := phaseStart
    rw [hpE] at hcl
    simp only [bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hcl
    exact hcl.1
  have opened := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_congestion_opened
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowSeat with now := nativeClock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound after arrival
  have repair := opened.2.2.2.2.1
  have hstampsX : (match after.agreed.stamps with | .On => true | .Off => false) =
      (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened &&
        !x.seg.tsValues.isEmpty) := by
    have hsome : sg.stamps.isSome = !x.seg.tsValues.isEmpty := by
      have hts : decoded.options.timestamps.map TcpSegmentRfc.tsPair = x.seg.tsValues.head? :=
        optionsRep.ts
      rw [stampsEq]
      cases hd : decoded.options.timestamps with
      | none =>
        rw [hd] at hts
        cases hv : x.seg.tsValues with
        | nil => rfl
        | cons a b => rw [hv] at hts; cases hts
      | some t =>
        rw [hd] at hts
        cases hv : x.seg.tsValues with
        | nil => rw [hv] at hts; cases hts
        | cons a b => rfl
    have tsOfferSeat : TcpLayerUser.connSynTimestampOffer rowSeat =
        tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened := by
      have hcur : rowSeat.send_cold.active_ts_offer = .Current := by
        rw [sb.active_ts_offer_eq]; exact fresh0.unsent_ts_offer maxIss
      unfold TcpLayerUser.connSynTimestampOffer
      rw [hcur]
      exact matchedSeat.settings_reads.1
    have h' : after.incarnation.agreed.stamps = _ := stampsN
    show (match after.incarnation.agreed.stamps with | .On => true | .Off => false) = _
    rw [h', ← tsOfferSeat, ← hsome]
    cases (TcpLayerUser.connSynTimestampOffer rowSeat && sg.stamps.isSome) <;> rfl
  obtain ⟨took, kept⟩ := TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_edge
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowSeat with now := nativeClock } after decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
    roomSeat positive shiftBound arrival
  -- The highest edge stays below ISS while our SYN is unsent.
  have low : after.send.edge.val ≤ 4294967296 := by
    have same : after.send.edge = rowSeat.send.edge :=
      kept.trans (ite_eq_right (show ¬ rowSeat.send.iss < rowSeat.send.max by
        rw [sb.max_iss]; exact lt_irrefl _))
    rw [same]
    exact ((matchedSeat.edge_sync fourSeat (by rw [sb.state_eq]; nofun)).unset
      (TcpLayerEdge.maxOfferedEdge_no_syn noSyns)).2
  have narrow : after.send.taken.val ≤ 65535 :=
    took.trans_le (Nat.le_of_lt_succ sg.window.hBounds)
  have hrest := crossing_hrest_unsent (hnoCong := hnoCong) (hcmss := opened.1) (low := low) (narrow := narrow)
    (answered := TcpLayerReplyWithheld.answered_of_accepted rfl)
    (hsendPos := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_sendMssPos
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowSeat nativeClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive shiftBound sb.state_eq after arrival) (l' := (l ++ prelude) ++ es) (a' := a') (x := x) (m := m)
    (hstampsX := hstampsX)
    matchedSeat sb.state_eq unaSeat sb.max_iss stateAfter noProc noSyns hfin0 phaseStart openCall
    rfl specAckOff specRstOff specSyn hinit rfl hrcv fresh0.no_owed hsa0 hrs hpass hreo hstart hup0
    hv hnoNew issAfter unaAfter maxAfter finAfter hbuf (nextAfter.trans issAfter.symm) hirs
    hrnext urgentAfter (rfinAfter.trans rfin0) hkf
    (by
      show after.incarnation.recv_cold.early_fin = _
      have erEq : rowSeat.incarnation.recv_cold = row.incarnation.recv_cold := sb.recv_cold_eq
      rw [efinN, erEq, fresh0.early_far])
    (by show after.recv_buffer.len = _; rw [rbufAfter]; exact rbuf0)
    (by show after.early.len = _; rw [earlyAfter]; exact early0)
    (urgN.trans urgentClearSeat) (unackN.trans unackZeroSeat) (ackTimerAfter.trans ackFarSeat)
    hrxAck.1 hrxAck.2 rtAfter (hrow .rtt (by decide))
    (by
      change after.incarnation.agreed.receive_mss = TcpEffect.deviceMss after.ends.network deviceMtu
      rw [rmssN, hends]
      exact matchedSeat.receive_mss_ok fourSeat)
    (hopen.trans openedSeat)
    (htw.trans fromTwSeat) settledAfter hecn hscale hshiftX htsX hsack repair hsm rfl rfl rfl rfl hTs hEcn hAlive hKarn
    (hrow .offerTs (by decide))
    (by
      have hwinN : x.seg.header.window.toNat = sg.window.val := by
        rw [xHeader, specWindow, UInt16.toNat_ofNat']
        have := sg.window.hBounds
        simp only [UScalarTy.U16_numBits_eq] at this
        omega
      unfold peerWindow
      simp only [hsyn, ↓reduceIte]
      rw [hwinN]
      exact maxWindowAfter.symm)
    (by
      apply UScalar.eq_of_val_eq
      show after.incarnation.send.wl1.val = after.incarnation.recv.irs.val
      rw [wl1After, irsAfter])
    (by
      show UInt32.ofNat after.incarnation.send.wl2.val = x.seg.header.ack
      rw [xHeader, specAck, wl2After, hcyc]
      apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega)
    (hrow .probes (by decide))
  have hoff : ackedStreamOffset a' (inc.proto ++ [.received x]) =
      ackedStreamOffset inc.agreed inc.proto := by
    rw [TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil a' _
        (by rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, noSyns]),
      TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed _ noSyns]
  have hkept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_fieldKept (deviceMtu := deviceMtu)
    (nm := slotRecordId at_ rowSeat) (l := l ++ prelude) (es := es) (a' := a') (x := x) (m := m)
    noProc rfl listensFalse hfin0
    (Or.inl (TcpLayerTopHandshakeSynSentCrossingSync.crossing_hclose hrcv)) hoff
  have hmatch := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_rowMatchesInc
    (inc' := TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m)
    matchedSeat sb.state_eq stateAfter hrow ⟨rfl, rfl⟩ hkept hrest
  have freshSeat : rowSeat.reopen.from_tw = false →
      FreshIssSelected key rowSeat ∧ rowSeat.incarnation.isn_chosen_at.val / 1000 ≤ nativeClock.val := by
    intro _
    have rowFresh : row.reopen.from_tw = false := by
      cases hf : row.reopen.from_tw
      · rfl
      · have hs := (rows.reopen_saved_sync at_ row inc
          ⟨slot, (by rw [state]; intro hc; cases hc), last0, matched0⟩ hf).1
        rw [state] at hs; cases hs
    have keyEq : base.key = key := baseRel.clock_inv.key_eq
    obtain ⟨sel, le⟩ := sb.fresh_iss rowFresh (fun seated => by
      obtain ⟨sel0, le0⟩ := baseRel.clock_inv.row_fresh_isn at_ row slot rowFresh seated
        ⟨Or.inl state, maxIss⟩
      rw [← keyEq] at sel0
      exact ⟨sel0, le0.trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)⟩)
    rw [keyEq] at sel
    exact ⟨sel, le⟩
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have rowClauses : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places (slotRecordId at_ rowSeat)) key cookieKey deviceMtu afterHost
      ((l ++ prelude) ++ es) at_ after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) :=
    crossing_procRowOk_unsent sb.rows sb.notBefore sb.slot listSeat matchedSeat sb.state_eq
      sb.max_iss noSyns oldClockSeat noAck noRst synSet roomSeat positive arrival
      holdClearSeat (hecnState.2.2.2.1.trans holdClearSeat) hmatch freshSeat openedSeat
  have hrecStep : RowRecords deviceMtu (runsLaw laws) rowSeat inc →
      RowRecords deviceMtu (runsLaw laws) after
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
    intro oldRec
    have readsRow : TcpLayerTopRowReads.RowReads deviceMtu after
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) :=
      crossing_row_reads_unsent sb.state_eq sb.max_iss unaSeat oldRec.2.1
      sb.isn_seated noProc noSyns phaseStart hfin0
      (TcpLayerTopStreamClosedRx.ectEver_false_of_off matchedSeat fourSeat ecnOffSeat) oldClockSeat rfl
      settledAfter noAck noRst synSet roomSeat positive shiftBound arrival
      (fun received on => by
        have setup := hmatch.ecn_setup_syn_ack (by rw [received]; trivial) on
          (unaAfter.trans (unaSeat.trans issAfter.symm))
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto] at setup ⊢
        exact TcpLayerEcnRefused.ecnRefused_first_setup
          (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc noProc)
          (by simp [TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc rfl hsyn]) setup)
    refine ⟨?_, readsRow, TcpLayerTopRowsInvPlusArriveSynSent.crossing_path_sack sb.state_eq stampsEq
      noAck noRst synSet roomSeat positive shiftBound arrival oldRec.2.2.1 oldRec.2.2.2 noProc unaSeat
      (sb.rows.slot_wf at_ rowSeat sb.slot).sack_board
      readsRow⟩
    have nextSeat : rowSeat.send.next = rowSeat.send.una := by
      have unaNext := boundSeat.una_le_next
      have nextMax := boundSeat.next_le_max
      have m := congrArg UScalar.val sb.max_iss
      have u := congrArg UScalar.val unaSeat
      apply UScalar.eq_of_val_eq
      dsimp only [conn.Conn.send] at *
      omega
    exact crossing_recovery_unsent sb.state_eq sb.max_iss unaSeat oldRec.1 stampsOffSeat noProc
      noSyns specAckOff hestFalse oldClockSeat noAck noRst synSet roomSeat positive shiftBound
      arrival nextSeat
  obtain ⟨related, atTime, onTime, recStep⟩ :=
    TcpLayerTopRowsInvPlusArriveSynSent.synSent_crossing_step_records
      (values := TcpLayerTopHandshakeSynSentFirstValues.crossing_firstOf optionsRep.mss optionsRep.ws (stamped := htsX)
        fun sh hw => by
          have shift := ((TcpLayerTopHandshakeSynSentCrossingArrive.agree_crossing_parts _ _ _ _ _ _ _ _ _ _ _
            hagree).2.2 sh hw).1
          rw [afterShape]
          dsimp only [conn.Conn.agreed]
          split <;> exact shift)
      (s' := afterHost) (x := x) (m := m) (hs'_gen := sb.host_generation.symm)
      (hs'_ck := sb.host_cookies.symm) (hs'_am := sb.host_cookie_ack_mtu.symm) (hs'_dev := sb.host_device_mtu.symm)
      sb.rel reads sb.rows sb.notBefore sb.due sb.slot sb.state_eq listSeat matchedSeat
      clock.symm reading readsAfter
      (by show nativeClock.val = _; rw [sb.clock_eq]; exact clockAtMax)
      (by show base.owed = baseSeated.owed; exact sb.owed_eq.symm)
      (by show base.owed_start = baseSeated.owed_start; exact sb.owed_start_eq.symm)
      (by show base.owed_len = baseSeated.owed_len; exact sb.owed_len_eq.symm)
      (by show base.key = baseSeated.key; exact sb.key_eq.symm)
      (by show base.turn = baseSeated.turn; exact sb.turn_eq.symm)
      (by
        show (after.reports.pending || (row.reports.pending || base.reports_owed)) =
          (after.reports.pending || (rowSeat.reports.pending || baseSeated.reports_owed))
        rw [sb.reports_eq, sb.reports_owed_eq])
      (by
        show (row.retrans.negative_advice_owed || base.advice_owed) =
          (rowSeat.retrans.negative_advice_owed || baseSeated.advice_owed)
        rw [sb.retrans_eq, sb.advice_owed_eq])
      (by show base.deferred_mask = baseSeated.deferred_mask; exact sb.deferred_mask_eq.symm)
      (by show base.deferred_at = baseSeated.deferred_at; exact sb.deferred_at_eq.symm)
      (count.trans sb.count_eq.symm)
      (fun j ne => (other j ne).trans (sb.other_eq j ne).symm)
      atRow genAfter endsAfter stateAfter (by rw [nowAfter])
      (TcpEffect.arrive_syn_sent_timer arrival sb.state_eq unaSeat boundSeat.una_le_next boundSeat.next_le_max).at_now deferredAfter
      reportsAfter adviceAfter rowClauses hrecStep
      (TcpLayerTopHandshakeSynSentCrossingRetry.crossing_retry noAck noRst synSet roomSeat positive
        shiftBound sb.state_eq arrival (sb.rows.slot_wf at_ rowSeat sb.slot).flight unaSeat
        (by have := congrArg UScalar.val sb.max_iss; omega) matchedSeat hfin0 specAckOff)
  rw [clock] at atTime onTime
  obtain ⟨csAfter, readsStep, rowsAfter, notBeforeAfter, dueAfter, recordsAfter⟩ := recStep
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, ⟨csAfter, readsStep, rowsAfter,
    notBeforeAfter, dueAfter, fun old => recordsAfter (sb.records noHandoff old)⟩⟩

end TcpLayerTopHandshakeSynSentPlusJoin
