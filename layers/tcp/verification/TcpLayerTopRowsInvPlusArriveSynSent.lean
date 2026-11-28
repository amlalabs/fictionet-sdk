import TcpLayerTopRowsInvPlusArriveSynSentSteps
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopRowDeferredOriginRx
import TcpLayerTopRowsInvPlusFolds
import TcpLayerTopDataPhaseSelectPlus
import TcpLayerTopRowsInvPlusProc
import TcpLayerTopHandshakeSynSentPlusJoin
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopHandshakeSynSentCompose
import TcpLayerTopHandshakeSynSentProcess
import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopHandshakeSynSentZeroMss
import TcpLayerTopHandshakeSynSentZeroMssAbort
import TcpLayerTopHandshakeSynSentCrossingArrive
import TcpLayerTopHandshakeSynSentCrossingCompose
import TcpLayerTopHandshakeSynSentCrossingStep
import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstReact
import TcpLayerTopHandshakeSynSentDropStep
import TcpLayerTopHandshakeSynSentResetStep
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopHandshakeSynSentConnRstRow
import TcpLayerTopHandshakeSynRecvCloseStep
import TcpLayerTopHandshakeConnRstStep
import TcpLayerTopDataArriveRst
import TcpLayerTopRowsInvPlusArriveOpenData
import TcpLayerTopTimersTickResidual

/-! # Carried `SYN-SENT` matched-arrival leaf (`TcpLayerTopRowsInvPlusArriveSynSent`)

Discharges the `synSent` matched-arrival leaf of
`TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves` over the
carried invariant `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`:
`RowRecovery`, `RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`):

1. **Shared with the unsent arms** (in `TcpLayerTopRowsInvPlusArriveSynSentSteps`):
   the carried helpers, the `RecordsStep` wrappers of every `SYN-SENT` step, and
   the quiet arms `arrive_synSent_quiet_taken_plus` / `arrive_synSent_quiet_plus`.
2. **The other `SYN-SENT` arrival arms over `ArriveOblPlus` and
   `TakenArriveOblPlus`:**
   - `arrive_synSent_full_reset_plus` (`QuietSynSentFullReset`),
   - `arrive_synSent_zeroMss_full_plus` (`send_mss_for = 0` + full ring),
   - `synSent_unsent_quiet_ack_plus` (quiet unsent non-RST `<ACK>`),
   - `arrive_synSent_zeroMss_bare_taken_plus` / `_plus` (`zeroMss` + bare `<SYN>`),
   - `arrive_synSent_zeroMss_synAck_taken_plus` / `_plus` (`zeroMss` + `<SYN,ACK>` abort),
   - `arrive_synSent_crossing_taken_plus` / `_plus` (simultaneous-open `<SYN>`),
   - `arrive_synSent_synAck_bare_taken_plus` / `_plus` (bare `<SYN,ACK>`),
   - `arrive_synSent_process_plus` / `arrive_synSent_process_taken_plus`.
3. **Due-timer `SYN-SENT` arrival over `ArriveOblPlus`:**
   `arriveOblPlus_of_open_tick_taken`, `arriveOblPlus_of_open_tick_owed_pos`,
   `finish_synSent_due_closed_plus`, and `arrive_synSent_due_sent_plus_obl`,
   threading `TcpTopInvPlus` through `synSent_due_tick_plus`.
4. **Drop-in `synSent` leaf:** `arrive_synSent_plus`, matching the exact
   signature of `TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves`'s
   `synSent` parameter, parameterizing only the genuinely open inner
   sub-obligations in `SynSentArrivePlusResidual`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok ce_of_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts
  decode_received_ok_hdr_facts seg_of_spec SameRows find_for_loop_congr_ok
  find_for_congr_ok NetMatches find_for_conn_ends be32_hdr_ports_flags
  take_with_ce_phase3_to_general take_with_ce_phase3_to_general_received
  take_with_ce_no_match_eq)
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
open TcpLayerTopTimersChosen (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynSent

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Quiet `SYN-SENT` zero-MSS bare `<SYN>` with room in the reset ring, as `TakenArriveOblPlus`. -/
theorem arrive_synSent_zeroMss_bare_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroBareGuard laws s row decoded) :
    TakenArriveOblPlus mem laws config key s l h now b := by
  refine arrive_selected_of_general_step_unicast_taken_plus H target ?_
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
  have hpath := pathRoom_of_rowsInvPlus rows baseRecords slot state
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, zero, originalRoom⟩ := controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec, specAck, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq; omega
  have zeroAt : ∀ (n : U64) (o : Bool), arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n, owes := o }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    intro n o; rw [send_mss_for_frame, stampsEq, isSome_map]; exact zero
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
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
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, _, _, maxLimit, _, _⟩ := bound
  have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  obtain ⟨reply, resetRun, replyValue⟩ := reset_for_noAck_spec sg noAck noRst textBound
  have nativeArrive := TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_bare_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes 0#u8
    noAck noRst synSet (zeroAt row.now true)
  rw [resetRun, bind_ok] at nativeArrive
  have phaseSent := phase_synSent_of_row matched state sent
  have hours : TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true :=
    TcpLayerTopHandshakeSynSentZeroMss.ourTsOffered_of_row matched state phaseSent
  have ackOff : x.seg.header.flags.ack = false := wireAck.trans noAck
  have rstOff : x.seg.header.flags.rst = false := wireRst.trans noRst
  have synOn : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have clean := (rows.pre_sync_clean at_ row slot).2.2 state
  obtain ⟨act, actOk, -, -, -, processed⟩ := TcpLayerTopHandshakeSynSentClassify.classify_synSent
    config.receive_bytes key matched decoded sg bytes 0#u8 _ x state sent
    (by omega) (by rw [cycleValue]; exact cycle) (by have := maxLimit; rw [limit] at this ⊢; omega)
    una clean.1 clean.2.2.2.2 seqSpec specAck flagSpec textEq textBound (Slice.len bytes)
    optionsRep segment hpath hours nativeArrive
  have actCases := (TcpLayerTopHandshakeSynSentZeroMss.actionOk_synSent_bare _ inc.agreed inc.proto
    { x with d := { x.d with action := act } } phaseSent ackOff rstOff synOn).mp actOk
  have isRst : act = .replyRst := by
    rcases actCases with isProc | ⟨_, isRst⟩
    · cases (processed isProc).1
    · exact isRst
  subst isRst
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := actOk
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _; intro h0; cases h0
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same; rw [pairNetwork] at same; cases same; exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro n found; rw [pairNetwork] at found; cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast' : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast', Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due0, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due0
    rw [callTime] at dueTime; exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by rw [state]; exact conn.State.noConfusion)).2
    rw [twFar] at flag; cases flag
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    cases ce
    · have eq := baseObservation.1.1
      have owedEq : base.owed = s.owed :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
      have lenEq : base.owed_len = s.owed_len :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
      rw [owedEq, lenEq]; exact originalRoom
    · have eq := baseObservation.1; subst base; exact originalRoom
  have geometry := baseRel.clock_inv
  obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, reply', take, frame, count, atRow, other,
    ⟨cap, len, older, queuedItem⟩, endRead, marks, tosRead, replyRun, itemEnds, itemTos, itemHop,
    itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_bare
      mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state sent
      clockAtMax oldClock quietAtClock far unaLimit textBound noAck noRst synSet
      (zeroAt nativeClock true)
      geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
      (((baseRecords at_ row slot).last inc last).2.1.syn_sent state).stamps_off
  have sameReply : reply' = reply := by cases ok_inj (replyRun.symm.trans resetRun); rfl
  have endMatch : ends = row.ends :=
    ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork sourceEq.symm destEq.symm))
  have tosMatch : tos = row.tos &&& 252#u8 :=
    ok_inj (tosRead.symm.trans (tx_tos_rst_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock, owes := true }))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  have ackField : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat item.ack.val := by
    rw [itemAck, sameReply]
    show spec.header.seq + UInt32.ofNat spec.segLen = UInt32.ofNat reply.val
    rw [replyValue]; unfold Segment.segLen; rw [seqSpec, ← textEq, flagSpec]
    apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
  have itemMatches := owedItem_rstTx_noAck item x m t present ecr hold matched fourTuple pairNetwork
    ackOff (itemEnds.trans endMatch) (itemTos.trans tosMatch) itemHop itemPresent itemStamp itemEcho
    itemSeq ackField itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) := fun _ e same => stamp_mem_tsValues optionsRep stampsEq marks same
  have noPeer := peerSyn_none_of_synSent state matched
  have notCrossing := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl (readAction _ pairNetwork) rfl outside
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
  have pendingAtUna : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
    intro _
    obtain ⟨iss, sndUna, sndNext, _⟩ := matched.snd_sync fourTuple sent
    have positive : 0 < ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat := by
      rw [sndNext, sndUna, una, maxEq, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    unfold outstanding inRange32; rw [iss, sndUna]
    have dist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (UInt32.ofNat row.send.una.val).toNat (UInt32.ofNat row.send.una.val).toNat = some 0 := by
      unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
      have b0 := (UInt32.ofNat row.send.una.val).toNat_lt; simp; omega
    have presentIss : (some (UInt32.ofNat row.send.iss.val)).isSome = true := rfl
    rw [presentIss, Bool.true_and, dist, Option.any_some, decide_eq_true_eq]; rwa [← sndUna]
  have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
  have stateFacts := matched.state_sync fourTuple
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro _; have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← callTime, clockAtMax]; exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (tsval := 0) (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
    reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
    matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
    matched.no_pending_obl phaseStarted flightBound matched.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen,
      netSwap, TcpSegmentRfc.netOf]) rfl
    challenge receive rfl stampEcho
    (fun _ => Or.inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _ noPeer⟩)
    (fun _ nonzero => (nonzero rfl).elim) notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip
  have matchedAfter := rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
    (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl rfl pendingAtUna noPending
  obtain ⟨related, atTime, onTime, recStep⟩ := connRst_step_records_rstTx
    (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (more := rstMore inc x m) (item := item) (ow := true)
    baseRel reads rows notBefore due slot state list matched (Or.inl phaseStarted) pairNetwork
    rfl (fun hp _ => absurd hp phaseStarted) stampEcho notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip (by rw [frame]; exact clockAtMax) (by rw [frame]) cap len room
    older queuedItem (by rw [timeEq]; exact itemMatches) (by rw [frame]) (by rw [frame])
    (by rw [frame]; exact reports) (by rw [frame]; exact advice) (by rw [frame]) (by rw [frame])
    (by rw [frame]; exact count) (fun j ne => by rw [frame]; exact other j ne)
    nativeClock oldClock (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
    (by rw [timeEq]; exact matchedAfter)
  rw [clock] at related atTime onTime recStep
  exact ⟨at_, after, _, take, related, atTime, onTime, recStep⟩

theorem arrive_synSent_zeroMss_bare_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroBareGuard laws s row decoded) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    (arrive_synSent_zeroMss_bare_taken_plus H target state sent quiet controls)

/-- Quiet `SYN-SENT` zero-MSS `<SYN,ACK>` with room (reset + abort to `.Closed`),
as `TakenArriveOblPlus`. -/
theorem arrive_synSent_zeroMss_synAck_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroSynAckGuard laws s row decoded) :
    TakenArriveOblPlus mem laws config key s l h now b := by
  refine arrive_selected_of_general_step_unicast_taken_plus H target ?_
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
  have hpath := pathRoom_of_rowsInvPlus rows baseRecords slot state
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, acceptable, zero, originalRoom⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet; rw [← ackBits] at acceptable
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec, specAck, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq; omega
  have zeroAt : ∀ (n : U64) (o : Bool), arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n, owes := o }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    intro n o; rw [send_mss_for_frame, stampsEq, isSome_map]; exact zero
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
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
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, _, _, maxLimit, _, _⟩ := bound
  have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  obtain ⟨ackL, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  have inRange := acceptable ackL lifted
  have accepts : ((row.send.una < ackL) && (ackL <= row.send.max)) = true := by
    have inRange' := inRange
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inRange'
    change (¬ ackL.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ackL.val at inRange'
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ackL.val ∧ ackL.val ≤ row.send.max.val; rw [una]; omega
  have notSynRecv : ({ row with owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived; rw [state]; exact conn.State.noConfusion
  obtain ⟨cm0, resetRun0, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with owes := true } notSynRecv
  have nativeArrive := TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_synAck_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes 0#u8
    ackL ackSet lifted inRange accepts noRst synSet (zeroAt row.now true)
  rw [resetRun0, bind_ok, TcpLayerTopHandshakeSynSentProcessStep.reset_for_ack_spec sg ackSet noRst,
    bind_ok] at nativeArrive
  have phaseSent := phase_synSent_of_row matched state sent
  have hours : TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true :=
    TcpLayerTopHandshakeSynSentZeroMss.ourTsOffered_of_row matched state phaseSent
  have ackOn : x.seg.header.flags.ack = true := wireAck.trans ackSet
  have rstOff : x.seg.header.flags.rst = false := wireRst.trans noRst
  have synOn : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have clean := (rows.pre_sync_clean at_ row slot).2.2 state
  obtain ⟨act, actOk, -, replied, -, processed⟩ := TcpLayerTopHandshakeSynSentClassify.classify_synSent
    config.receive_bytes key matched decoded sg bytes 0#u8 _ x state sent
    (by omega) (by rw [cycleValue]; exact cycle) (by have := maxLimit; rw [limit] at this ⊢; omega)
    una clean.1 clean.2.2.2.2 seqSpec specAck flagSpec textEq textBound (Slice.len bytes)
    optionsRep segment hpath hours nativeArrive
  have actCases := action_of_actionOk_synSent_synAck _ inc.agreed inc.proto
    { x with d := { x.d with action := act } } phaseSent ackOn rstOff synOn actOk
  have isRst : act = .replyRst := by
    rcases actCases with isProc | isRst
    · cases (processed isProc).1
    · exact isRst
  subst isRst
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := actOk
  have abort : synSentNoRoomAbort inc.agreed inc.proto x := by
    rcases (replied rfl).2 with same | ⟨_, ab⟩
    · have closedState := congrArg (fun c : conn.Conn Bf Rn => c.state) same
      change conn.State.Closed = row.state at closedState; rw [state] at closedState; cases closedState
    · exact ab
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _; intro h0; cases h0
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same; rw [pairNetwork] at same; cases same; exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro n found; rw [pairNetwork] at found; cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast' : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast', Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due0, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due0
    rw [callTime] at dueTime; exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by rw [state]; exact conn.State.noConfusion)).2
    rw [twFar] at flag; cases flag
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    cases ce
    · have eq := baseObservation.1.1
      have owedEq : base.owed = s.owed :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
      have lenEq : base.owed_len = s.owed_len :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
      rw [owedEq, lenEq]; exact originalRoom
    · have eq := baseObservation.1; subst base; exact originalRoom
  have geometry := baseRel.clock_inv
  obtain ⟨after, closed, rowsFinal, ends, present, ecr, tos, hop, item, closedRun, _, take, frame,
    count, atRow, other, ⟨cap, len, older, queuedItem⟩, endRead, _, resetMarks, itemEnds,
    itemTos, itemHop, itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_synAck
      mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state sent
      clockAtMax oldClock quietAtClock far unaLimit una ackSet noRst synSet acceptable
      (zeroAt nativeClock true)
      geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
  let replyRow : conn.Conn Bf Rn := { row with now := nativeClock, owes := true }
  have replyNotSynRecv : replyRow.state ≠ .SynReceived := by
    change row.state ≠ .SynReceived; rw [state]; exact conn.State.noConfusion
  obtain ⟨cm, resetRun, deferred, sound⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    replyRow replyNotSynRecv
  have closedEq : closed = resetRow replyRow cm := ok_inj (closedRun.symm.trans resetRun)
  subst closedEq
  obtain ⟨tosZero, hopNone⟩ := resetMarks.1 (Or.inl rfl)
  have endMatch : ends = row.ends :=
    ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork sourceEq.symm destEq.symm))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  let more : SendMore := { rstMore inc x m with diffserv := 0 }
  have itemMatches := owedItem_rstTx_closed item x m t present ecr hold matched fourTuple pairNetwork
    ackOn (itemEnds.trans endMatch) (itemTos.trans tosZero) (itemHop.trans hopNone) itemPresent
    itemStamp itemEcho (by rw [itemSeq]; exact specAck) itemAck itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) := fun hack => by rw [ackOn] at hack; cases hack
  have noPeer := peerSyn_none_of_synSent state matched
  have notCrossing := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl (readAction _ pairNetwork) rfl outside
  have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseSent]; decide
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have pendingAtUna : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
    intro _
    obtain ⟨iss, sndUna, sndNext, _⟩ := matched.snd_sync fourTuple sent
    have positive : 0 < ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat := by
      rw [sndNext, sndUna, una, maxEq, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    unfold outstanding inRange32; rw [iss, sndUna]
    have dist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (UInt32.ofNat row.send.una.val).toNat (UInt32.ofNat row.send.una.val).toNat = some 0 := by
      unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
      have b0 := (UInt32.ofNat row.send.una.val).toNat_lt; simp; omega
    have presentIss : (some (UInt32.ofNat row.send.iss.val)).isSome = true := rfl
    rw [presentIss, Bool.true_and, dist, Option.any_some, decide_eq_true_eq]; rwa [← sndUna]
  have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
  have stateFacts := matched.state_sync fourTuple
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro _; have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← callTime, clockAtMax]; exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨readsRst, -, noPending, protoRst⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (tsval := 0) (stamp := rstStamp present ecr) (hold := hold) (more := more)
    reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
    matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
    matched.no_pending_obl phaseStarted flightBound matched.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen,
      netSwap, TcpSegmentRfc.netOf]) rfl
    challenge receive rfl stampEcho
    (fun _ => Or.inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _ noPeer⟩)
    (fun _ nonzero => (nonzero rfl).elim) notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip
  have matchedAfter := rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
    (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl rfl pendingAtUna noPending
  obtain ⟨finalRead, backFinal, readFinal, mutFinal⟩ := laws.rows.1 rowsFinal at_
  rw [atRow] at readFinal; obtain rfl := ok_inj readFinal
  obtain ⟨midCount, midRows⟩ := laws.rows.2.1 rowsFinal at_ _ backFinal mutFinal replyRow
  let sMid : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := backFinal (some replyRow)
      owed := after.owed
      owed_len := after.owed_len }
  have afterRows : after.rows = rowsFinal := by rw [frame]
  have midAt : mem.fictionet_corelayerRowsSelf_RowsConnInst.row sMid.rows at_ = ok (some replyRow) := by
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backFinal (some replyRow)) at_ = _
    rw [midRows, ite_eq_left rfl]
  have midOther : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row sMid.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j := by
    intro j ne
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backFinal (some replyRow)) j = _
    rw [midRows, ite_eq_right ne]; exact other j ne
  have midCnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count sMid.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows := midCount.trans count
  obtain ⟨relA, atA, onTimeA, recStepA⟩ := connRst_step_records_rstTx
    (s' := sMid) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (more := more) (item := item) (ow := true)
    baseRel reads rows notBefore due slot state list matched (Or.inl phaseStarted) pairNetwork
    rfl (fun hp _ => absurd hp phaseStarted) stampEcho notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip clockAtMax rfl cap len room
    older queuedItem (by rw [timeEq]; exact itemMatches) rfl rfl rfl rfl rfl rfl
    midCnt midOther nativeClock oldClock (Nat.le_refl _) midAt
    (fun _ => rfl) (by rw [timeEq]; exact matchedAfter)
  rw [clock] at relA atA onTimeA recStepA
  let nm := slotRecordId at_ row
  let specNet := netSwap (TcpSegmentRfc.netOf net)
  let txA := rstTx specNet x.seg t (rstStamp present ecr) hold
  let evA : CallsEv Msg := .connRstOwe t nm inc.pair x m txA more
  let inc2 := rstInc inc x m txA more
  let csA : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have readsA : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ prelude ++ [evA])) csA := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst]
    exact readsRst
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent txA] := protoRst
  have hne : x.d.action ≠ .process := by change RxAction.replyRst ≠ .process; decide
  have hinc_mem : inc ∈ cs nm := by rw [list]; simp
  have hquiet_tx := quietRst_rstTx specNet x.seg t (rstStamp present ecr) hold
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx specNet
    inc.agreed inc.proto x t (rstStamp present ecr) hold _ rfl matched.no_owed_rst rfl matched.not_ended
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne notCrossing]
    exact rows.all_syns_ws nm matched.in_names inc hinc_mem
  have hlive : row.state ≠ .Closed := by rw [state]; exact conn.State.noConfusion
  have HstepA : TcpLayerTopFrameHost.SlotStep mem laws base sMid cs csA (l ++ prelude) [evA] x.t at_ row
      replyRow init inc inc2 :=
    { slot := slot, at_row := midAt, count := midCnt, other := midOther,
      generation_eq := rfl, cs_nm := list, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := matched, quiet := TcpLayerTopHandshakeConnRstHost.quietOf_connRst rfl,
      clk_le := by show base.clock.val ≤ nativeClock.val; rw [clockAtMax]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => h0 }
  have matchedReply := TcpLayerTopFrameHost.rowMatchesInc_owes true matchedAfter
  have rowsA := TcpLayerTopFrameHostRows.rowsInv_after HstepA reads rows readsA relA.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes HstepA rows hlive oldClock matchedReply hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same HstepA rows rfl rfl rfl)
  have notBeforeA := TcpLayerTopFrameHostDue.notBefore_after HstepA rows notBefore
    (TcpLayerTopFrameHostDue.changedNotBefore_now HstepA notBefore oldClock
      (fun htw => by rw [state] at htw; cases htw))
  have dueA := TcpLayerTopFrameHostDue.due_after HstepA rows due
    (TcpLayerTopFrameHostDue.changedDue_now_owes HstepA due (fun _ => rfl)
      (by rw [hproto2']; exact howed2) (by rw [hproto2']; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := txA) rfl
        (by rw [hproto2']; simp) hne))
  obtain ⟨midRead, backMid, readMid, mutMid⟩ := laws.rows.1 sMid.rows at_
  rw [midAt] at readMid; obtain rfl := ok_inj readMid
  have midSlot : SlotSome mem sMid at_ replyRow := by
    obtain ⟨n0, hn0, hlt0, _⟩ := slot; exact ⟨n0, by rw [midCnt]; exact hn0, hlt0, midAt⟩
  have replyReset : replyRow.reset = .None := rows.live_no_reset at_ row slot hlive
  have entriesA : entries inc2.log = entries inc.log ++ [.received x m, .sent txA more] := by
    show entries (TcpLayerTopRecoverable.extendLast { inc with own := inc.own ++ [.entry (.received x m)] }
      (.entry (.sent txA more))).log = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry]
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) ++ [.sent txA more] = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]; simp; rfl
  obtain ⟨relB, atB, -, csB, readsB, rowsB, nbB, dueB, csB_other, onTimeB⟩ := close_rel_of_records
    (adv := false) (fresh := false) (expired := false) (cause := .abort) (r := .aborted)
    (crRow := .Aborted) (row1 := resetRow replyRow cm)
    relA readsA rowsA notBeforeA dueA rfl midSlot mutMid fourTuple rfl rfl rfl rfl rfl
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl rfl rfl rfl rfl rfl (Bool.or_false _).symm
    (by intro same; cases same) (fun _ same => by cases same)
    (fun cs0 hold0 cs' l' => reset_slot_inv hold0 fourTuple replyReset
      (fun same => by simp at same) (fun same => (Bool.or_eq_false_iff.1 same).1) sound deferred)
    (by
      intro inc' net' _ lastInc rmi netInc traceInc timesInc
      have lastEq : csA (slotRecordId at_ replyRow) = init ++ [inc2] := ite_eq_left rfl
      rw [lastEq] at lastInc
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at lastInc
      subst lastInc
      have netEq : net' = specNet := by
        have samePair : HostForm.network inc2.pair = some specNet := pairNetwork
        rw [samePair] at netInc; exact (Option.some.inj netInc).symm
      subst netEq
      have stateSync := rmi.state_sync fourTuple
      have twA := stateSync.1; have laA := stateSync.2.2.1
      have replyState : replyRow.state = .SynSent := state
      rw [replyState] at twA laA
      have phaseReply : phase inc2.agreed inc2.proto = .synSent := phase_synSent_of_row rmi state sent
      rw [entriesA] at traceInc timesInc
      have shape : entries inc2.log ++ TcpLayerTopTimersTickCloseRel.closeEntries nativeClock.val false false false .abort .aborted =
          entries inc.log ++ [.received x m, .sent txA more, .wire (.closed nativeClock.val .abort),
            .report nativeClock.val .aborted] := by
        rw [entriesA]; simp [TcpLayerTopTimersTickCloseRel.closeEntries]
      rw [shape]
      have noPend : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (entries inc.log ++ [.received x m, .sent txA more]) inc.start.isReopened := by
        rw [← entriesA]; exact noPending
      obtain ⟨t1, t2, -, -, -, t6, t7⟩ := TcpLayerTopHandshakeSynSentZeroMssTrace.noRoomAbort_close_trace
        (tcpLocalConfigOf config.receive_bytes) key specNet 0 tcpEndpointConfig inc.agreed (entries inc.log)
        inc.start.isReopened x m txA more nativeClock.val traceInc noPend timesInc abort
        (by rw [← entriesA]; exact rmi.not_ended) (by rw [← entriesA]; exact rmi.not_awaiting_rst)
        (by rw [← entriesA]; exact phaseReply) (by rw [← entriesA]; exact laA)
        (by rw [← entriesA]; exact twA)
      exact ⟨t1, t2, t6, t7⟩)
  obtain ⟨finCount, finRows⟩ := laws.rows.2.1 sMid.rows at_ _ backMid mutMid (resetRow replyRow cm)
  have obs : TcpLayerTopDataGeneralDefs.TcpObsEq mem after
      (TcpLayerTopTimersTickTake.raiseFlags (resetRow replyRow cm)
        { sMid with rows := backMid (some (resetRow replyRow cm)) }) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [frame]; rfl
    · show _ = mem.fictionet_corelayerRowsSelf_RowsConnInst.count (backMid (some (resetRow replyRow cm)))
      rw [afterRows, finCount, midCnt, count]
    · intro j
      show _ = mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backMid (some (resetRow replyRow cm))) j
      rw [afterRows, finRows]
      by_cases same : j = at_
      · rw [ite_eq_left same, same, atRow]
      · rw [ite_eq_right same, midOther j same, other j same]
  obtain ⟨related, rowsFinalInv, nbFinalInv, dueFinalInv⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records obs relB readsB rowsB nbB dueB
  rw [callTime] at related readsB rowsFinalInv nbFinalInv dueFinalInv atB onTimeB
  let es := evA :: (TcpLayerTopTimersTickCloseRel.closeEntries t false false false .abort .aborted).map
    (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ replyRow) (endsToPair replyRow.ends))
  have csB_other_base : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog (l ++ prelude)) → csB n = cs n := by
    intro n hn _
    exact (csB_other n hn).trans (ite_eq_right hn)
  refine ⟨at_, after, es, take,
    by simpa only [es, List.append_assoc, List.singleton_append] using related,
    ?_, ?_,
    csB,
    by simpa only [es, List.append_assoc, List.singleton_append] using readsB,
    by simpa only [es, List.append_assoc, List.singleton_append] using rowsFinalInv,
    by simpa only [es, List.append_assoc, List.singleton_append] using nbFinalInv,
    by simpa only [es, List.append_assoc, List.singleton_append] using dueFinalInv,
    fun holdBase => recordsInv_of_closed_or_listen holdBase rows (by rw [afterRows]; exact count)
      (fun j ne => by rw [afterRows]; exact other j ne) csB_other_base slot
      (by rw [afterRows]; exact atRow) (Or.inl rfl)⟩
  · intro e member te recorded
    rcases List.mem_cons.mp member with rfl | inner
    · exact atA _ (List.mem_singleton_self _) te recorded
    · exact atB e inner te recorded
  · intro recoverable
    have both := onTimeB (onTimeA recoverable)
    simpa only [es, List.append_assoc, List.singleton_append] using both

theorem arrive_synSent_zeroMss_synAck_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroSynAckGuard laws s row decoded) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    (arrive_synSent_zeroMss_synAck_taken_plus H target state sent quiet controls)

/-! ### Peer-`<SYN>` process arms (crossing `<SYN>` and valid `<SYN,ACK>`) over `TcpTopInvPlus` -/

/-- Minimal typed inner `RowRecords` residual for the peer-`<SYN>` processing arms
(bare `<SYN,ACK>`, and textual `<SYN,ACK>`):
- Simultaneous-open crossing `<SYN>` (`SYN-SENT` -> `SYN-RECEIVED`) is completely
  discharged in `arrive_synSent_crossing_taken_plus` / `arrive_synSent_crossing_plus`
  with zero residual (via `TcpLayerTopHandshakeSynSentEstPreLog.synSent_recover_iss`,
  `TcpLayerTopHandshakeSynSentCrossingCompose.selected_crossing_recovery`,
  `TcpLayerTopHandshakeSynSentCrossingCompose.selected_crossing_row_reads`,
  plus `RowPathCong`, `RowSackCong`, `SavedEst`, and slot writeback).
- For bare `<SYN,ACK>` (`SYN-SENT` -> `ESTABLISHED`), the host step, `SavedEst`,
  `RowPathCong`, and `RowSackCong` are discharged in `arrive_synSent_synAck_bare_taken_plus`;
  `SynAckReactOk` is `TcpLayerTopHandshakeSynSentEstReact.synAckReactOk`; only
  `RowRecovery ∧ RowReads` across `synAckInc` is left in `bareRec`.
- Textual `<SYN,ACK>` (`Textual sg = true`) is kept as `textTaken` (producing
  `TakenArriveOblPlus`, which immediately yields `ArriveOblPlus` too). -/
structure SynSentProcessPlusResidual (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  bareRec :
    ∀ {row after : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
      {rtt : Option Nat} {cg : CongestionVars}
      {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
      {v : U64} {n' : U64},
      row.state = .SynSent → row.send.iss.val < row.send.max.val → row.now.val ≤ n'.val →
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n' }
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes row.agreed.receive_shift = ok (.None, after) →
      after.state = .Established →
      arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n', owes := true }
        decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v →
      v ≠ 0#u64 →
      RowRecords (runsLaw laws) row inc →
      RowRecovery after (TcpLayerTopHandshakeSynSentEstKept.synAckInc inc a' x m rtt cg none) ∧
        RowReads after (TcpLayerTopHandshakeSynSentEstKept.synAckInc inc a' x m rtt cg none)
  textTaken :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
      TcpTopInvPlus mem laws config key s l h →
      TargetsRow mem s b at_ row hasFin →
      row.state = .SynSent → row.send.iss.val < row.send.max.val →
      ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) →
      (∀ {proto dg src dst net bytes decoded},
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        SynSentSynAckTextGuard mem row decoded bytes) →
      TakenArriveOblPlus mem laws config key s l h now b

private theorem send_mss_for_le_path_sub {c : conn.Conn Bf Rn} {mss : Option U16} {stamps : Bool}
    {v : U64}
    (h : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c mss stamps = ok v)
    (hpos : v ≠ 0#u64) :
    v.val + (if stamps && TcpLayerUser.connSynTimestampOffer c then 12 else 0) ≤
      c.send_cold.path_mss.val := by
  unfold arrive.Conn.send_mss_for at h
  obtain ⟨⟨n, v6⟩, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨peer, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨offered, hoff, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨options, hopt, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨own, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨i1, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := TcpLayerArrive.bind_ok_inv h
  have hoff_eq : offered = TcpLayerUser.connSynTimestampOffer c := by
    unfold conn.Conn.syn_timestamp_offer at hoff
    dsimp only at hoff
    unfold TcpLayerUser.connSynTimestampOffer
    cases hco : c.incarnation.send_cold.active_ts_offer <;> rw [hco] at hoff <;> exact (ok_inj hoff).symm
  have hopt_val : options.val = if stamps && TcpLayerUser.connSynTimestampOffer c then 12 else 0 := by
    rw [hoff_eq] at hopt
    cases hst : stamps <;> cases hco : TcpLayerUser.connSynTimestampOffer c <;>
      simp [hst, hco, arrive.TIMESTAMPS_LEN] at hopt ⊢ <;> rw [← hopt] <;> rfl
  have hi2_le : i2.val ≤ c.send_cold.path_mss.val := by
    unfold seq.min64 at hi2
    split at hi2
    · have hlt : i1.val < c.send_cold.path_mss.val := ‹_›
      rw [← ok_inj hi2]; omega
    · rw [← ok_inj hi2]
  unfold seq.sub0 at h
  have hv : v = core.num.U64.saturating_sub i2 options := (ok_inj h).symm
  have hv_pos : 0 < v.val := by
    rcases Nat.eq_zero_or_pos v.val with hz | hp
    · exact False.elim (hpos (UScalar.eq_of_val_eq hz))
    · exact hp
  have hv_val : v.val = i2.val - options.val := by
    rw [hv]
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
    have hi2b := i2.hBounds
    simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits] at *
    omega
  omega

/-- Quiet `SYN-SENT` simultaneous-open `<SYN>` (`SYN-SENT` -> `SYN-RECEIVED`),
as `TakenArriveOblPlus`, completely discharging host step, `RowRecovery`, `RowReads`,
`SavedEst`, `RowPathCong`, and `RowSackCong` with zero residual. -/
theorem arrive_synSent_crossing_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentCrossingGuard mem row decoded) :
    TakenArriveOblPlus mem laws config key s l h now b := by
  refine arrive_selected_of_general_step_unicast_taken_plus H target ?_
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
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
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
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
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
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, unaNext, nextMax, maxLimit, _, _, _, _, shiftBound, _⟩ := bound
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have shiftWanted := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.2.1
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due0, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due0
    rw [callTime] at dueTime; exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by rw [state]; exact conn.State.noConfusion)).2
    rw [twFar] at flag; cases flag
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [send_mss_for_frame, stampsEq, isSome_map]; exact room0
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.take_general_synSent_crossing mem laws base net bytes sy
      ce effective decode segment notIgnored nativeFind slot state sent clockAtMax oldClock
      quietAtClock far unaLimit noAck noRst synSet room positive shiftBound
  obtain ⟨after', arrival', stateAfter, genAfter, endsAfter, _, nowAfter, _, _, _, reportsAfter, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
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
      positive shiftBound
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
  have agreeKeep : c2.send_cold = c1.send_cold ∧ c2.sacked = c1.sacked ∧ c2.reopen = c1.reopen ∧
      c2.congestion.mss = v := by
    have hsmss0 := (TcpLayerTier1.agree_parts _ _ _ _ _ _ _ _ _ _ _ hagree).1
    have hsmss_eq : c2.incarnation.agreed.send_mss = v := by
      have hcongr : ∀ (c0 : conn.Conn Bf Rn),
          c0.incarnation.send_cold = row.incarnation.send_cold →
          c0.incarnation.ends.network = row.incarnation.ends.network →
          c0.settings = row.settings →
          arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c0 decoded.options.mss sg.stamps.isSome =
          arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { row with now := nativeClock, owes := true }
            decoded.options.mss (core.option.Option.is_some sg.stamps) := by
        intro c0 hsc hnet0 hset0
        unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss conn.Conn.syn_timestamp_offer
        dsimp only
        rw [hsc, hnet0, hset0]
        cases sg.stamps <;> rfl
      exact ok_inj (((hcongr _ heardParts.1 heardParts.2.2.2.2.1 heardParts.2.2.2.2.2).symm.trans
        hsmss0).symm.trans room)
    have hagree' := hagree
    unfold arrive.Conn.agree at hagree'
    obtain ⟨ours, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨⟨i, i1, s0⟩, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    simp only [uncurry_apply_pair] at hagree'
    obtain ⟨b0, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    simp only [uncurry_apply_pair] at hagree'
    obtain ⟨b1, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨s2, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨i3, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨b3, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨repair, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨⟨s3, b4⟩, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    simp only [uncurry_apply_pair] at hagree'
    obtain ⟨b5, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨cgn, hcgn, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨cg1, hcg1, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    rw [hmask] at hagree'
    obtain rfl := ok_inj hagree'
    have hcgn_mss : cgn.mss = i3 := by
      unfold congestion.Congestion.opened at hcgn
      obtain ⟨out, hout, hcgn⟩ := TcpLayerArrive.bind_ok_inv hcgn
      unfold congestion.Congestion.new at hout
      obtain ⟨_, -, hout⟩ := TcpLayerArrive.bind_ok_inv hout
      obtain ⟨_, -, hout⟩ := TcpLayerArrive.bind_ok_inv hout
      rw [← ok_inj hcgn, ← ok_inj hout]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have hcg1_mss : cg1.mss = i3 := by
      split at hcg1 <;> rw [← ok_inj hcg1] <;> exact hcgn_mss
    exact hcg1_mss.trans hsmss_eq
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
  have eventsOld := traceOld.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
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
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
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
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      a' (entries inc.log) x := by simp [ChallengeArrivalOk, x, crossingRx]
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]; rfl
  have receive : RecvOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    TcpLayerTopHandshakeSynSentCrossingRecv.recvOk_crossingSyn net' _ a' inc.proto x noProc noPeer
      ((TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' inc.agreed noProc).trans phaseEq)
      rfl rfl rfl rfl rfl rfl rfl rfl specSynOn specRstOff specAckOff received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro _; have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t; rw [← callTime, clockAtMax]; exact Nat.le_trans before (Nat.le_max_right _ _)
  have readsAfter := crossing_hostReads (m := m) a' reads matched.in_names list pairNetwork
    hostTimes noPeer (Or.inl phaseEq) matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call matched.no_pending_obl flightBound rfl rfl
    (by show spec.isInitialSyn = true; simp [Segment.isInitialSyn, specSynOn, specAckOff])
    rfl ports dispatch challenge agreedOk receive
  have rowClauses := TcpLayerTopHandshakeSynSentPlusJoin.crossingRowOk_of_records
    (x := x) (m := m) baseRel reads rows notBefore due baseRecords slot state sent list matched
    (by rw [clockAtMax]; exact Nat.le_max_right _ _) oldClock callTime.symm quietAtClock decode
    segment received header optionsRep rfl rfl ports arrival
    (controls hb addresses netRead datagram decode) reverseNetwork pairNetwork agreedOk receive count atRow other
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have hreopen_after : after.reopen = row.reopen := by
    rw [afterShape]; exact agreeKeep.2.2.1.trans heardParts.2.2.1
  have hreopen_false : row.reopen.from_tw = false := by
    cases hftw : row.reopen.from_tw
    · rfl
    · exfalso
      have hsr := (rows.reopen_saved_sync at_ row inc
        ⟨slot, by rw [state]; exact conn.State.noConfusion, last, matched⟩ hftw).1
      rw [state] at hsr; cases hsr
  have hkept : ReopenKept row after := fun _ hftw => by
    rw [hreopen_after, hreopen_false] at hftw; cases hftw
  have hpath_after : after.send_cold.path_mss = row.send_cold.path_mss := by
    rw [afterShape]; exact congrArg (·.path_mss) (agreeKeep.1.trans heardParts.1)
  have hcmss_after : after.congestion.mss = v := by
    rw [afterShape]; exact agreeKeep.2.2.2
  have hsacked_after : after.sacked = row.sacked := by
    rw [afterShape]; exact agreeKeep.2.1.trans heardParts.2.1
  have hrecStep : RowRecords (runsLaw laws) row inc →
      RowRecords (runsLaw laws) after (crossingInc inc a' x m) := by
    intro oldRec
    have hrecoverIss : row.congestion.recover = row.send.iss :=
      TcpLayerTopHandshakeSynSentEstPreLog.synSent_recover_iss
        matched oldRec.1 state sent maxBound una noProc traceOld
    have hR1 : RowRecovery after (crossingInc inc a' x m) :=
      TcpLayerTopHandshakeSynSentCrossingCompose.selected_crossing_recovery (a := a') (more := m)
        matched state sent maxBound una oldRec.1 (oldRec.2.1.syn_sent state).stamps_off
        hrecoverIss noProc rfl specAckOff
        (by show spec.isInitialSyn = true; simp [Segment.isInitialSyn, specSynOn, specAckOff])
        noAck noRst synSet room positive shiftBound arrival (by rw [afterShape])
    have hfin0 : ourFinSeq inc.proto = none :=
      TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none
        matched state sent maxBound una traceOld
    have hR2 : RowReads after (crossingInc inc a' x m) :=
      TcpLayerTopHandshakeSynSentCrossingCompose.selected_crossing_row_reads (a := a') (more := m)
        matched state sent oldRec.2.1 maxEq hreopen_false noProc hfin0
        (fun o member => ourSyns_initial_of_noProc _ _ _ _ eventsOld noProc o member)
        oldClock decode segment header rfl noAck noRst synSet room positive shiftBound arrival
    refine ⟨hR1, hR2, ?_, ?_⟩
    · refine oldRec.2.2.1.of_mss (fun _ _ => ⟨fourTuple, by rw [state]; exact conn.State.noConfusion⟩)
        (congrArg (·.network) endsAfter) hpath_after ?_ (fun cfg => by
          rw [crossingInc_proto]; exact pathLimit_append_quiet cfg inc.proto [.received x]
            (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩))
      intro _ _ _
      have hle_p : v.val + (if core.option.Option.is_some sg.stamps &&
          TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true } then 12 else 0) ≤
          row.send_cold.path_mss.val := send_mss_for_le_path_sub room positive
      rw [hpath_after, hcmss_after]
      have hopt_le : rowOptions after ≤ (if core.option.Option.is_some sg.stamps &&
          TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true } then 12 else 0) := by
        unfold rowOptions
        rw [stampsAfter]
        cases hstA : c2.agreed.stamps
        · simp
        · have hts_on : (core.option.Option.is_some sg.stamps &&
              TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true }) = true := by
            by_cases hoff : TcpLayerUser.connSynTimestampOffer row = true
            · cases hsg : decoded.options.timestamps with
              | none =>
                have := (tsParts.2 (heardParts.2.2.2.1.trans hoff)).1 (by rw [hsg]; rfl)
                rw [this] at hstA; cases hstA
              | some ts0 =>
                have : core.option.Option.is_some sg.stamps = true := by rw [stampsEq, hsg]; rfl
                change (core.option.Option.is_some sg.stamps && TcpLayerUser.connSynTimestampOffer row) = true
                rw [this, hoff]; rfl
            · have := (tsParts.1 (heardParts.2.2.2.1.trans (Bool.eq_false_iff.mpr hoff))).1
              rw [this] at hstA; cases hstA
          rw [hts_on]; decide
      omega
    · exact oldRec.2.2.2.of_append (fun _ => fourTuple) (by rw [hsacked_after])
        (crossingInc_entries inc a' x m) (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
  obtain ⟨related, atTime, onTime, recStep⟩ :=
    synSent_crossing_step_records (s' := afterHost) (x := x) (m := m)
      baseRel reads rows notBefore due slot state list matched rfl specSynOn
      clock.symm reading readsAfter clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other
      atRow genAfter endsAfter stateAfter (by rw [nowAfter]) deferredAfter
      reportsAfter adviceAfter rowClauses hrecStep hkept
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, recStep⟩

theorem arrive_synSent_crossing_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentCrossingGuard mem row decoded) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    (arrive_synSent_crossing_taken_plus H target state sent quiet controls)

private theorem wire_bit_loc (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerArrive.has_bit f b k hb).symm.trans
    (TcpLayerTopCloseArriveSpec.arrive_has_spec f b))

/-- Quiet `SYN-SENT` bare `<SYN,ACK>` (`SYN-SENT` -> `ESTABLISHED`),
as `TakenArriveOblPlus`, discharging host step, `SavedEst`, `RowPathCong`, and `RowSackCong`. -/
theorem arrive_synSent_synAck_bare_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem row decoded bytes)
    (res : SynSentProcessPlusResidual mem laws config key) :
    TakenArriveOblPlus mem laws config key s l h now b := by
  refine arrive_selected_of_general_step_unicast_taken_plus H target ?_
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
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
  have wireUrg : spec.header.flags.urg = ((sg.flags &&& arrive.URG) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_urg sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.URG))
  have wireFin : spec.header.flags.fin = ((sg.flags &&& arrive.FIN) != 0#u8) := by
    rw [flagSpec]; exact ok_inj ((TcpLayerArrive.has_fin sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.FIN))
  have wireEce : spec.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [flagSpec]; exact wire_bit_loc sg.flags arrive.ECE 6 (by simp [arrive.ECE])
  have wireCwr : spec.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [flagSpec]; exact wire_bit_loc sg.flags arrive.CWR 7 (by simp [arrive.CWR])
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
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by rw [clockAtMax, baseRel.clock_inv.clock_eq]; exact clock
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
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, unaNext, nextMax, maxLimit, _, _, _, _, shiftBound, _, _, _, _, _, _,
    rttValid, rttBounded, _⟩ := bound
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  obtain ⟨rfin0, rbuf0, maxBound, shiftWanted, early0⟩ := (rows.pre_sync_clean at_ row slot).2.2 state
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due0, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due0
    rw [callTime] at dueTime; exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only at_ row slot (by rw [state]; exact conn.State.noConfusion)).2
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
  have good : ((ack <= row.send.iss) || (ack > row.send.max)) = false :=
    goodAll ack (by rw [← ackBits]; exact lifted)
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
      oldClock quietAtClock far unaLimit ackSet lifted good accepts noRst synSet room positive
      shiftBound rttValid rttBounded (rows.slot_wf at_ row slot).1.2.1 bare
  have hwf := (rows.slot_wf at_ row slot).1
  obtain ⟨fx, sackCong⟩ := synSentFactsOk_of_records baseRel reads rows baseRecords slot state sent list matched
  have fxc : SynSentFacts c inc :=
    { ack_far := fx.ack_far, unacked_zero := fx.unacked_zero, urgent_clear := fx.urgent_clear,
      no_owed := fx.no_owed, ts_bytes_small := fx.ts_bytes_small,
      ts_bytes_at_le := fx.ts_bytes_at_le.trans oldClock, prev_loss_zero := fx.prev_loss_zero,
      ece_clear := fx.ece_clear, hold_clear := fx.hold_clear, early_far := fx.early_far,
      recovery :=
        { newreno_sync := fx.recovery.newreno_sync, limited_sync := fx.recovery.limited_sync,
          retrans_origin_sync := fx.recovery.retrans_origin_sync, rto_sync := fx.recovery.rto_sync,
          handoff_sync := fx.recovery.handoff_sync,
          syn_resent_timeout := fx.recovery.syn_resent_timeout,
          karn_before := fx.recovery.karn_before, rto_est_sync := fx.recovery.rto_est_sync,
          last_send_sync := fx.recovery.last_send_sync, karn_after := fx.recovery.karn_after,
          deferred_origin := fx.recovery.deferred_origin,
          una_since_far := fx.recovery.una_since_far },
      bytes_zero := fx.bytes_zero, contains := fx.contains, stamps_off := fx.stamps_off }
  have matchedC := TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock
  have noPeer := peerSyn_none_of_synSent state matched
  have phaseEq := phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨netPair, netPairEq, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  let net' := netSwap (TcpSegmentRfc.netOf net)
  have netEq : netPair = net' := Option.some.inj (netPairEq.symm.trans pairNetwork)
  subst netEq
  have eventsOld := traceOld.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have noProc := TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have hfin0 := TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none matched state sent
    maxBound una traceOld
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProc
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
      fx.early_far hwf rttValid rttBounded ackSet lifted good accepts noRst synSet roomAll shiftBound
      hlt hfit arrival bare
  have hsmss_eq : smss = v := by
    have hsm := hf.send_mss
    have hsm' : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
        decoded.options.mss (core.option.Option.is_some sg.stamps) = ok smss := by
      have : core.option.Option.is_some sg.stamps = sg.stamps.isSome := by cases sg.stamps <;> rfl
      rw [this]; exact hsm
    rw [room] at hsm'; exact (ok_inj hsm').symm
  have hwfC := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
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
      first | exact False.elim hrev | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]; rfl)
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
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
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      a' (entries inc.log) x := by simp [ChallengeArrivalOk, x, withSample, crossingRx]
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t; rw [← callTime, clockAtMax]; exact Nat.le_trans before (Nat.le_max_right _ _)
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matched.in_names inc incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matched.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have hloc : m.localAddress = net'.localAddress := by
    refine ports.2.2.trans ?_
    have hp := pairNetwork
    unfold HostForm.network at hp
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hp <;> dsimp only [net'] <;> rw [← hp] <;> rfl
  have hcap : ∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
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
  have offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net' x.seg.header.dstPort x.seg.header.srcPort % 4294967296 := offset0
  have rttm : RttmOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    synAck_rttmOk (c := c) (a := a') (p := inc.proto) (x := x) (seg := sg) config.receive_bytes
      key net' rfl htv offset callTime.symm rfl specAckOn
      specRstOff (fun hon => htsOk.trans hon) hadv htsHead htsv
  have receive : RecvOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    recvOk_synAck_rttm net' _ a' inc.proto x noProc
      (by rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' (p := inc.proto) noProc]
          exact phaseEq)
      (by rw [← hsndA, hs.iss, hs.una]) (by rw [← hsndA, hs.nxt, hs.una])
      (by rw [← hsndA]; exact hak) rfl rfl rfl rfl rttm rfl rfl rfl specSynOn specRstOff
      specAckOn received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  obtain ⟨rtt, hobs, hrttSome, hrttNone, hcgSmss⟩ :=
    synAckReactOk (m := m) (a' := a') (x := x)
      (rowRecords_of_bump nativeClock oldClock ((baseRecords at_ row slot).last inc last))
      matchedC state sent maxBound una fxc noProc traceOld pairNetwork
      (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel baseRel reads list matched) ackSet lifted
      good hf rttValid rttBounded hdata rfl rfl specAckOn specSynOn rfl hackw
      callTime.symm htsHead htv rfl htsOk entryTimes offset hports
  let cg := congOf after
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf (by omega)
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl)) ⟨rfl, rfl⟩
  have hurgNone : rxUrgentOffset a' inc.proto x = none := by
    unfold rxUrgentOffset rxUrgent
    rw [show x.seg.header.flags.urg = false from specUrgOff]; rfl
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg none traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone (fun n hn => by cases hn)
    (fun _ _ uOff hu => by change rxUrgentOffset a' inc.proto x = some uOff at hu; rw [hurgNone] at hu; cases hu)
  obtain ⟨htr', -⟩ :=
    TcpLayerTopHandshakeSynSentAgreed.endpointTraceUntimed_agreed_of_peerSyn_none
      (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
      inc.start.isReopened traceOld matched.no_pending_obl noPeer
  have validNew : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net' 0 a'
      (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx (tcpLocalConfigOf config.receive_bytes)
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
    fxc.ts_bytes_small fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal hle hedge hnext hfinR hkf heq
    ⟨rfl, rfl, rfl⟩ hobs noProc fx.bytes_zero hsa0 hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn htaken hlen rfl rfl callTime.symm hws htsv hlas hseqw hackw hwin
    hflags
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte, core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  obtain ⟨-, -, matchedAfter⟩ :=
    TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc (es := es) matchedC state
      sent maxBound una early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded ackSet lifted good
      accepts noRst synSet roomAll shiftBound hlt hfit arrival bare noProc phaseEq hfin0 hrs rfl
      specAckOn specUrgOff htaken hlen hackw specSeq hw specWindow.symm validNew hest fx.ack_far
      fx.unacked_zero fx.urgent_clear fx.no_owed hten
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have traceAll : ∀ n, network inc.pair = some n →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key n 0 tcpEndpointConfig a'
        (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg none)
        inc.start.isReopened :=
    fun n hn => by rw [pairNetwork] at hn; obtain rfl := Option.some.inj hn; exact traceNew
  have rowClauses := TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far oldClock ackSet lifted good
    accepts noRst synSet roomAll rfl hlt hfit arrival bare hdata hobs noProc traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names; rw [list] at hrecs
    exact start_fresh_or_listen_of_noProc hrecs noProc
  have out := TcpLayerTopHandshakeSynSentEstOut.synAck_procOut (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    specSynOn ports dispatch traceAll clock.symm (fun hcr => matched.our_syns_ws hcr)
    hf.generation hf.ends (Or.inl hf.state)
    (by show after.now.val ≤ _; rw [clock, hf.now]; exact callTime.le)
    hf.cold_deferred hf.reports (by show after.incarnation.retrans.negative_advice_owed = _; rw [hf.retrans])
    rowClauses
  have repEq : afterHost.reports_owed = (base.reports_owed || row.reports.pending || after.reports.pending) := by
    show (after.reports.pending || (row.reports.pending || base.reports_owed)) = _
    cases after.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
  have advEq : afterHost.advice_owed = base.advice_owed := by
    show (row.retrans.negative_advice_owed || base.advice_owed) = _
    cases hadv : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound hadv at_ row slot]; rfl
    · simp
  have hkept : ReopenKept row after :=
    ReopenKept.of_not_synReceived (by show after.incarnation.state ≠ .SynReceived; rw [hf.state]; exact conn.State.noConfusion)
  have hcgN_mss : cgN.mss = smss := by
    have hop := hf.opened
    unfold congestion.Congestion.opened at hop
    obtain ⟨out0, hout0, hop⟩ := TcpLayerArrive.bind_ok_inv hop
    unfold congestion.Congestion.new at hout0
    obtain ⟨_, -, hout0⟩ := TcpLayerArrive.bind_ok_inv hout0
    obtain ⟨_, -, hout0⟩ := TcpLayerArrive.bind_ok_inv hout0
    rw [← ok_inj hop, ← ok_inj hout0]
  have hcmss_after : after.congestion.mss = v := by
    show after.incarnation.congestion.mss = v
    rw [hf.congestion]
    cases c.incarnation.congestion.recovery <;> exact hcgN_mss.trans hsmss_eq
  have hpath_after : after.send_cold.path_mss = row.send_cold.path_mss :=
    congrArg (·.path_mss) hf.send_cold
  have hrecStep : RowRecords (runsLaw laws) row inc →
      RowRecords (runsLaw laws) after
        (TcpLayerTopHandshakeSynSentEstKept.synAckInc inc a' x m rtt cg none) := by
    intro oldRec
    obtain ⟨hR1, hR2⟩ := res.bareRec state sent oldClock arrival hf.state room positive oldRec
    refine ⟨hR1, hR2, ?_, ?_⟩
    · refine oldRec.2.2.1.of_mss (fun _ _ => ⟨fourTuple, by rw [state]; exact conn.State.noConfusion⟩)
        (congrArg (·.network) hf.ends) hpath_after ?_ (fun cfg => by
          rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto]
          exact pathLimit_append_quiet cfg inc.proto [.received x]
            (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩))
      intro _ _ _
      have hle_p : v.val + (if core.option.Option.is_some sg.stamps &&
          TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true } then 12 else 0) ≤
          row.send_cold.path_mss.val := send_mss_for_le_path_sub room positive
      rw [hpath_after, hcmss_after]
      have hopt_le : rowOptions after ≤ (if core.option.Option.is_some sg.stamps &&
          TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true } then 12 else 0) := by
        unfold rowOptions
        have hstA : after.agreed.stamps =
            if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c sg then .On else .Off := by
          show after.incarnation.agreed.stamps = _
          rw [hf.agreed]
          unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
          repeat' split
          all_goals rfl
        rw [hstA]
        have chosen : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c sg =
            (core.option.Option.is_some sg.stamps &&
              TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true }) := by
          change (TcpLayerUser.connSynTimestampOffer c && sg.stamps.isSome) =
            (sg.stamps.isSome && TcpLayerUser.connSynTimestampOffer c)
          exact Bool.and_comm _ _
        rw [chosen]
        by_cases selected : (core.option.Option.is_some sg.stamps &&
            TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true }) = true
        · simp only [selected, ↓reduceIte, Nat.le_refl]
        · simp only [selected, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
      omega
    · exact oldRec.2.2.2.of_append (fun _ => fourTuple) (by rw [hf.sacked])
        TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries
        (fun e he _ => by
          unfold TcpLayerTopHandshakeEstRxTrace.estBurst at he
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
          rcases he with (rfl | h1) | rfl
          · exact nofun
          · cases rtt <;> simp at h1; subst h1; exact nofun
          · exact nofun)
  obtain ⟨related, atTime, onTime, recStep⟩ :=
    arrive_process_step_records_of_out (b := b) (now := effective) baseRel
      reads rows notBefore due slot fourTuple list matched reading out clockAtMax rfl rfl rfl rfl rfl
      repEq advEq rfl rfl count other atRow hrecStep hkept
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, recStep⟩

theorem arrive_synSent_synAck_bare_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem row decoded bytes)
    (res : SynSentProcessPlusResidual mem laws config key) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    (arrive_synSent_synAck_bare_taken_plus H target state sent quiet controls res)

private theorem same_decoded_loc {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (P : Slice U8 → fictionet_proto_tcp.segment.Decoded → Prop) (holds : P bytes decoded) :
    ∀ {proto' : U8} {dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
      {src' dst' : fictionet_core.addresses.Address} {net' : fictionet_proto_tcp.segment.Network}
      {bytes' : Slice U8} {decoded' : fictionet_proto_tcp.segment.Decoded},
      ((.Upward (.Transport proto dg) : Bl)) = .Upward (.Transport proto' dg') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
      network_of src' dst' = ok (some net') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
      fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
      P bytes' decoded' := by
  intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
  have sameDg : dg' = dg := by cases transport; rfl
  subst dg'
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [datagram] at datagram'; obtain rfl := ok_inj datagram'
  rw [decode] at decode'
  have sameDec : decoded = decoded' := by cases ok_inj decode'; rfl
  subst decoded'; exact holds

/-- Full quiet `SYN-SENT` peer-`<SYN>` process dispatcher over `TakenArriveOblPlus`
whenever the reset ring has room (`s.owed_len.val < cap`). -/
theorem arrive_synSent_process_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (res : SynSentProcessPlusResidual mem laws config key)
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
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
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
    · exact arrive_synSent_zeroMss_synAck_taken_plus H target state sent quiet
        (controls (fun _ d => SynSentZeroSynAckGuard laws s row d)
          ⟨ackSet, noRst, synSet, acceptable ackSet, mssRead, room⟩)
    · exact arrive_synSent_zeroMss_bare_taken_plus H target state sent quiet
        (controls (fun _ d => SynSentZeroBareGuard laws s row d)
          ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, mssRead, room⟩)
  · by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
      obtain ⟨sg, segRun, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
      by_cases text : TcpLayerTopHandshakeSynSentEstText.Textual sg = true
      · exact res.textTaken H target state sent quiet
          (controls (fun bs d => SynSentSynAckTextGuard mem row d bs)
            ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
              fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact text⟩)
      · exact arrive_synSent_synAck_bare_taken_plus H target state sent quiet
          (controls (fun bs d => SynSentSynAckBareGuard mem row d bs)
            ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
              fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact Bool.eq_false_iff.mpr text⟩) res
    · exact arrive_synSent_crossing_taken_plus H target state sent quiet
        (controls (fun _ d => SynSentCrossingGuard mem row d)
          ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, v, mssRead, zero⟩)

/-- Full quiet `SYN-SENT` peer-`<SYN>` process dispatcher over `ArriveOblPlus`
(covering both room and full reset ring). -/
theorem arrive_synSent_process_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (res : SynSentProcessPlusResidual mem laws config key)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
  · exact arriveOblPlus_of_takenArriveOblPlus
      (arrive_synSent_process_taken_plus H res room addresses network datagram decode syns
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
        · exact arriveOblPlus_of_takenArriveOblPlus (res.textTaken H target state sent quiet
            (controls (fun bs d => SynSentSynAckTextGuard mem row d bs)
              ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
                fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact text⟩))
        · exact arrive_synSent_synAck_bare_plus H target state sent quiet
            (controls (fun bs d => SynSentSynAckBareGuard mem row d bs)
              ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩,
                fun sg' hsg' => by rw [ok_inj (hsg'.symm.trans segRun)]; exact Bool.eq_false_iff.mpr text⟩) res
      · exact arrive_synSent_crossing_plus H target state sent quiet
          (controls (fun _ d => SynSentCrossingGuard mem row d)
            ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, v, mssRead, zero⟩)

/-! ## Section 4: Due-timer `SYN-SENT` arrival over `ArriveOblPlus` -/

private theorem finish_after_tick_plus {s final : Tcp M Bf Rn Rw Ow}
    {l events suffix : List (CallsEv Msg)} {h : List LayerEv} (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, final))
    (related : TcpTopInvPlus mem laws config key final (l ++ events ++ suffix) (h ++ [.below b]))
    (atTime : (tcpHostForm config.receive_bytes key).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    ⟨final, events ++ suffix, arrived, by simpa only [← List.append_assoc] using related,
      by
        rw [← clockBefore]
        intro ev hev t0 ht0
        rcases List.mem_append.mp hev with h1 | h2
        · exact priorAt ev h1 t0 ht0
        · exact atTime ev h2 t0 ht0,
      by
        rw [← clockBefore]
        intro hrec; simpa only [List.append_assoc] using onTime (priorOnTime hrec)⟩

private theorem tcpTopInvPlus_of_offered {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {b : Bl}
    (H : TcpTopInvPlus mem laws config key s l h) :
    TcpTopInvPlus mem laws config key s l (h ++ [.offered b]) := by
  refine { H with kept := { H.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
  · simpa [tookBelow_append, tookBelow] using H.kept.below
  · simpa [tookAbove_append, tookAbove] using H.kept.above
  · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
      List.append_nil] using H.kept.up
  · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
      List.append_nil] using H.kept.down

/-- Lift `TakenArriveOblPlus` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveOblPlus` on `s` (at `now`, log `l`). -/
theorem arriveOblPlus_of_open_tick_taken
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveOblPlus mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel_after := hPlus_after.toRel
  obtain ⟨final_after, suffix, harr_after, hPlus_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp; cases hro : after.reports_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after; rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha; cases hao : after.advice_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after; rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hPlus_s := tcpTopInvPlus_of_rowsEquiv hobs_final hPlus_final
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  rw [hclkAfter] at hAt_suf hOT_suf
  exact finish_after_tick_plus now eff _ heff_clk hAt_tick hOT_tick harr_s hPlus_s hAt_suf hOT_suf

/-- Lift ANY `ArriveOblPlus` (taken or offered) on the open-ticked host `after` when
`0 < s.owed_len.val` back to `ArriveOblPlus` on `s`. -/
theorem arriveOblPlus_of_open_tick_owed_pos
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hss_s : row.state = .SynSent) (hsent_s : row.send.iss.val < row.send.max.val)
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hobl : ArriveOblPlus mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel_after := hPlus_after.toRel
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp; cases hro : after.reports_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after; rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha; cases hao : after.advice_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after; rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  rcases hbranch with ⟨suffix, hPlus_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, _, suffix, hPlus_off, hAt_off, hOT_off⟩
  · have hPlus_s' := tcpTopInvPlus_of_rowsEquiv hobs_final hPlus_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact finish_after_tick_plus now eff _ heff_clk hAt_tick hOT_tick harr_s
      (by simpa only [answer, List.append_nil] using hPlus_s') hAt_suf hOT_suf
  · have hctrl_s := synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss_s hsent_s haddr hnet
      hbytes hdec hseg hfind_s hnoRst
    have hPlus_s' := tcpTopInvPlus_of_rowsEquiv hobs_final hPlus_off
    rw [hclkAfter] at hAt_off hOT_off
    refine ⟨.Done, final_s0, harr_s, trivial, Or.inr ⟨rfl, hprep howed_pos, hctrl_s,
      events ++ suffix, by simpa only [← List.append_assoc] using hPlus_s', ?_, ?_⟩⟩
    · rw [← heff_clk]
      intro ev hev t0 ht0
      rcases List.mem_append.mp hev with h1 | h2
      · exact hAt_tick ev h1 t0 ht0
      · exact hAt_off ev h2 t0 ht0
    · rw [← heff_clk]
      intro hrec; simpa only [List.append_assoc] using hOT_off (hOT_tick hrec)

/-- After a due `SYN-SENT` tick closes `slot` (`outcome = .closed`), discharge every
second-lookup arm over `ArriveOblPlus`: the closed-port arms (full-queue untaken, room
non-RST, RST) here, and every redispatched-listener arm through
`TcpLayerTopRowsInvPlusArriveOpenData.finish_after_closing_tick_listener_plus`. -/
theorem finish_synSent_due_closed_plus
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hss : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val)
    (hnow_le : now.val ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key s0 cs0 (l ++ (if now > s.clock then [.clockTick now.val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel_after := hPlus_after.toRel
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have hAt' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by rw [← heff_clk]; exact hOT
  have finishUntaken (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
      (control : (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
      (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, after)) :
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    have pos : 0 < s.owed_len.val := by
      rw [show s.owed_len.val = ((owedLaw laws).view s.owed).length from
        (congrArg UScalar.val full).trans (Slice.len_val _)]
      exact hRel_s.clock_inv.owed_cap_pos
    exact ⟨.Done, after, arrived, trivial,
      Or.inr ⟨rfl, hprepare pos, control, events, tcpTopInvPlus_of_offered hPlus_after, hAt', hOT'⟩⟩
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after slot current true net
      decoded.fields.source_port decoded.fields.destination_port hslot_after with
      ⟨index, listener, listenerSlot, found⟩ | ⟨_, unmatched⟩
  · -- Redispatched listener at `index ≠ slot`.
    have hfour : HasFourTuple row.state := by rw [hss]; trivial
    obtain ⟨_, listening⟩ := synSent_next_listener hs0_rows hframe hslot_s0 hfour hslot_after
      hclosed listenerSlot hfind_s0 found
    exact TcpLayerTopRowsInvPlusArriveOpenData.finish_after_closing_tick_listener_plus now eff eff
      proto dg hRel_s hprepare (fun _ _ _ _ hm => hm.settings_reads.1) haddr hnet hbytes hsy hce
      hdec hseg hign_seg (by cases net <;> exact hunicast) hs0_clk hfind_s0 htick found
      listenerSlot listening sameOwed sameLen hafter_clk heff_clk hPlus_after hAt hOT
      (fun r final run => ⟨final, hpublic r final run, TcpLayerTopDataGeneralDefs.TcpObsEq.refl mem final⟩)
      (fun _ noRst => synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss hsent
        haddr hnet hbytes hdec hseg hfind_s noRst)
  · -- No match after tick: CLOSED port path (RST, full-ring offered, or room).
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untaken := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          mem laws s0 s0 after net bytes sy ce eff eff decoded seg slot present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick unmatched).1 full resetFlag
        have control := synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss hsent
          haddr hnet hbytes hdec hseg hfind_s resetFlag
        exact finishUntaken (fullBefore full) control (hpublic .Untaken after untaken)
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
            full (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same))
          omega
        have stepAfter : Tcp.step_clock mem after eff = ok (eff, after) := by
          unfold Tcp.step_clock; simp [hafter_clk]
        have hrestart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk stepAfter hdec hseg
          hign_seg hfind_s0 htick unmatched (Or.inl resetFlag)
        obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
          _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
          arrive_transport_setup mem proto dg h
        rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses'')
        rw [hnet] at network''; obtain rfl := Option.some.inj (ok_inj network'')
        rw [hbytes] at data''; obtain rfl := ok_inj data''
        obtain ⟨wireSegment, received, header, _⟩ :=
          TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
        have wire : Received (netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
          cases net <;> exact received
        have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
          unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
        obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
        obtain ⟨rawSeg, readSeg, gseq, gack, gfl, -, -, _, gtxt, -⟩ :=
          TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
        rw [hseg] at readSeg; obtain rfl := ok_inj readSeg
        have hseg_data_len : seg.text.val = wireSegment.data.length := by
          have hp := wire.2.2.2.2.2.2.1
          rw [hp, gtxt]
          unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
          have hph := congrArg TcpProtoSpec.Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
          dsimp only [TcpProtoSpec.parseHeader] at hph
          rw [List.length_drop, hph]; simp only [tcpOcts, List.length_map, Slice.length]
        have hseg_txt_lt : seg.text.val < 4294967296 := by
          have hmax := wire.2.1
          have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
            cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
          simp only [tcpOcts, List.length_map] at hmax
          rw [gtxt, Slice.length]; omega
        obtain ⟨ends, hends, hel, her, hen⟩ :=
          TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
        obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
          TcpLayerDispatch.reset_for_spec seg wireSegment (by rw [header, gseq]) (by rw [header, gfl])
            hseg_data_len hseg_txt_lt
        have hrst : wireSegment.header.flags.rst = false := by
          have nativeRst := TcpLayerArrive.has_rst seg.flags
          rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, resetFlag] at nativeRst
          rw [header, ← gfl]; exact (ok_inj nativeRst).symm
        have hrep_ne : rep ≠ .None := by
          cases ha : wireSegment.header.flags.ack with
          | true => rw [hrf_ack hrst ha]; simp
          | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
        let seg_ts_present : Bool := seg.stamps.isSome
        let seg_ts_ecr : U32 := match seg.stamps with | none => 0#u32 | some (v, _) => v
        obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, _, _, hs2_rep, hs2_adv, hs2_dm, hs2_da,
            hs2_st, hs2_cap, _, hs2_some⟩ :=
          TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws after
            hRel_after.clock_inv.owed_cap_pos hRel_after.clock_inv.owed_cap_ok
            hRel_after.clock_inv.owed_start_lt roomAfter ends rep 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
        have hs2_clk : s2.clock = eff := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe).trans hafter_clk
        have howed_len_ne : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
          intro heq; have hv := congrArg UScalar.val heq
          rw [Slice.len_val] at hv; omega
        have htake_after : Tcp.take_general mem after net bytes sy ce eff = ok (.Closed, s2) := by
          have bind_ok_congr_loc : ∀ {α β : Type} {x0 : Result α} {a0 : α} {f0 : α → Result β}
              {r0 : Result β}, x0 = ok a0 → f0 a0 = r0 → Aeneas.Std.bind x0 f0 = r0 := by
            intro α β x0 a0 f0 r0 hx hf; rw [hx, bind_ok]; exact hf
          unfold Tcp.take_general
          rw [stepAfter, bind_ok]; simp only [uncurry_apply_pair]
          rw [hdec, bind_ok]; dsimp only
          rw [hseg, bind_ok, hign_seg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
          apply bind_ok_congr_loc (a0 := (seg.stamps, seg_ts_present, seg_ts_ecr))
          · cases hs : seg.stamps with
            | none => simp [seg_ts_present, seg_ts_ecr, hs]
            | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
          · simp only [uncurry_apply_pair]
            rw [unmatched, bind_ok]; dsimp only
            rw [(owedLaw laws).as_ref, bind_ok]
            simp only [howed_len_ne, ↓reduceIte]
            rw [hends, bind_ok]
            have hsg_eta : ({ seg with stamps := seg.stamps } : arrive.Seg) = seg := rfl
            rw [hsg_eta, hrep, bind_ok, howe, bind_ok]
        have harr_f := hpublic .Closed s2 (hrestart.trans htake_after)
        obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
          hs2_some hrep_ne
        let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, inputSpec, wireSegment⟩
        have hacc : arr.Accepted :=
          ⟨netSwap (netOf net), pairNet _ _, by rw [inputBytes]; exact received_swap _ _ _ wire⟩
        obtain ⟨syns', hsyns', hign_rfc⟩ :=
          TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment (by rw [header, gfl])
        rw [hsy] at hsyns'; obtain rfl := ok_inj hsyns'
        rw [gfl, hign] at hign_rfc
        have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
          let actual : TcpProtoSpec.Arrival :=
            { segment := wireSegment
              broadcastDestination :=
                   dg.directed_broadcast ||
                     (match dg.link with | .Unicast => false | _ => true) ||
                     (netSwap (netOf net)).localGroup
              sourceValid :=
                   !dg.source_directed_broadcast &&
                     !dg.source_anycast &&
                     !(netSwap (netOf net)).remoteGroup
              sourceUnspecified := unspecifiedSource (netOf net).localAddress }
          have h1 : TcpProtoSpec.discardsSyn actual = false := by
            cases net <;> exact (ok_inj hign_rfc).symm
          have hdisc_congr : ∀ a1 a2 : TcpProtoSpec.Arrival,
              a1.segment = a2.segment → a1.broadcastDestination = a2.broadcastDestination →
              a1.sourceValid = a2.sourceValid → a1.sourceUnspecified = a2.sourceUnspecified →
              TcpProtoSpec.discardsSyn a1 = TcpProtoSpec.discardsSyn a2 := by
            intro a1 a2 h1s h1b h1v h1u
            unfold TcpProtoSpec.discardsSyn
            rw [h1s, h1b, h1v, h1u]
          exact (hdisc_congr arr.arrival actual rfl broadcast sourceValid
            (congrArg unspecifiedSource (netOf_source_of_network hnet).symm)).trans h1
        have hnot_bcast : inputSpec.facts.broadcastDestination = false := broadcast.trans hunicast
        have hpair_eq : arr.pair =
            ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
             ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
          simp [HostForm.Arriving.pair, arr, header]
        have hitem_pair : endsToPair item.ends = arr.pair := by
          rw [hitem_ends, hpair_eq]
          cases src with
          | V4 a =>
            cases dst with
            | V4 b =>
              simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
              subst hnet; simp only [endsToPair, hen, hel, her, tcpToAddr]
            | V6 _ => simp [network_of] at hnet
          | V6 a =>
            cases dst with
            | V4 _ => simp [network_of] at hnet
            | V6 b =>
              simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
              subst hnet; simp only [endsToPair, hen, hel, her, tcpToAddr]
        have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
          rw [hpair_eq]; exact pairNet _ _
        obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
          TcpLayerTopHandshakeArriveDispatch.build_owed_reset_seg arr (netSwap (netOf net)) item
            hnet_arr hitem_pair hitem_tos hitem_hop
        have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
          TcpLayerTopHandshakeArriveDispatch.rstFormOk_of_reset_for seg wireSegment rep item r_seg
            (by rw [header, gseq]) (by rw [header, gack]) (by rw [header, gfl]) hseg_data_len
            hseg_txt_lt hrst hrep (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl
        have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
          rw [TcpProtoSpec.ClosedOk, hdisc_false]
          simp only [discardsBroadcast, HostForm.Arriving.arrival, arr, hnot_bcast, hrst,
            Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨r_seg, rfl, hrst_ok⟩
        obtain ⟨csA, readsA, rowsA, nbA, dueA, recA⟩ := hPlus_after.witness_records
        let tA := (tcpHostForm config.receive_bytes key).clock (l ++ events) eff
        let ev : CallsEv Msg := .closedOwe tA arr r_seg bs
        let he : HostEv Msg := .closed tA arr (some (r_seg, bs))
        obtain ⟨hRel2, hAt_f, hOT_f, hreads1, hrows2, hnb2, hdue2⟩ := step_host_reply_owe_with
          (s' := s2) (xs := [.below (.Upward (.Transport proto dg))])
          eff eff ev he arr r_seg bs item hRel_after (by rw [hafter_clk, Nat.max_self])
          rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
          (fun _ _ hc => by simp [ev] at hc)
          (fun cs0 hreads0 hrows0 => by
            obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
            obtain ⟨res, hres, -, hnone⟩ :=
              TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after n_cnt hcnt net
                decoded.fields.source_port decoded.fields.destination_port
            rw [unmatched] at hres; obtain rfl := ok_inj hres
            refine ⟨inputLocal, hacc, hrep_ok, ?_, ?_, hclosed_ok⟩
            · intro hmem
              obtain ⟨j, rj, hsj, hft, hpeq⟩ :=
                (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
              rw [hpair_eq] at hpeq
              exact (hnone rfl j rj hsj).1
                ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair rj src dst net _ _ hnet).mpr ⟨hft, hpeq⟩)
            · intro w hw htk
              obtain ⟨j, rj, hsj, hlis, hweq⟩ :=
                (TcpLayerTopHandshakeArriveDispatch.mem_held_listening_iff hreads0 hrows0 w).mp hw
              rw [← hweq, hpair_eq] at htk
              exact (hnone rfl j rj hsj).2
                ((TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes rj src dst net _ _ hnet).mpr ⟨hlis, htk⟩))
          (fun _ _ _ hc => by simp [he] at hc)
          (by simp [ev, arr, CallsEv.below, tookBelow, below])
          (by simp [ev, CallsEv.above, tookAbove])
          (by simp [ev, CallsEv.up, ups])
          (by simp [ev, CallsEv.down, downs])
          hs2_rows hs2_key hs2_turn hs2_rep hs2_adv hs2_dm hs2_da hs2_clk hs2_st hs2_cap hs2_len
          roomAfter hs2_old hs2_new hmatch readsA rowsA nbA dueA
        have hPlus_f : TcpTopInvPlus mem laws config key s2 (l ++ events ++ [ev])
            (h ++ [.below (.Upward (.Transport proto dg))]) :=
          ⟨hRel2.kept, hRel2.clock_inv, hRel2.host_queue,
            ⟨csA, hreads1, ⟨hrows2, recordsInv_of_rows_eq recA hs2_rows⟩, hnb2, hdue2⟩,
            hRel2.no_wire_close, hRel2.open_first⟩
        rw [hclkAfter] at hAt_f hOT_f
        exact finish_after_tick_plus now eff _ heff_clk hAt hOT harr_f hPlus_f hAt_f hOT_f
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk hdec hseg hign_seg
          hfind_s0 htick unmatched resetFlag
      have arrived := hpublic .Closed { after with owed := owed' } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        arrive_transport_setup mem proto dg h
      rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses'')
      rw [hnet] at network''; obtain rfl := Option.some.inj (ok_inj network'')
      rw [hbytes] at data''; obtain rfl := ok_inj data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
      obtain ⟨rawSeg, readSeg, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
      rw [hseg] at readSeg; obtain rfl := ok_inj readSeg
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]; exact (ok_inj nativeRst).symm
      obtain ⟨csA, readsA, rowsA, nbA, dueA, recA⟩ := hPlus_after.witness_records
      have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
        unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
      let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, inputSpec, wireSegment⟩
      have hacc : arriving.Accepted :=
        ⟨netSwap (netOf net), pairNet _ _, by rw [inputBytes]; exact received_swap _ _ _ wire⟩
      have hpair_eq : arriving.pair =
          ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        simp [HostForm.Arriving.pair, arriving, header]
      have hclosed_ok : TcpProtoSpec.ClosedOk arriving.arrival none := by
        unfold TcpProtoSpec.ClosedOk
        simp [HostForm.Arriving.arrival, arriving, wireRst]
      let ev : CallsEv Msg := .host (.closed eff.val arriving none)
      have hev_time : (HostEv.closed eff.val arriving none : HostEv Msg).time =
          some ((tcpHostForm config.receive_bytes key).clock (l ++ events) eff) := by
        rw [hclkAfter]; rfl
      have hhost_closed := step_host_non_conn_with_rec_with (s := after) (l := l ++ events)
        (h := h) (xs := [.below (.Upward (.Transport proto dg))]) eff eff (.closed eff.val arriving none)
        hRel_after (by rw [hafter_clk, Nat.max_self]) (fun _ _ h0 => by cases h0) rfl hev_time
        (fun cs0 rds0 rws0 => by
          obtain ⟨count, counted, _⟩ := rws0.count_ok
          obtain ⟨found, read, _, absent⟩ :=
            TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count counted net
              decoded.fields.source_port decoded.fields.destination_port
          rw [unmatched] at read; obtain rfl := ok_inj read
          refine ⟨inputLocal, hacc, trivial, ?_, ?_, hclosed_ok⟩
          · intro live
            obtain ⟨i, rw0, sl0, four0, ends0⟩ :=
              (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff rds0 rws0 arriving.pair).mp live
            rw [hpair_eq] at ends0
            exact (absent rfl i rw0 sl0).1
              ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair rw0 src dst net _ _ hnet).mpr ⟨four0, ends0⟩)
          · intro w hw takes
            obtain ⟨i, rw0, sl0, lis0, bnd0⟩ :=
              (TcpLayerTopHandshakeArriveDispatch.mem_held_listening_iff rds0 rws0 w).mp hw
            rw [← bnd0, hpair_eq] at takes
            exact (absent rfl i rw0 sl0).2
              ((TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes rw0 src dst net _ _ hnet).mpr ⟨lis0, takes⟩))
        (fun _ _ _ h0 => by cases h0)
        (by simp [arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, below])
        (by simp [CallsEv.above, HostEv.above, tookAbove])
        (by simp [CallsEv.up, HostEv.up, ups])
        (by simp [CallsEv.down, HostEv.down, downs])
        readsA rowsA nbA dueA
      obtain ⟨rel1, at1, ot1, reads1, rows1, nb1, due1⟩ := hhost_closed
      have hstep_eq : ({ after with clock := eff } : Tcp M Bf Rn Rw Ow) = after := by
        cases after; simp at hafter_clk; subst hafter_clk; rfl
      rw [hstep_eq] at rel1 rows1 nb1 due1
      obtain ⟨rel2, rows2, nb2, due2⟩ := tcpTopRel_of_owed_view_eq_with
        (s0 := { after with owed := owed' }) (s := after)
        view rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rel1 rows1 nb1 due1
      have hPlus2 : TcpTopInvPlus mem laws config key { after with owed := owed' }
          (l ++ events ++ [ev]) (h ++ [.below (.Upward (.Transport proto dg))]) :=
        ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
          ⟨csA, reads1, ⟨rows2, recordsInv_of_rows_eq recA rfl⟩, nb2, due2⟩,
          rel2.no_wire_close, rel2.open_first⟩
      rw [hclkAfter] at at1 ot1
      exact finish_after_tick_plus now eff _ heff_clk hAt hOT arrived hPlus2 at1 ot1

private theorem quiet_synSent_partition {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {time : Nat} {flags : U8} {wireAck : U32}
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR))
    (unaBound : row.send.una.val < 2 ^ 62)
    (capacity : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    QuietSynSentNonProcess laws s time row flags wireAck ∨
      QuietSynSentFullReset laws s time row flags wireAck ∨
      SynSentProcessGuard row flags wireAck := by
  have withoutReset (noRst : ((flags &&& arrive.RST) != 0#u8) = false)
      (acceptable : ((flags &&& arrive.ACK) != 0#u8) = true →
        ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
          ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
      QuietSynSentNonProcess laws s time row flags wireAck ∨
        QuietSynSentFullReset laws s time row flags wireAck ∨
        SynSentProcessGuard row flags wireAck := by
    by_cases syn : ((flags &&& arrive.SYN) != 0#u8) = true
    · exact Or.inr (Or.inr ⟨syn, noRst, acceptable⟩)
    · refine Or.inl ⟨sent, quiet, .dropSilent, Or.inl (Bool.eq_false_iff.mpr syn), ?_⟩
      intro ackFlag ack lift
      exact (acceptable ackFlag ack lift).trans noRst.symm
  by_cases ackSet : ((flags &&& arrive.ACK) != 0#u8) = true
  · obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una wireAck unaBound)
    have check : ∀ picked, seq.lift_seq row.send.una wireAck = ok picked →
        ((picked <= row.send.iss) || (picked > row.send.max)) =
        ((ack <= row.send.iss) || (ack > row.send.max)) := by
      intro picked cameFrom
      obtain rfl := ok_inj (cameFrom.symm.trans lifted)
      rfl
    by_cases bad : ((ack <= row.send.iss) || (ack > row.send.max)) = true
    · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
          fun _ picked native => (check picked native).trans (bad.trans rstSet.symm)⟩
      · have reply : SynSentReplyResetGuard row flags wireAck :=
          ⟨ackSet, Bool.eq_false_iff.mpr rstSet, fun picked native => (check picked native).trans bad⟩
        by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
        · exact Or.inl ⟨sent, quiet, .replyRst, reply, room⟩
        · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
            Nat.le_antisymm capacity (Nat.le_of_not_gt room)
          exact Or.inr (Or.inl ⟨full, sent, quiet, reply⟩)
    · have acceptable := fun picked native => (check picked native).trans (Bool.eq_false_iff.mpr bad)
      by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .reset, ackSet, rstSet, acceptable⟩
      · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun _ => acceptable)
  · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
    · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
        fun ackFlag => False.elim (ackSet ackFlag)⟩
    · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun ackFlag => False.elim (ackSet ackFlag))

/-- Full due-timer sent `SYN-SENT` arrival over `ArriveOblPlus`, threading
`TcpTopInvPlus` through `synSent_due_tick_plus` into both closed-port and quiet
post-tick arms. -/
theorem arrive_synSent_due_sent_plus_obl
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv} (now0 : U64),
      TcpTopInvPlus mem laws config key s0 l0 h0 →
      0 < s0.owed_len.val → OwesPrepare (tcpTakes mem) s0 now0)
    (tickCore : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordCoreResidual laws cs i row (effNow s now))
    (procRes : SynSentProcessPlusResidual mem laws config key)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem s slot row) (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hdue : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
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
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain ⟨_, _, _, r1⟩ := hsj; obtain ⟨_, _, _, r2⟩ := hslot
        rw [r1] at r2; obtain rfl := Option.some.inj (ok_inj r2)
        rw [hss]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now; rw [hstep_s] at hs1; exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max now.val s.clock.val := TcpLayerTopTimersChosen.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := fun r final htg =>
    TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  obtain ⟨_, sameRowsS, _, clockTimeS, steppedRel, steppedReads, steppedRows, steppedNB, steppedDue,
    atClock, onTimeClock⟩ := TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rowsPlus.1 nb due
  have steppedRec : RecordsInv laws (stepped s now) cs := recordsInv_of_rows_eq rowsPlus.2 sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synSent_due_tick_plus s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hss hsent
      ⟨by rw [heff_clk]; exact hdue.1, hdue.2⟩
      (TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual now rel reads rowsPlus
        hslot (tickCore reads rowsPlus hslot))
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t0 ht0
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t0 ht0
    · exact atTick e h2 t0 ht0
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec; simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus.1
  have hfour_s : HasFourTuple row.state := by rw [hss]; trivial
  cases outcome with
  | closed _ hcl =>
    exact finish_synSent_due_closed_plus rel (prepare now H) haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hfind hslot hss hsent
      (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0RowsPlus.1
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hPlus_after hAt hOT hpublic
  | synSent _ hss1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_ss1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_ss1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
    have hwf' := (hRows_after.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour_ss1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
      have hmax_lt := hwf'.2.2.2.2.1
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.2.2.1 hwf'.2.2.2.1
      omega
    rcases quiet_synSent_partition hsent1 hnotWake huna' hRel_after.clock_inv.owed_len_le
        (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment) with
        quiet | full | process
    · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      obtain ⟨action, outcomeQuiet⟩ := quiet.2.2
      have htaken := arrive_synSent_quiet_taken_plus (outcome := action) hPlus_after htarg_after
        hss1 (Or.inl hsent1) (by rw [hclkAfter]; exact hnotWake)
        (same_decoded_loc (proto := proto) haddr hnet hbytes hdec
          (fun _ d => SynSentQuietOutcome laws after current d.fields.flags d.fields.acknowledgment action)
          outcomeQuiet)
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
          ((tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now))
          current decoded.fields.flags decoded.fields.acknowledgment := by rw [hclkAfter]; exact full
      have hobl := TcpLayerTopRowsInvPlusFolds.arrive_synSent_full_reset_plus (proto := proto) hPlus_after
        (prepare (effNow s now) hPlus_after) haddr hnet hbytes hdec hunicast hsy hign
        hfind_after hslot_after hss1 hfull_after
      exact arriveOblPlus_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s (prepare now H)
        hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg
        hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal
        hnotFar hnowEq hPlus_after hAt hOT hpublic hnoRst hobl
    · have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by rw [hsg_fl]; exact process.2.1
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      by_cases hpos_s : 0 < s.owed_len.val
      · have hobl := arrive_synSent_process_plus (proto := proto) hPlus_after (prepare (effNow s now) hPlus_after) procRes
          haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1 hsent1
          (by rw [hclkAfter]; exact hnotWake) process
        exact arriveOblPlus_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s (prepare now H)
          hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg
          hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal
          hnotFar hnowEq hPlus_after hAt hOT hpublic hnoRst hobl
      · have hroom_after : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have h0 : after.owed_len.val = 0 := by rw [hlenEq]; omega
          rw [h0]; exact hRel_after.clock_inv.owed_cap_pos
        have htaken := arrive_synSent_process_taken_plus (proto := proto) hPlus_after procRes hroom_after
          haddr hnet hbytes hdec hsy hign hfind_after hslot_after hss1 hsent1
          (by rw [hclkAfter]; exact hnotWake) process
        exact arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast
          hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after
          hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hPlus_after hAt hOT hpublic htaken

/-! ## Section 5: Top-level drop-in `synSent` leaf for `recordsPreserved_arrive_of_leaves` -/

/-- Minimal typed residual for the remaining genuinely open sub-obligations of a
`SYN-SENT` matched transport arrival over `TcpTopInvPlus`. Every quiet non-process arm
(`.dropSilent`, `.reset`, `.replyRst` with room, `QuietSynSentFullReset`), every zero-MSS
arm (`full`, `bare`, `synAck` abort), the quiet unsent non-RST `<ACK>` arm with room or
a full reset ring and `OwesPrepare`, the due-tick `TcpTopInvPlus` thread (`TickRecordInputsCs`
from the carried tick core), every due-closed second-lookup arm (closed port and listener),
and the host steps / `SavedEst` / `RowPathCong` / `RowSackCong` of crossing `<SYN>` and
bare `<SYN,ACK>` are already discharged unconditionally. -/
structure SynSentArrivePlusResidual (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  proc : SynSentProcessPlusResidual mem laws config key
  unsentRest : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    row.send.max.val ≤ row.send.iss.val →
    ¬ ((s.owed_len.val < ((owedLaw laws).view s.owed).length ∨
        OwesPrepare (tcpTakes mem) s now ∧
          s.owed_len.val = ((owedLaw laws).view s.owed).length) ∧
      ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) ∧
      ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
      ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true) →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))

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
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv} (now0 : U64),
      TcpTopInvPlus mem laws config key s0 l0 h0 →
      0 < s0.owed_len.val → OwesPrepare (tcpTakes mem) s0 now0)
    (tickCore : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordCoreResidual laws cs i row (effNow s now))
    (residual : SynSentArrivePlusResidual mem laws config key s l h now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  classical
  by_cases sent : row.send.iss.val < row.send.max.val
  · by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR
    · exact arrive_synSent_due_sent_plus_obl H prepare tickCore
        residual.proc addresses network datagram decode unicast
        syns admitted find selected state sent due
    · obtain ⟨_, _, rows, _, _, _⟩ := H.witness_records
      have tuple : HasFourTuple row.state := by rw [state]; trivial
      obtain ⟨_, _, unaNext, nextMax, limitBound, _⟩ :=
        (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
      have unaBound : row.send.una.val < 2 ^ 62 := by rw [limit] at limitBound; omega
      rcases quiet_synSent_partition sent due unaBound H.clock_inv.owed_len_le
          (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment) with
          quiet | full | process
      · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
        have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
          ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
            syns, admitted, find, selected, rfl⟩
        obtain ⟨action, outcome⟩ := quiet.2.2
        exact arrive_synSent_quiet_plus (outcome := action) H target state (Or.inl quiet.1) quiet.2.1
          (same_decoded_loc (proto := proto) addresses network datagram decode
            (fun _ d => SynSentQuietOutcome laws s row d.fields.flags d.fields.acknowledgment action)
            outcome)
      · exact TcpLayerTopRowsInvPlusFolds.arrive_synSent_full_reset_plus H (prepare now H) addresses network datagram decode
          unicast syns admitted find selected state full
      · exact arrive_synSent_process_plus H (prepare now H) residual.proc addresses network datagram
          decode unicast syns admitted find selected state sent due process
  · have unsent : row.send.max.val ≤ row.send.iss.val := Nat.le_of_not_gt sent
    by_cases hqa : (s.owed_len.val < ((owedLaw laws).view s.owed).length ∨
        OwesPrepare (tcpTakes mem) s now ∧ s.owed_len.val = ((owedLaw laws).view s.owed).length) ∧
        ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
          row.timers.wake < seq.FAR) ∧
        ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
        ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · obtain ⟨capacity, quiet, noRst, ackSet⟩ := hqa
      rcases capacity with room | ⟨owe, full⟩
      · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
        have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
          ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
            syns, admitted, find, selected, rfl⟩
        have reply : SynSentReplyResetGuard row decoded.fields.flags decoded.fields.acknowledgment := by
          refine ⟨ackSet, noRst, fun ack _ => Bool.or_eq_true_iff.mpr ?_⟩
          by_cases below : ack.val ≤ row.send.iss.val
          · exact Or.inl (decide_eq_true below)
          · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
        exact arrive_synSent_quiet_plus (outcome := .replyRst) H target state (Or.inr (Or.inl rfl)) quiet
          (same_decoded_loc (proto := proto) addresses network datagram decode
            (fun _ d => SynSentQuietOutcome laws s row d.fields.flags d.fields.acknowledgment .replyRst)
            ⟨reply, room⟩)
      · exact TcpLayerTopRowsInvPlusFolds.synSent_unsent_quiet_ack_arriveObl_plus H owe full
          addresses network datagram decode unicast syns admitted find selected state unsent quiet noRst ackSet
    · exact residual.unsentRest proto dg src dst net bytes decoded sy slot row addresses network
        datagram decode unicast syns admitted find selected state unsent hqa

end

#print axioms arrive_synSent_zeroMss_bare_taken_plus
#print axioms arrive_synSent_zeroMss_bare_plus
#print axioms arrive_synSent_zeroMss_synAck_taken_plus
#print axioms arrive_synSent_zeroMss_synAck_plus
#print axioms arrive_synSent_crossing_taken_plus
#print axioms arrive_synSent_crossing_plus
#print axioms arrive_synSent_synAck_bare_taken_plus
#print axioms arrive_synSent_synAck_bare_plus
#print axioms arrive_synSent_process_taken_plus
#print axioms arrive_synSent_process_plus
#print axioms arriveOblPlus_of_open_tick_taken
#print axioms arriveOblPlus_of_open_tick_owed_pos
#print axioms finish_synSent_due_closed_plus
#print axioms arrive_synSent_due_sent_plus_obl
#print axioms arrive_synSent_plus

end TcpLayerTopRowsInvPlusArriveSynSent
