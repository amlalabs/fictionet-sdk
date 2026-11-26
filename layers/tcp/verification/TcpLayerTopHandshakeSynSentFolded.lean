import TcpLayerTopDataPhase
import TcpLayerTopHandshakeSynSentDropStep
import TcpLayerTopHandshakeSynSentResetStep
import TcpLayerTopHandshakeArrivalRoute
import TcpLayerTopHandshakeListenBackpressure
import TcpLayerTopHandshakeSynSentConnRstRow
import TcpLayerTopHandshakeSynRecvArmRstItem
import TcpLayerSynSent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentFolded

/-- The native reset branch on a SYN-SENT segment with a valid ACK. -/
def SynSentResetGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  ((flags &&& arrive.ACK) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = false)

/-- The native SYN-SENT response to an invalid ACK in a quiet row. -/
def SynSentReplyResetGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  ((flags &&& arrive.ACK) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = false ∧
  (∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = true)

def SynSentQuietOutcome {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) (action : RxAction) : Prop :=
  match action with
  | .dropSilent => SynSentDropGuard row flags wireAck
  | .reset => SynSentResetGuard row flags wireAck
  | .replyRst => SynSentReplyResetGuard row flags wireAck ∧
    s.owed_len.val < ((owedLaw laws).view s.owed).length
  | _ => False

/-- The native nonprocessing SYN-SENT branches work on the actual folded
receive base as well as the direct CE route. Its selected row has already
sent its SYN and has no due work at the arrival clock. -/
theorem arrive_synSent_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhase.arrive_selected_of_general_step rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    synsRead _ baseObservation baseRel clock selected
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
  have guard : SynSentQuietOutcome laws s row sg.flags sg.ack outcome := by
    rw [flags, ackBits]
    exact controls hb addresses netRead datagram decode
  obtain ⟨spec, received, _, _, _, _, _, _, _, _, _, flagSpec, _, specAck, _, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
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
          action := outcome
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    exact below_transport_exact h proto dg addresses netRead datagram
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
    ⟨noIgnore, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, unaNext, nextMax, maxLimit, _⟩ := bound
  have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  obtain ⟨ack, lift, value⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  rw [una] at value
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have wireBound : sg.ack.val < 4294967296 := by have bound := sg.ack.hBounds; simpa using bound
  have badWire :
      (le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat row.send.iss.val) = true ∨
        lt32 (UInt32.ofNat (row.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) ↔
      ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    rw [← TcpLayerSynSent.bad_ack_iff _ _ cycle wireBound, ← value, ← maxEq]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Iff.rfl
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    have phase := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have echoAccepted := TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp config.receive_bytes key
      inc.agreed inc.proto x
    unfold ActionOk
    rw [phase, echoAccepted]
    dsimp only [x, Rx.seg, dgArrival]
    obtain ⟨iss, _, next, _⟩ := matched.snd_sync fourTuple sent
    rw [iss, next, maxEq, specAck]
    cases outcome <;> simp only [SynSentQuietOutcome] at guard
    case dropSilent =>
      have drop : SynSentDropGuard row sg.flags sg.ack := guard
      have synFalse (notRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
        have nativeNotRst := wireRst.symm.trans notRst
        have noSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
        rw [flagSpec]
        exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
          rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noSyn]))
      by_cases ackEnabled : spec.header.flags.ack = true
      · have check := drop.2 (wireAck.symm.trans ackEnabled) ack lift
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
          true_and, Option.getD_some, badWire, check, ← wireRst]
        cases rst : spec.header.flags.rst
        · simp [synFalse rst]
        · simp
      · have ackOff := Bool.eq_false_iff.mpr ackEnabled
        cases rst : spec.header.flags.rst
        · simp [ackOff, synFalse rst]
        · simp [ackOff]
    case reset =>
      have reset : SynSentResetGuard row sg.flags sg.ack := guard
      have good := reset.2.2 ack lift
      have ackEnabled := wireAck.trans reset.1
      have rstEnabled := wireRst.trans reset.2.1
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
        true_and, Option.getD_some, badWire, good, rstEnabled]
    case replyRst =>
      have reply : SynSentReplyResetGuard row sg.flags sg.ack := guard.1
      have bad := reply.2.2 ack lift
      have ackEnabled := wireAck.trans reply.1
      have rstDisabled := wireRst.trans reply.2.1
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
        true_and, Option.getD_some, badWire, bad, rstDisabled]
  have outside : x.d.inWindow = x.seg.isSyn := rfl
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
        x.d.action = .dropSilent else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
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
  have far : ¬ (nativeClock = seq.FAR ∧ row.reopen.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    rw [(notBefore.time_wait_only at_ row slot notTimeWait).2] at flag
    cases flag
  cases outcome <;> simp only [SynSentQuietOutcome] at guard
  case dropSilent =>
    have drop : SynSentDropGuard row sg.flags sg.ack := guard
    obtain ⟨after, take, related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop_step_rel
        baseRel reads rows notBefore due slot state sent list matched
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch
        net bytes sy ce decode segment notIgnored nativeFind clockAtMax oldClock quietAtClock far drop
    rw [clock] at atTime onTime
    exact ⟨at_, after, _, take, related, atTime, onTime⟩
  case reset =>
    have reset : SynSentResetGuard row sg.flags sg.ack := guard
    obtain ⟨after, rows', resetNative, take, count, get, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reset_ack
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una reset.1 reset.2.1 reset.2.2
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases has : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound has at_ row slot]
        rfl
      · exact Bool.or_true _
    rw [advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rows', reports_owed := true }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentResetStep.synSent_reset_step_rel (s' := afterHost)
        baseRel reads rows notBefore due slot state sent list matched resetNative
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch clockAtMax
        rfl rfl rfl rfl rfl rfl rfl rfl rfl count other get (Nat.le_refl _)
    rw [clock] at related atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩

  case replyRst =>
    obtain ⟨reply, originalRoom⟩ := guard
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
    obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, take, frame, count, atRow, other,
      cap, len, older, queuedItem, endRead, _, tosRead, itemEnds, itemTos, itemHop,
      itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reply_reset
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit reply.1 reply.2.1 reply.2.2
        geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
    have endMatch : ends = row.ends :=
      TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
        sourceEq.symm destEq.symm))
    have tosMatch : tos = row.tos &&& 252#u8 :=
      TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := nativeClock, owes := true }))
    let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
    have itemMatches := owedItem_replyRst item x m t present ecr hold matched fourTuple pairNetwork
      (itemEnds.trans endMatch) (itemTos.trans tosMatch) itemHop itemPresent itemStamp itemEcho
      (by change spec.header.ack = UInt32.ofNat item.seq.val; rw [itemSeq, specAck])
      itemAck itemFlags ports.1 ports.2.1
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
    have notCrossing :=
      TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
    have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
      noPeer (by change RxAction.replyRst ≠ .process; decide)
      (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
      (readAction _ pairNetwork) rfl outside
    have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseEq]; decide
    have ackTrue : x.seg.header.flags.ack = true := wireAck.trans reply.1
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
        rw [sndNext, sndUna, una, maxEq, UInt32.toNat_sub]
        simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
        omega
      unfold outstanding inRange32
      rw [iss, sndUna]
      have dist : SerialArithmetic.distance SerialArithmetic.tcpBits
          (UInt32.ofNat row.send.una.val).toNat (UInt32.ofNat row.send.una.val).toNat = some 0 := by
        unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
        have bound := (UInt32.ofNat row.send.una.val).toNat_lt
        simp; omega
      have presentIss : (some (UInt32.ofNat row.send.iss.val)).isSome = true := rfl
      rw [presentIss, Bool.true_and, dist, Option.any_some, decide_eq_true_eq]
      rwa [← sndUna]
    have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
    have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel
      (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
      (more := rstMore inc x m) (item := item) (ow := true)
      baseRel reads rows notBefore due slot (Or.inl state) list matched phaseStarted pairNetwork
      rfl ackTrue notCrossing clock.symm reading ports returnRoute dispatch receive
      (rstHeld_ok _ _) rfl ip (by rw [frame]; exact clockAtMax) (by rw [frame]) cap len room
      older queuedItem (by rw [timeEq]; exact itemMatches) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact reports) (by rw [frame]; exact advice) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact count) (fun j ne => by rw [frame]; exact other j ne)
      nativeClock oldClock (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
      (fun noPending => TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst
        (bufLaw laws) (runsLaw laws) state (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock)
        rfl ackTrue rfl pendingAtUna noPending)
    obtain ⟨related, atTime, onTime⟩ := step
    rw [clock] at related atTime onTime
    exact ⟨at_, after, _, take, related, atTime, onTime⟩

/-- True when the quiet SYN-SENT row has a checked native arrival branch. -/
def QuietSynSentNonProcess {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (time : Nat) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  ∃ action, SynSentQuietOutcome laws s row flags wireAck action

/-- The native quiet SYN-SENT branch that requires a reset slot. -/
def QuietSynSentFullReset {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (time : Nat) (row : conn.Conn Bf Rn) (flags : U8) (wireAck : U32) : Prop :=
  s.owed_len.val = ((owedLaw laws).view s.owed).length ∧
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  SynSentReplyResetGuard row flags wireAck

/-- Backpressure on an invalid ACK that needs a reset leaves the packet offered
and advances both the host and selected SYN-SENT row clocks. -/
theorem arrive_synSent_full_reset {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : s.owed_len.val = ((owedLaw laws).view s.owed).length →
      OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy)
    (ignore : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes key).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨full, sent, quiet, ackSet, noRst, badAck⟩ := guard
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  obtain ⟨input, below, inputBytes, _⟩ := below_transport_eq h proto dg addresses network datagram
  refine TcpLayerTopHandshakeListenBackpressure.arrive_handshake_reset_full now proto dg
    src dst net bytes sy ce input decoded slot row rel (fun _ => prepare full) network decode ignore
    find selected (Or.inr ⟨state, sent, quiet⟩) full ?_ inputBytes below ?_
  · intro sg parsed
    obtain ⟨_, _, _, dataFits, _⟩ :=
      TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
    obtain ⟨actual, actualParse, _, wireAck, flags, _, _, _, _, _⟩ :=
      seg_of_spec decoded bytes dataFits
    obtain rfl := TcpLayerArrive.ok_inj (parsed.symm.trans actualParse)
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    have tuple : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, _, unaNext, nextMax, maxLimit, _⟩ :=
      (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
    have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
    obtain ⟨_, _, _, rowRead⟩ := selected
    obtain ⟨ack, lift, wouldReset⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
        mem s slot row sg rowRead state unaLimit
    rw [wireAck] at lift
    rw [wouldReset, flags, noRst, ackSet]
    simp only [Bool.false_eq_true, ↓reduceIte, badAck ack lift]
  · intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram syns ceRead ?_
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using take

/-- A quiet SYN-SENT row with a sent SYN can process a peer SYN without RST
when the ACK is absent or the native lifted ACK is acceptable. -/
def SynSentProcessGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  ((flags &&& arrive.SYN) != 0#u8) = true ∧
  ((flags &&& arrive.RST) != 0#u8) = false ∧
  (((flags &&& arrive.ACK) != 0#u8) = true →
    ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = false)

private theorem quiet_synSent_partition {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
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
      obtain rfl := TcpLayerArrive.ok_inj (cameFrom.symm.trans lifted)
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

/-- SYN-SENT arrivals with an unsent SYN, due work, or a peer SYN to process. -/
def SynSentRemainder {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    (row.send.max.val ≤ row.send.iss.val ∨
      (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) ∨
      SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) →
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

/-- Select the checked SYN-SENT nonprocessing branch from the dispatcher inputs and pass the
complement, with the same source equations, to the other SYN-SENT leaves. -/
theorem connected_synSent_of_remainder {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : s.owed_len.val = ((owedLaw laws).view s.owed).length →
      OwesPrepare (tcpTakes mem) s now)
    (remainder : SynSentRemainder mem laws config key s l h now) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now .SynSent := by
  classical
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode syns ignore find selected state
  have continueWith := remainder proto dg src dst net bytes decoded sy slot row
    addresses network datagram decode syns ignore find selected state
  by_cases sent : row.send.iss.val < row.send.max.val <;>
    try exact continueWith (Or.inl (Nat.le_of_not_gt sent))
  by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR
  · exact continueWith (Or.inr (Or.inl due))
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, unaNext, nextMax, limitBound, _⟩ :=
    (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaBound : row.send.una.val < 2 ^ 62 := by rw [limit] at limitBound; omega
  rcases quiet_synSent_partition sent due unaBound rel.clock_inv.owed_len_le
      (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment) with quiet | full | process
  · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, ignore, find, selected, rfl⟩
    obtain ⟨action, outcome⟩ := quiet.2.2
    refine arrive_synSent_quiet (outcome := action) rel target state quiet.1 quiet.2.1 ?_
    intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
    have sameDatagram : dg' = dg := by cases transport; rfl
    subst dg'
    rw [addresses] at addresses'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
    rw [network] at network'
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
    rw [datagram] at datagram'
    obtain rfl := TcpLayerArrive.ok_inj datagram'
    rw [decode] at decode'
    have sameDecode : decoded = decoded' := by
      have equal := TcpLayerArrive.ok_inj decode'
      cases equal
      rfl
    subst decoded'
    exact outcome
  · exact arrive_synSent_full_reset rel prepare addresses network datagram decode syns ignore
      find selected state full
  · exact continueWith (Or.inr (Or.inr process))

#print axioms arrive_synSent_quiet
#print axioms arrive_synSent_full_reset
#print axioms connected_synSent_of_remainder

end TcpLayerTopHandshakeSynSentFolded
