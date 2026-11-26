import TcpLayerTopDataPhase
import TcpLayerTopHandshakeSynSentDropStep
import TcpLayerTopHandshakeArrivalRoute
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

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentFolded

/-- The native SYN-SENT silent drop works on the actual folded
receive base as well as the direct CE route. Its selected row has already
sent its SYN and has no due work at the arrival clock. -/
theorem arrive_synSent_drop {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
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
      SynSentDropGuard row decoded.fields.flags decoded.fields.acknowledgment) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhase.arrive_selected_of_general_step rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    synsRead _ _ baseRel clock selected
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
  have guard : SynSentDropGuard row sg.flags sg.ack := by
    rw [flags, ackBits]
    exact controls hb addresses netRead datagram decode
  obtain ⟨spec, received, _, _, _, _, _, _, _, _, _, flagSpec, _, specAck, _, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have synFalse : spec.header.flags.syn = false := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, guard.1]))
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
          inWindow := false
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := .dropSilent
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
  have noIgnore := (syn_ignored_false_facts synsRead notIgnored flagSpec).1
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨noIgnore, rfl, heldPair⟩
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    have phase := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have echoAccepted := TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp config.receive_bytes key
      inc.agreed inc.proto x
    unfold ActionOk
    rw [phase, echoAccepted]
    dsimp only [x, Rx.seg, dgArrival]
    by_cases ackEnabled : spec.header.flags.ack = true
    · have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
      obtain ⟨cycle, _, unaNext, nextMax, maxLimit, _⟩ := bound
      have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
      rw [cycleValue] at cycle
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
      have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
      have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
      obtain ⟨ack, lift, value⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
      rw [una] at value
      have check := guard.2 (wireAck.symm.trans ackEnabled) ack lift
      have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
      have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
      have wireBound : sg.ack.val < 4294967296 := by have bound := sg.ack.hBounds; simpa using bound
      have badWire :
          (le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat row.send.iss.val) = true ∨
            lt32 (UInt32.ofNat (row.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) ↔
          spec.header.flags.rst = true := by
        rw [wireRst, ← check, ← TcpLayerSynSent.bad_ack_iff _ _ cycle wireBound,
          ← value, ← maxEq]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Iff.rfl
      obtain ⟨iss, _, next, _⟩ := matched.snd_sync fourTuple sent
      rw [iss, next, maxEq, specAck]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
        true_and, Option.getD_some, badWire, synFalse]
      cases spec.header.flags.rst <;> simp
    · have ackOff := Bool.eq_false_iff.mpr ackEnabled
      cases spec.header.flags.rst <;> simp [ackOff, synFalse]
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
  obtain ⟨after, take, related, atTime, onTime⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop_step_rel
      baseRel reads rows notBefore due slot state sent list matched
      (x := x) (m := m) rfl (fun n hn => by rw [pairNetwork] at hn; cases hn; exact received)
      (by
        dsimp only [x, Rx.seg, dgArrival]
        by_cases reset : spec.header.flags.rst = true
        · simpa only [reset, ↓reduceIte] using
            TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
        · simp only [reset, Bool.false_eq_true, ↓reduceIte])
      rfl rfl rfl rfl rfl (fun _ _ => by split <;> first | rfl | exact action)
      rfl (by change false = spec.header.flags.syn; rw [synFalse])
      clock.symm reading ports (by change false = true → _; intro impossible; cases impossible)
      dispatch net bytes sy ce decode segment notIgnored nativeFind clockAtMax oldClock quietAtClock far guard
  rw [clock] at atTime onTime
  exact ⟨at_, after, _, take, related, atTime, onTime⟩

/-- True when the matching SYN-SENT row can take the checked drop branch. -/
def QuietSynSentDrop {Bf Rn : Type} (time : Nat) (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  row.send.iss.val < row.send.max.val ∧
  ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR) ∧
  SynSentDropGuard row flags wireAck

/-- Remaining SYN-SENT arrivals after the decoded quiet drop is handled. -/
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
    ¬ QuietSynSentDrop ((tcpHostForm config.receive_bytes key).clock l now) row decoded.fields.flags decoded.fields.acknowledgment →
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

/-- Select the checked SYN-SENT drop from the dispatcher inputs and pass the
complement, with the same source equations, to the other SYN-SENT leaves. -/
theorem connected_synSent_of_remainder {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (remainder : SynSentRemainder mem laws config key s l h now) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now .SynSent := by
  classical
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode syns ignore find selected state
  by_cases quiet : QuietSynSentDrop ((tcpHostForm config.receive_bytes key).clock l now) row decoded.fields.flags decoded.fields.acknowledgment
  · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, ignore, find, selected, rfl⟩
    refine arrive_synSent_drop rel target state quiet.1 quiet.2.1 ?_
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
    exact quiet.2.2
  · exact remainder proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      syns ignore find selected state quiet

#print axioms arrive_synSent_drop
#print axioms connected_synSent_of_remainder

end TcpLayerTopHandshakeSynSentFolded
