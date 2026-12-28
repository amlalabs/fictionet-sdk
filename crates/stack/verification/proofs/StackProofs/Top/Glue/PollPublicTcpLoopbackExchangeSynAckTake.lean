import TcpLayer.Top.Answers.NothingToSend
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckDecode
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynTxFields
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynRoute
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev loopbackNet : fictionet_proto_tcp.segment.Network :=
  .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

private theorem synAckHostRows (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) :
    p2.ss2.tcp.host.rows = loopbackTwoTcpRows p2.synAckTx.serverAfter p1.synTx.rowAfter := by
  rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq]

private theorem synAckHostClock (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) :
    p2.ss2.tcp.host.clock = 0#u64 := by
  rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]
  exact opened.hostClock

private theorem synAckFind (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) :
    Tcp.find_for vecTcpMemory p2.ss2.tcp.host loopbackNet serverPort clientPort =
      ok (some 1#usize) :=
  loopback_find_for_syn_ack _ _ _ _ _ (synAckHostRows p2) hPortsNe
    p2.synAckTx.afterState p2.synAckTx.afterEnds p1.synTx.afterState p1.synTx.afterEnds

private theorem synAckPayload (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes : Slice U8) (hBytes : bytes.val = p2.synAckFrame.val.drop 20) :
    TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackNet)
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32) := by
  rw [hBytes, ipv4_encodes_drop20_eq_payload p2.synAckFrame p2.ipDatagram
    p2.ipv4Encodes p2.ipIhl, p2.ipPayloadSynAck]

private theorem synAckPayloadLength (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes : Slice U8) (payload : bytes.val = p2.synAckFrame.val.drop 20) :
    bytes.length = 32 := by
  change bytes.val.length = 32
  rw [payload, List.length_drop]
  exact congrArg (fun n : Nat => n - 20) p2.frameLen

private theorem synAckTakeAtDeviceMtu
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) (bytes : Slice U8)
    (payload : bytes.val = p2.synAckFrame.val.drop 20)
    (host3 : AppVecTcpHost)
    (takeGeneral :
      Tcp.take_general vecTcpMemory p2.ss2.tcp.host loopbackNet bytes .Taken false 0#u64 =
        ok (.Row 1#usize, host3)) :
    Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host loopbackNet bytes .Taken false 0#u64 1500#u32 =
      ok (.Row 1#usize, host3) := by
  obtain ⟨decoded, sg, byte13, decode, src, dst, _, _, _, _, _, _, _, _, _, segment,
    _, _, segmentFlags, _, _, _, flags, syn⟩ :=
    loopback_syn_ack_decode_and_seg serverPort clientPort p2.synAckTx.srvIss32
      p2.synAckTx.cliAck32 bytes (synAckPayloadLength p2 bytes payload)
      (synAckPayload p2 bytes payload)
  have clock := loopback_step_clock_zero p2.ss2.tcp.host (synAckHostClock p2)
  have quiet : ∀ tick host d s,
        Tcp.step_clock vecTcpMemory p2.ss2.tcp.host 0#u64 = ok (tick, host) →
        fictionet_proto_tcp.segment.decode_received loopbackNet bytes = ok (.Ok d) →
        arrive.seg_of d (Slice.len bytes) = ok s →
        TcpLayerArriveSynMtu.SynQuiet vecTcpMemory host loopbackNet d s tick := by
    intro tick host d s hClock hDecode hSegment
    rw [clock] at hClock
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hClock)
    rw [decode] at hDecode
    cases Result.ok_injective hDecode
    rw [segment] at hSegment
    cases Result.ok_injective hSegment
    refine ⟨by rw [segmentFlags]; unfold arrive.ACK arrive.SYN; decide,
      1#usize, p1.synTx.rowAfter, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [src, dst]; exact synAckFind p2
    · rw [synAckHostRows p2, loopback_row_at]; rfl
    · rw [p1.synTx.afterState]; intro h; cases h
    · rw [p1.synTx.afterState]; intro h; cases h
    · rw [p1.synTx.afterState]; intro h; cases h
    · rw [p1.synTx.afterWake]; decide
    · rw [p1.synTx.afterTwAtFar]; simp
  rw [TcpEffect.Tcp.take_with_mtu_general vecTcpMemory p2.ss2.tcp.host loopbackNet bytes
    .Taken false 0#u64 1500#u32 (by decide) (Or.inr ⟨byte13, flags, syn⟩)]
  exact TcpLayerTakeGeneral.of_run_with_mtu vecTcpMemory
    (TcpLayerArriveSynMtu.run_syn_quiet vecTcpStorageLaws quiet
      (TcpLayerTakeGeneral.to_run vecTcpMemory takeGeneral))

private theorem synAckNotIgnored :
    syn_ignored (arrive.SYN ||| arrive.ACK) .Taken loopbackNet = ok false := by
  have hSr24 : (bareIpLoopbackCidr.address >>> 24#i32) = ok 192#u32 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
    have hEq : v = 192#u32 := UScalar.eq_of_val_eq (by
      rw [hvv, show (24#i32 : I32).toNat = 24 by decide]; unfold bareIpLoopbackCidr; decide)
    rwa [hEq] at hv
  have hSr28 : (bareIpLoopbackCidr.address >>> 28#i32) = ok 12#u32 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
    have hEq : v = 12#u32 := UScalar.eq_of_val_eq (by
      rw [hvv, show (28#i32 : I32).toNat = 28 by decide]; unfold bareIpLoopbackCidr; decide)
    rwa [hEq] at hv
  have hFromTo : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes bareIpLoopbackCidr.address) =
      bareIpLoopbackCidr.address := AddressOctets.u32_from_to bareIpLoopbackCidr.address
  have hNotGrp : fictionet_core.endpoints.Address.is_group
      (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) = ok false := by
    unfold fictionet_core.endpoints.Address.is_group
    simp only [lift, Std.bind_ok, hFromTo, hSr28, show ¬ (12#u32 : U32) = 14#u32 by decide, ↓reduceIte]
    have hNeMax : decide (bareIpLoopbackCidr.address = core.num.U32.MAX) = false := by
      unfold bareIpLoopbackCidr core.num.U32.MAX U32.rMax; decide
    rw [hNeMax]
  rw [TcpEffect.syn_ignored_eq]
  have hHasS : arrive.has (arrive.SYN ||| arrive.ACK) arrive.SYN = ok true := by
    simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl
  rw [hHasS, Std.bind_ok, ite_eq_left rfl, TcpEffect.syn_ignored_at_eq]
  have hAddrV4 : fictionet_core.addresses.Address.v4 bareIpLoopbackCidr.address =
      ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) := by
    simp [fictionet_core.addresses.Address.v4, lift]
  unfold loopbackNet addresses_of syn_source_unspecified
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hAddrV4, hSr24,
    show decide ((192#u32 : U32) = 0#u32) = false by decide]
  change (do
    let b2 ← fictionet_core.endpoints.Address.is_group (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))
    let b3 ← fictionet_core.endpoints.Address.is_group (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))
    ok ((false || b2) || b3)) = ok false
  rw [hNotGrp, Std.bind_ok, Std.bind_ok]; rfl

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Native SYN-ACK receipt with the additional row fields used by TCP output. -/
theorem bare_ip_loopback_take_syn_ack_with_output_fields
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes : Slice U8) (payload : bytes.val = p2.synAckFrame.val.drop 20) :
    ∃ (host3 : AppVecTcpHost) (clientAfter : LoopbackTcpRow),
      Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        bytes .Taken false 0#u64 1500#u32 = ok (.Row 1#usize, host3) ∧
      tcpRows.row host3.rows 1#usize = ok (some clientAfter) ∧
      tcpRows.row host3.rows 0#usize = ok (some p2.synAckTx.serverAfter) ∧
      clientAfter.incarnation.state = .Established ∧
      clientAfter.incarnation.ack_owed = true ∧
      clientAfter.incarnation.send.una = p1.synTx.next64 ∧
      clientAfter.incarnation.send.next = p1.synTx.next64 ∧
      clientAfter.incarnation.recv.next = p2.synAckTx.srvNext64 ∧
      clientAfter.incarnation.send.fin = .None ∧
      clientAfter.send_buffer.len = 0#usize ∧
      clientAfter.incarnation.send.iss = p1.synTx.iss64 ∧
      clientAfter.incarnation.send.max = p1.synTx.next64 ∧
      clientAfter.incarnation.ends =
        { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
          local_port := clientPort, remote_port := serverPort } ∧
      clientAfter.owes = true ∧
      clientAfter.incarnation.agreed.receive_shift.val ≤ 14 ∧
      clientAfter.recv_buffer = p1.synTx.rowAfter.recv_buffer ∧
      clientAfter.send_buffer = p1.synTx.rowAfter.send_buffer := by
  obtain ⟨decoded, sg, _, decode, src, dst, _, _, _, _, _, decodedMss, _, _, _, segment,
    segmentSeq, segmentAck, segmentFlags, _, text, stamps, _, _⟩ :=
    loopback_syn_ack_decode_and_seg serverPort clientPort p2.synAckTx.srvIss32
      p2.synAckTx.cliAck32 bytes (synAckPayloadLength p2 bytes payload)
      (synAckPayload p2 bytes payload)
  let host := p2.ss2.tcp.host
  let client := p1.synTx.rowAfter
  let ack := p1.synTx.next64
  let laws := TcpLayerTopInv.bufLaw vecTcpStorageLaws
  have ready := p1.synTx.receive_ready bytes (synAckPayloadLength p2 bytes payload)
  have slot : TcpLayerTopInv.SlotSome vecTcpMemory host 1#usize client :=
    ⟨2#usize, by rw [synAckHostRows p2]; exact loopback_row_count _ _, by decide,
      by rw [synAckHostRows p2, loopback_row_at]; rfl⟩
  have find : Tcp.find_for vecTcpMemory { host with clock := 0#u64 } loopbackNet
      decoded.fields.source_port decoded.fields.destination_port = ok (some 1#usize) := by
    have clocked : { host with clock := 0#u64 } = host := by
      rw [← synAckHostClock p2]
    rw [clocked, src, dst]; exact synAckFind p2
  have afterIss : client.send.iss.val < client.send.max.val := by
    change client.incarnation.send.iss.val < client.incarnation.send.max.val
    rw [p1.synTx.afterIss, p1.synTx.afterMax, p1.synTx.nextVal]; omega
  have clock : (0#u64 : U64).val = max (Machines.callTime 0#u64) host.clock.val := by
    rw [synAckHostClock p2]; decide
  have oldClock : client.now.val ≤ (0#u64 : U64).val := by rw [ready.now]
  have wake : ¬ (client.timers.wake ≤ 0#u64 ∧ client.timers.wake < seq.FAR) := by
    change ¬ (client.incarnation.timers.wake ≤ 0#u64 ∧ client.incarnation.timers.wake < seq.FAR)
    rw [p1.synTx.afterWake]; decide
  have tw : ¬ ((0#u64 : U64) = seq.FAR ∧ client.incarnation.tw_at_far = true) := by
    rw [p1.synTx.afterTwAtFar]; simp
  have unaBound : client.send.una.val < 2 ^ 62 := by
    change client.incarnation.send.una.val < 2 ^ 62
    rw [p1.synTx.afterUna, p1.synTx.issVal]
    have bound : p1.synTx.iss32.val < 2 ^ 32 := p1.synTx.iss32.hBounds
    have cycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    omega
  have ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true := by
    rw [segmentFlags]; unfold arrive.SYN arrive.ACK; decide
  have lifted : seq.lift_seq client.send.una sg.ack = ok ack := by
    change seq.lift_seq client.incarnation.send.una sg.ack = ok ack
    rw [p1.synTx.afterUna, segmentAck]
    exact loopback_lift_seq_succ _ _ _ _ p1.synTx.issVal
      p2.synAckTx.cliAckVal p1.synTx.nextVal
  have good : ((ack ≤ client.send.iss) || (ack > client.send.max)) = false := by
    change (decide (ack ≤ client.incarnation.send.iss) ||
      decide (ack > client.incarnation.send.max)) = false
    rw [p1.synTx.afterIss, p1.synTx.afterMax]
    have later : ¬ ack ≤ p1.synTx.iss64 := by
      change ¬ p1.synTx.next64.val ≤ p1.synTx.iss64.val
      rw [p1.synTx.nextVal]; omega
    simp [later, ack]
  have accepts : ((client.send.una < ack) && (ack ≤ client.send.max)) = true := by
    change (decide (client.incarnation.send.una < ack) &&
      decide (ack ≤ client.incarnation.send.max)) = true
    rw [p1.synTx.afterUna, p1.synTx.afterMax]
    have later : p1.synTx.iss64 < ack := by
      change p1.synTx.iss64.val < p1.synTx.next64.val
      rw [p1.synTx.nextVal]; omega
    simp [later, ack]
  have echo : TcpEffect.echoesUnsent { client with now := 0#u64 } sg.stamps = false := by
    simp [stamps, TcpEffect.echoesUnsent, TcpEffect.echoesUnsentAt]
  have rst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
    rw [segmentFlags]; unfold arrive.SYN arrive.ACK arrive.RST; decide
  have syn : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by
    rw [segmentFlags]; unfold arrive.SYN arrive.ACK; decide
  have bare : ((((sg.flags &&& arrive.URG) != 0#u8) || (sg.text > 0#usize)) ||
      ((sg.flags &&& arrive.FIN) != 0#u8)) = false := by
    rw [segmentFlags, text]; unfold arrive.SYN arrive.ACK arrive.URG arrive.FIN; decide
  have mss : arrive.Conn.send_mss_for bRef bMut eRef eMut { client with now := 0#u64, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 1460#u64 := by
    rw [TcpEffect.send_mss_for_eq, stamps, decodedMss]
    change ok (TcpEffect.sendMssFor client (some 1460#u16) false) = _
    unfold TcpEffect.sendMssFor TcpEffect.sendMssOptions TcpEffect.sendMssPeer
    rw [ready.receiveMss, ready.pathMss]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val]
    unfold TcpEffect.flooredSendMss TcpEffect.lesser TcpEffect.greater conn.MIN_SEND_MSS seq.FAR
      core.num.U64.MAX U64.rMax
    decide
  have shift : client.agreed.receive_shift.val ≤ 14 := by
    change client.incarnation.agreed.receive_shift.val ≤ 14
    rw [ready.receiveShift]; decide
  have buf : client.recv_buffer.len.val ≤ (laws.view client.recv_buffer.storage).length := by
    rw [ready.recvBufLen]; exact Nat.zero_le _
  have limit : client.send.max.val ≤ seq.LIMIT.val := by
    change client.incarnation.send.max.val ≤ _
    rw [p1.synTx.afterMax, p1.synTx.nextVal, p1.synTx.issVal, seq.CYCLE_val, seq.LIMIT_val]
    have bound : p1.synTx.iss32.val < 2 ^ 32 := p1.synTx.iss32.hBounds
    omega
  have table := TcpLayerTopCloseArriveAckSpec.TableAnswers.of_wf
    ((loopback_syn_tx_row_after_fields opened p1.synTx).emptyFlight _ _ _ _) limit
  have ignored : syn_ignored sg.flags .Taken loopbackNet = ok false := by
    rw [segmentFlags]; exact synAckNotIgnored
  obtain ⟨after, rows, rowRun, general, _, clientAt, others⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.take_general_synSent_synAck_bare
      vecTcpMemory vecTcpStorageLaws laws host loopbackNet bytes .Taken false 0#u64
      decode segment ignored find slot p1.synTx.afterState afterIss clock oldClock wake tw unaBound
      ackSet lifted good echo accepts rst syn mss (by decide) shift ready.rttValid ready.rttBounded table buf bare
  let host3 : AppVecTcpHost := { host with
      clock := 0#u64
      rows := rows
      reports_owed := after.reports.pending || (client.reports.pending || host.reports_owed)
      advice_owed := client.retrans.negative_advice_owed || host.advice_owed }
  have received := synAckTakeAtDeviceMtu p2 bytes payload host3 general
  have serverAt : tcpRows.row rows 0#usize = ok (some p2.synAckTx.serverAfter) := by
    rw [others 0#usize (by decide), synAckHostRows p2, loopback_row_at]; rfl
  have room : ∀ v, arrive.Conn.send_mss_for bRef bMut eRef eMut
      { client with now := 0#u64, owes := true } decoded.options.mss
      (core.option.Option.is_some sg.stamps) = ok v → v ≠ 0#u64 := by
    intro v call; rw [mss] at call; cases Result.ok_injective call; decide
  obtain ⟨_, heardRow, agreedRow, masked, acked, offered, irs, nxt, a1, next, heard,
    irsVal, nxtVal, agree, mask, liftedAgain, nextEq, ackedRun, offeredRun, afterOffered⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.arrive_syn_sent_synAck_steps bRef bMut eRef eMut
      { client with now := 0#u64 } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes client.agreed.receive_shift ack ackSet lifted
      good echo accepts rst syn room rowRun
  rw [bare] at afterOffered
  change after = offered at afterOffered
  obtain ⟨_, _, state, send, recv, owesAck, _, owes, _, _, _, _, _, receiveShift,
    ends, _, recvBuf, sendBuf, _, _, _, _⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts bRef bMut eRef eMut
      { client with now := 0#u64 } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg client.agreed.receive_shift ack shift lifted
      heard agree mask liftedAgain nextEq ackedRun offeredRun
  have una : offered.incarnation.send.una = p1.synTx.next64 := by rw [send]
  have snext : offered.incarnation.send.next = p1.synTx.next64 := by
    rw [send]
    change (if client.incarnation.send.next < ack then ack else client.incarnation.send.next) = ack
    rw [p1.synTx.afterNext]; simp [ack]
  have rnext : offered.incarnation.recv.next = p2.synAckTx.srvNext64 := by
    rw [recv]
    apply UScalar.eq_of_val_eq
    rw [nxtVal, irsVal, segmentSeq, p2.synAckTx.srvNextVal, p2.synAckTx.srvIssVal]
  have fin : offered.incarnation.send.fin = .None := by
    rw [send]; exact ready.sendFin
  have sendEmpty : offered.send_buffer.len = 0#usize := by
    rw [sendBuf]; exact ready.sendBufLen
  have iss : offered.incarnation.send.iss = p1.synTx.iss64 := by
    rw [send]
    exact p1.synTx.afterIss
  have maximum : offered.incarnation.send.max = p1.synTx.next64 := by
    rw [send]
    exact p1.synTx.afterMax
  rw [TcpLayerAnswers.no_wait_row (afterOffered ▸ sendEmpty) (.of_none (afterOffered ▸ fin))] at clientAt
  exact ⟨host3, after, received, clientAt, serverAt, afterOffered ▸ state, afterOffered ▸ owesAck,
    afterOffered ▸ una, afterOffered ▸ snext, afterOffered ▸ rnext, afterOffered ▸ fin,
    afterOffered ▸ sendEmpty, afterOffered ▸ iss, afterOffered ▸ maximum,
    afterOffered ▸ ends.trans p1.synTx.afterEnds, afterOffered ▸ owes,
    afterOffered ▸ receiveShift, afterOffered ▸ recvBuf, afterOffered ▸ sendBuf⟩

/-- The TCP call used to receive the bare-IP SYN-ACK emitted by the second poll.
It updates the reached client slot and leaves the reached server slot intact. -/
theorem bare_ip_loopback_take_syn_ack
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes : Slice U8) (payload : bytes.val = p2.synAckFrame.val.drop 20) :
    ∃ (host3 : AppVecTcpHost) (clientAfter : LoopbackTcpRow),
      Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        bytes .Taken false 0#u64 1500#u32 = ok (.Row 1#usize, host3) ∧
      tcpRows.row host3.rows 1#usize = ok (some clientAfter) ∧
      tcpRows.row host3.rows 0#usize = ok (some p2.synAckTx.serverAfter) ∧
      clientAfter.incarnation.state = .Established ∧
      clientAfter.incarnation.ack_owed = true ∧
      clientAfter.incarnation.send.una = p1.synTx.next64 ∧
      clientAfter.incarnation.send.next = p1.synTx.next64 ∧
      clientAfter.incarnation.recv.next = p2.synAckTx.srvNext64 ∧
      clientAfter.incarnation.send.fin = .None ∧
      clientAfter.send_buffer.len = 0#usize := by
  obtain ⟨host, client, take, clientRow, serverRow, state, ack, una, next, recv, fin, empty, _⟩ :=
    bare_ip_loopback_take_syn_ack_with_output_fields p2 bytes payload
  exact ⟨host, client, take, clientRow, serverRow, state, ack, una, next, recv, fin, empty⟩

#print axioms bare_ip_loopback_take_syn_ack_with_output_fields
#print axioms bare_ip_loopback_take_syn_ack

end StackGlue.Poll
