import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReceiveOpen
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFirstPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import TcpLayer.Lemmas.Data.General.Go.Host.Take.TakeGeneralGoRow
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import StackProofs.Lemmas.StandardMessages

/-! # Native row-zero TCP and public ingress for the exact emitted FIN -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem open_fin_general (row : LoopbackTcpRow) {room : Nat} (ready : LoopbackFinReceiveReady row room)
    (localFin : row.incarnation.send.fin = .None)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (noSack : decoded.options.sack_len = 0#u8) (flags : seg.flags = arrive.ACK ||| arrive.FIN)
    (offers : Bool) :
    arrive.Conn.arrive_open_with bRef bMut eRef eMut row decoded seg bytes false offers =
      arrive.Conn.arrive_open_general_with bRef bMut eRef eMut row seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false := by
  have notTw : row.incarnation.state ≠ .TimeWait := by rw [ready.state]; intro h; cases h
  have notSyn : row.incarnation.state ≠ .SynReceived := by rw [ready.state]; intro h; cases h
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec bRef bMut eRef eMut row decoded seg bytes
    false offers notTw (Or.inl notSyn)]
  simp only [noSack, show ¬ ((0#u8 : U8) > 0#u8) by decide, decide_false,
    Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [TcpEffect.arrive_open_eq, ready.state, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [lift, Std.bind_ok]
  obtain ⟨seqWire, seqCall, _⟩ := TcpEffect.wire_exists row.incarnation.recv.next
  rw [seqCall, Std.bind_ok, localFin, ready.idle, ready.stamps]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have eta : ({ row with
      incarnation.state := .Established
      incarnation.idle := .Off
      incarnation.agreed.stamps := .Off
      incarnation.send.fin := .None } : LoopbackTcpRow) = row := by
    rw [← ready.state, ← ready.idle, ← ready.stamps, ← localFin]
  have noRst : arrive.has seg.flags arrive.RST = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq, arrive.RST_eq]
    rfl
  have noPaws : arrive.Conn.paws_rejects_fields bRef bMut eRef eMut row seg.flags seg.stamps = ok false :=
    (paws_rejects_fields_effect bRef bMut eRef eMut row seg.flags seg.stamps false).2 (.off noRst ready.stamps)
  rw [eta, noPaws, Std.bind_ok]
  have noPrediction : (seg.flags &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG |||
      arrive.ECE ||| arrive.CWR ||| arrive.ACK)) ≠ arrive.ACK := by
    rw [flags, arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]
    decide
  simp only [noPrediction, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact arrive_open_general_eq bRef bMut eRef eMut row seg bytes

private def finRowCount : Option LoopbackTcpRow → Usize
  | none => 2#usize
  | some _ => 3#usize

private theorem vec_count (rows : alloc.vec.Vec LoopbackTcpRow) : tcpRows.count rows = ok rows.slice.len := by
  change layer.Rows.Blanket.count (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) rows = _
  unfold layer.Rows.Blanket.count
  rw [show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref rows = ok rows.slice from rfl,
    Std.bind_ok]

private theorem vec_rows_len (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    (loopbackTcpRowsOf r0 r1 extra).slice.val.length ≤ 3 := by
  cases extra
  · exact Nat.le_succ 2
  · exact Nat.le_refl 3

private theorem updated_server_rows (before after : alloc.vec.Vec LoopbackTcpRow)
    (server client serverAfter : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : before = loopbackTcpRowsOf server client extra)
    (sameCount : tcpRows.count after = tcpRows.count before)
    (slot0 : tcpRows.row after 0#usize = ok (some serverAfter))
    (others : ∀ i, i ≠ 0#usize → tcpRows.row after i = tcpRows.row before i) :
    after = loopbackTcpRowsOf serverAfter client extra := by
  have count : after.slice.val.length = before.slice.val.length := by
    rw [vec_count, vec_count] at sameCount
    have h := congrArg UScalar.val (Library.ok_inj sameCount)
    simpa only [Slice.len_val] using h
  have h0 := slot0
  rw [loopback_vec_row] at h0
  have slot1 := others 1#usize (by decide)
  have slot2 := others 2#usize (by decide)
  rw [rows, loopback_vec_row, loopback_vec_row] at slot1 slot2
  apply congrArg alloc.vec.Vec.mk
  apply Slice.ext
  apply List.ext_getElem?
  intro i
  rcases i with _ | _ | _ | k
  · have eq : after.slice.val[0]? = some serverAfter := Library.ok_inj h0
    rw [eq]
    cases extra <;> rfl
  · have eq : after.slice.val[1]? = (loopbackTcpRowsOf server client extra).slice.val[1]? :=
      Library.ok_inj slot1
    rw [eq]
    cases extra <;> rfl
  · have eq : after.slice.val[2]? = (loopbackTcpRowsOf server client extra).slice.val[2]? :=
      Library.ok_inj slot2
    rw [eq]
    cases extra <;> rfl
  · have beforeLen := vec_rows_len server client extra
    rw [← rows] at beforeLen
    have afterLen := count.trans_le beforeLen
    have target := vec_rows_len serverAfter client extra
    change after.slice.val[k + 3]? = (loopbackTcpRowsOf serverAfter client extra).slice.val[k + 3]?
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The exact native host changes after the first peer FIN. -/
def loopbackPeerFinHost (host : AppVecTcpHost) (server serverAfter client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) : AppVecTcpHost :=
  { host with
    clock := server.now
    rows := loopbackTcpRowsOf serverAfter client extra
    reports_owed := host.reports_owed || server.reports.pending || serverAfter.reports.pending
    advice_owed := host.advice_owed || server.retrans.negative_advice_owed }

/-- Decode and deliver the exact emitted FIN to the selected established
server. Its FIN flag selects the native general path, which writes row zero
and leaves the original client and optional listener untouched. -/
theorem loopback_native_take_peer_fin_with_readback
    (host : AppVecTcpHost) (server client sentFrom : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    {room : Nat} (ready : LoopbackFinReceiveReady server room) (localFin : server.incarnation.send.fin = .None)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (now : server.now = 0#u64)
    (wake : 0#u64 < server.incarnation.timers.wake) (cookie : host.cookie_sent_at = none)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := sentFrom.incarnation.ends.remote_port
        remote_port := sentFrom.incarnation.ends.local_port })
    (bytes : Slice U8) (sequence acknowledgment : U32) (size : bytes.length = 20)
    (sequenceAt : seq.wire server.incarnation.recv.next = ok sequence)
    (acknowledgmentAt : seq.wire server.incarnation.send.una = ok acknowledgment)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoing sentFrom sequence acknowledgment) [] [])) :
    ∃ after, LoopbackFinReceived server after ∧ LoopbackFinOpenReadback server after ∧
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, loopbackPeerFinHost host server after client extra) := by
  obtain ⟨wire⟩ := loopback_native_fin_receive_wire sentFrom sequence acknowledgment bytes size encoded
  obtain ⟨after, nativeRow, actual, readback⟩ := loopback_native_receive_open_fin_with_readback server ready bytes wire.seg
    (Array.repeat 4#usize { left := 0#u32, right := 0#u32 })
    (sequenceAt.trans (congrArg Result.ok wire.segSequence.symm))
    (acknowledgmentAt.trans (congrArg Result.ok wire.segAck.symm)) wire.segFlags wire.segEmpty wire.segWindow
  refine ⟨after, actual, readback, ?_⟩
  have select : Tcp.find_for vecTcpMemory host loopbackFinalAckNet
      wire.decoded.fields.source_port wire.decoded.fields.destination_port = ok (some 0#usize) := by
    rw [wire.decodedSource, wire.decodedDestination]
    exact loopback_echo_find_server host server client extra rows ready.state ends
  have atZero : TcpLayerTopInv.SlotSome vecTcpMemory host 0#usize server := by
    refine ⟨finRowCount extra, ?_, ?_, ?_⟩
    · change tcpRows.count host.rows = ok (finRowCount extra)
      rw [rows]
      exact loopbackTcpRowsOf_count server client extra
    · cases extra
      · exact (by decide : (0#usize : Usize).val < (2#usize : Usize).val)
      · exact (by decide : (0#usize : Usize).val < (3#usize : Usize).val)
    · rw [rows]
      exact loopbackTcpRowsOf_row0 _ _ _
  have keep : syn_ignored wire.seg.flags .Taken loopbackFinalAckNet = ok false := by
    rw [syn_ignored_eq, TcpLayerHas.has_eq, wire.segFlags, arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq, Std.bind_ok]
    rfl
  have nowEq : server.now.val = max (Machines.callTime 0#u64) host.clock.val := by rw [now, clock]; rfl
  have notDue : ((server.incarnation.timers.wake ≤ server.now) && (server.incarnation.timers.wake < seq.FAR)) = false := by
    rw [now]
    simp [not_le_of_gt wake]
  have notFar : ((server.now = seq.FAR) && server.incarnation.tw_at_far) = false := by
    rw [now]
    have different : (0#u64 : U64) ≠ seq.FAR := by
      intro eq
      have v := congrArg UScalar.val eq
      rw [seq.FAR_val] at v
      contradiction
    simp [different]
  obtain ⟨rowsAfter, general, count, at0, other⟩ :=
    TcpLayerTopDataGeneralGoHost.take_general_go_row vecTcpMemory vecTcpStorageLaws host
      loopbackFinalAckNet bytes .Taken false 0#u64 wire.decode wire.segment keep select atZero ready.state
      nowEq notDue notFar (open_fin_general server ready localFin wire.decoded wire.seg bytes wire.decodedSack wire.segFlags)
      nativeRow
  rw [TcpLayerAnswers.no_wait_row ((congrArg ring.Ring.len actual.sendRing).trans ready.sendEmpty)
    (.of_none (readback.fin.trans localFin))] at at0
  have table := updated_server_rows host.rows rowsAfter server client after extra rows count at0 other
  rw [table] at general
  have length : Slice.len bytes = 20#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [length]
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    decide
  have noSyn : (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8 := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  have noFast : (arrive.ACK ||| arrive.FIN) &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK) ≠
      arrive.ACK := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq, arrive.RST_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq]
    decide
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
    TcpLayerTakeWithCe.take_with_ce_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerFlow.take_eq_takeWith]
  unfold TcpLayerFlow.takeWith TcpLayerFlow.takeAfterClock
  simp only [loopback_step_clock_zero host clock, Std.bind_ok, lift, length, le_refl, ↓reduceIte,
    wire.ports, wire.sourceShift, wire.source, wire.destination, wire.sequence, wire.acknowledgment,
    wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags, wire.window,
    wire.sum, loopback_echo_header_size, noFast]
  exact general

/-- The actual IP/bare device receives the one exact queued FIN with the
native writeback established above. -/
theorem bare_ip_loopback_tcp_peer_fin_ingress_with_readback
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {handle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (first : LoopbackTcpFirstClosePoll ifc ss handle server client extra)
    {room : Nat} (ready : LoopbackFinReceiveReady server room) (localFin : server.incarnation.send.fin = .None)
    (clock : first.socketsAfter.tcp.host.clock = 0#u64) (now : server.now = 0#u64)
    (wake : 0#u64 < server.incarnation.timers.wake)
    (cookie : first.socketsAfter.tcp.host.cookie_sent_at = none)
    (net : client.incarnation.ends.network = loopbackFinalAckNet)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := client.incarnation.ends.remote_port
        remote_port := client.incarnation.ends.local_port })
    (sequenceAt : seq.wire server.incarnation.recv.next = ok first.sequence)
    (acknowledgmentAt : seq.wire server.incarnation.send.una = ok first.acknowledgment)
    (count : first.socketsAfter.tcp.count ≠ 0#usize) :
    ∃ after : LoopbackTcpRow, LoopbackFinReceived server after ∧ LoopbackFinOpenReadback server after ∧
      let nativeHost := loopbackPeerFinHost first.socketsAfter.tcp.host server after first.sent extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        first.ifcAfter loopbackZeroInstant ⟨[first.frame], none⟩ (tableClocked first.socketsAfter 0#u64) =
          ok (true, first.ifcAfter, ⟨[], none⟩, { first.socketsAfter with
            tcp := { first.socketsAfter.tcp with host := nativeHost, now := 0#u64, due_at := 0#u64, input := true, touched := true }
            arrived_changed := true }) := by
  have bound : (first.frame.val.drop 20).length ≤ Usize.max :=
    Nat.le_trans (by rw [List.length_drop]; omega) first.frame.length_ineq
  let bytes : Slice U8 := Slice.from (first.frame.val.drop 20) bound
  have bytesVal : bytes.val = first.frame.val.drop 20 := Slice.from_val _ _
  have size : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [bytesVal, List.length_drop, show first.frame.val.length = 40 from first.frameLength]
  have encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoing client first.sequence first.acknowledgment) [] []) := by
    rw [bytesVal, ipv4_encodes_drop20_eq_payload first.frame first.datagram first.ipv4 first.ihl]
    rw [← net]
    exact first.payload
  obtain ⟨after, result, readback, take⟩ := loopback_native_take_peer_fin_with_readback first.socketsAfter.tcp.host
    server first.sent client extra ready localFin first.rows clock now wake cookie ends
    bytes first.sequence first.acknowledgment size sequenceAt acknowledgmentAt encoded
  refine ⟨after, result, readback, ?_⟩
  apply bare_ip_loopback_receive_one_tcp_frame first.ifcAfter (tableClocked first.socketsAfter 0#u64) first.frame first.datagram
    (.Row 0#usize) _ first.quiet count (by rw [first.frameLength]; decide) (by rw [first.frameLength]; decide)
    first.ipv4 first.ihl (first.total.trans first.frameLength.symm) first.tos first.mf first.offset first.protocol
    first.source first.destination
  intro seg val
  have same : seg = bytes := by
    apply Slice.ext
    exact val.trans bytesVal.symm
  rwa [same]

/-- Decode and deliver the exact emitted FIN to the selected established
server. Its FIN flag selects the native general path, which writes row zero
and leaves the original client and optional listener untouched. -/
theorem loopback_native_take_peer_fin
    (host : AppVecTcpHost) (server client sentFrom : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    {room : Nat} (ready : LoopbackFinReceiveReady server room) (localFin : server.incarnation.send.fin = .None)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (now : server.now = 0#u64)
    (wake : 0#u64 < server.incarnation.timers.wake) (cookie : host.cookie_sent_at = none)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := sentFrom.incarnation.ends.remote_port
        remote_port := sentFrom.incarnation.ends.local_port })
    (bytes : Slice U8) (sequence acknowledgment : U32) (size : bytes.length = 20)
    (sequenceAt : seq.wire server.incarnation.recv.next = ok sequence)
    (acknowledgmentAt : seq.wire server.incarnation.send.una = ok acknowledgment)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoing sentFrom sequence acknowledgment) [] [])) :
    ∃ after, LoopbackFinReceived server after ∧
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, loopbackPeerFinHost host server after client extra) := by
  obtain ⟨after, fields, _, run⟩ := loopback_native_take_peer_fin_with_readback host server client
    sentFrom extra ready localFin rows clock now wake cookie ends bytes sequence acknowledgment size
    sequenceAt acknowledgmentAt encoded
  exact ⟨after, fields, run⟩

/-- The actual IP/bare device receives the one exact queued FIN with the
native writeback established above. -/
theorem bare_ip_loopback_tcp_peer_fin_ingress
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {handle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (first : LoopbackTcpFirstClosePoll ifc ss handle server client extra)
    {room : Nat} (ready : LoopbackFinReceiveReady server room) (localFin : server.incarnation.send.fin = .None)
    (clock : first.socketsAfter.tcp.host.clock = 0#u64) (now : server.now = 0#u64)
    (wake : 0#u64 < server.incarnation.timers.wake)
    (cookie : first.socketsAfter.tcp.host.cookie_sent_at = none)
    (net : client.incarnation.ends.network = loopbackFinalAckNet)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := client.incarnation.ends.remote_port
        remote_port := client.incarnation.ends.local_port })
    (sequenceAt : seq.wire server.incarnation.recv.next = ok first.sequence)
    (acknowledgmentAt : seq.wire server.incarnation.send.una = ok first.acknowledgment)
    (count : first.socketsAfter.tcp.count ≠ 0#usize) :
    ∃ after : LoopbackTcpRow, LoopbackFinReceived server after ∧
      let nativeHost := loopbackPeerFinHost first.socketsAfter.tcp.host server after first.sent extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        first.ifcAfter loopbackZeroInstant ⟨[first.frame], none⟩ (tableClocked first.socketsAfter 0#u64) =
          ok (true, first.ifcAfter, ⟨[], none⟩, { first.socketsAfter with
            tcp := { first.socketsAfter.tcp with host := nativeHost, now := 0#u64, due_at := 0#u64, input := true, touched := true }
            arrived_changed := true }) := by
  obtain ⟨after, fields, _, run⟩ := bare_ip_loopback_tcp_peer_fin_ingress_with_readback first
    ready localFin clock now wake cookie net ends sequenceAt acknowledgmentAt count
  exact ⟨after, fields, run⟩

#print axioms loopback_native_take_peer_fin_with_readback
#print axioms bare_ip_loopback_tcp_peer_fin_ingress_with_readback
#print axioms loopback_native_take_peer_fin
#print axioms bare_ip_loopback_tcp_peer_fin_ingress

end StackGlue.Poll
