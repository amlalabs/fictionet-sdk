import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseReceiveOpen
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinTakeCommon
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFirstPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import TcpLayer.Lemmas.Data.General.Go.Host.Take.TakeGeneralGoRow
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import StackProofs.Lemmas.StandardMessages

/-! # Native row-one TCP and public ingress for the exact reverse FIN -/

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

private theorem open_reverse_fin_general (row : LoopbackTcpRow) {window : U16}
    (ready : LoopbackReverseFinReceiveReady row window)
    (finPosition : U64) (localFin : row.incarnation.send.fin = .Sent finPosition)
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
      incarnation.state := .FinWait2
      incarnation.idle := .Off
      incarnation.agreed.stamps := .Off
      incarnation.send.fin := .Sent finPosition } : LoopbackTcpRow) = row := by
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

private theorem updated_client_rows (before after : alloc.vec.Vec LoopbackTcpRow)
    (server client clientAfter : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : before = loopbackTcpRowsOf server client extra)
    (sameCount : tcpRows.count after = tcpRows.count before)
    (slot1 : tcpRows.row after 1#usize = ok (some clientAfter))
    (others : ∀ i, i ≠ 1#usize → tcpRows.row after i = tcpRows.row before i) :
    after = loopbackTcpRowsOf server clientAfter extra := by
  have count : after.slice.val.length = before.slice.val.length := by
    rw [vec_count, vec_count] at sameCount
    have h := congrArg UScalar.val (Library.ok_inj sameCount)
    simpa only [Slice.len_val] using h
  have native1 := slot1
  rw [loopback_vec_row] at native1
  have slot0 := others 0#usize (by decide)
  have slot2 := others 2#usize (by decide)
  rw [rows, loopback_vec_row, loopback_vec_row] at slot0 slot2
  apply congrArg alloc.vec.Vec.mk
  apply Slice.ext
  apply List.ext_getElem?
  intro i
  rcases i with _ | _ | _ | k
  · have eq : after.slice.val[0]? = (loopbackTcpRowsOf server client extra).slice.val[0]? :=
      Library.ok_inj slot0
    rw [eq]
    cases extra <;> rfl
  · have eq : after.slice.val[1]? = some clientAfter := Library.ok_inj native1
    rw [eq]
    cases extra <;> rfl
  · have eq : after.slice.val[2]? = (loopbackTcpRowsOf server client extra).slice.val[2]? :=
      Library.ok_inj slot2
    rw [eq]
    cases extra <;> rfl
  · have beforeLen := vec_rows_len server client extra
    rw [← rows] at beforeLen
    have afterLen := count.trans_le beforeLen
    have target := vec_rows_len server clientAfter extra
    change after.slice.val[k + 3]? = (loopbackTcpRowsOf server clientAfter extra).slice.val[k + 3]?
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem loopback_reverse_fin_find_client (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) {serverPort clientPort : U16}
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : client.incarnation.state = .FinWait2)
    (ends : client.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := clientPort, remote_port := serverPort })
    (serverLocal : server.incarnation.ends.local_port = serverPort)
    (portsNe : serverPort ≠ clientPort) :
    Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      serverPort clientPort = ok (some 1#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
    (some 1#usize)).mpr ?_
  refine ⟨_, by rw [rows]; exact loopbackTcpRowsOf_count _ _ _, ?_⟩
  refine TcpLayerFindFor.Picks.connection (i := 1#usize) (by cases extra <;> simp) ?_ ?_
  · refine Or.inr ⟨client, by rw [rows]; exact loopbackTcpRowsOf_row1 _ _ _, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp
  · intro j hj
    have zero : j = 0#usize := UScalar.eq_of_val_eq (by change j.val < 1 at hj; change j.val = 0; omega)
    subst zero
    obtain ⟨m, run, conn, listen⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec server
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
    have other : server.incarnation.ends.local_port ≠ clientPort := by rw [serverLocal]; exact portsNe
    have none : m = .No := by
      cases m with
      | Connection => exact absurd (conn.mp rfl).2.1 other
      | Listener => exact absurd (listen.mp rfl).2.1 other
      | No => rfl
    exact Or.inr (Or.inr ⟨server, by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _, by rw [run, none]⟩)

/-- The exact native host changes after the reverse FIN. -/
def loopbackReverseFinHost (host : AppVecTcpHost) (server client clientAfter : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) : AppVecTcpHost :=
  { host with
    clock := client.now
    rows := loopbackTcpRowsOf server clientAfter extra
    reports_owed := host.reports_owed || client.reports.pending || clientAfter.reports.pending
    advice_owed := host.advice_owed || client.retrans.negative_advice_owed }

/-- Decode and deliver the exact emitted reverse FIN to the selected client.
The native general path writes TimeWait to row one and preserves the server
in LastAck and any optional listener. -/
theorem loopback_native_take_reverse_fin_with_frame
    (host : AppVecTcpHost) (server client sentFrom : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    {window : U16} (ready : LoopbackReverseFinReceiveReady client window) (finPosition : U64)
    (localFin : client.incarnation.send.fin = .Sent finPosition)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (now : client.now = 0#u64)
    (wake : 0#u64 < client.incarnation.timers.wake) (cookie : host.cookie_sent_at = none)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := sentFrom.incarnation.ends.remote_port
        remote_port := sentFrom.incarnation.ends.local_port })
    (serverLocal : server.incarnation.ends.local_port = sentFrom.incarnation.ends.local_port)
    (portsNe : sentFrom.incarnation.ends.local_port ≠ sentFrom.incarnation.ends.remote_port)
    (bytes : Slice U8) (sequence acknowledgment : U32) (size : bytes.length = 20)
    (sequenceAt : seq.wire client.incarnation.recv.next = ok sequence)
    (acknowledgmentAt : seq.wire client.incarnation.send.una = ok acknowledgment)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow sentFrom sequence acknowledgment window) [] []))
    (opened : 0 < window.val := by decide) :
    ∃ after, LoopbackReverseFinReceived client after window ∧ LoopbackReverseFinTimers client after ∧
      LoopbackReverseFinRowFrame client after ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧
      after.incarnation.send.iss = client.incarnation.send.iss ∧
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, loopbackReverseFinHost host server client after extra) := by
  obtain ⟨wire⟩ := loopback_native_fin_receive_wire_window sentFrom sequence acknowledgment window bytes size encoded
  obtain ⟨after, nativeRow, actual, readback, frame, fin, iss⟩ := loopback_native_receive_reverse_fin_open_with_frame client ready bytes wire.seg
    (Array.repeat 4#usize { left := 0#u32, right := 0#u32 })
    (sequenceAt.trans (congrArg Result.ok wire.segSequence.symm))
    (acknowledgmentAt.trans (congrArg Result.ok wire.segAck.symm)) wire.segFlags wire.segEmpty wire.segWindow opened
  refine ⟨after, actual, readback, frame, fin, iss, ?_⟩
  have select : Tcp.find_for vecTcpMemory host loopbackFinalAckNet
      wire.decoded.fields.source_port wire.decoded.fields.destination_port = ok (some 1#usize) := by
    rw [wire.decodedSource, wire.decodedDestination]
    exact loopback_reverse_fin_find_client host server client extra rows ready.state ends serverLocal portsNe
  have atOne : TcpLayerTopInv.SlotSome vecTcpMemory host 1#usize client := by
    refine ⟨finRowCount extra, ?_, ?_, ?_⟩
    · change tcpRows.count host.rows = ok (finRowCount extra)
      rw [rows]
      exact loopbackTcpRowsOf_count server client extra
    · cases extra
      · exact (by decide : (1#usize : Usize).val < (2#usize : Usize).val)
      · exact (by decide : (1#usize : Usize).val < (3#usize : Usize).val)
    · rw [rows]
      exact loopbackTcpRowsOf_row1 _ _ _
  have keep : syn_ignored wire.seg.flags .Taken loopbackFinalAckNet = ok false := by
    rw [syn_ignored_eq, TcpLayerHas.has_eq, wire.segFlags, arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq, Std.bind_ok]
    rfl
  have nowEq : client.now.val = max (Machines.callTime 0#u64) host.clock.val := by rw [now, clock]; rfl
  have notDue : ((client.incarnation.timers.wake ≤ client.now) &&
      (client.incarnation.timers.wake < seq.FAR)) = false := by
    rw [now]
    simp [not_le_of_gt wake]
  have notFar : ((client.now = seq.FAR) && client.incarnation.tw_at_far) = false := by
    rw [now]
    have different : (0#u64 : U64) ≠ seq.FAR := by
      intro eq
      have v := congrArg UScalar.val eq
      rw [seq.FAR_val] at v
      contradiction
    simp [different]
  have tick : TcpLayerTopDataGeneralRowWith.rowTick bRef bMut eRef eMut client client.now = ok client := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    simp only [notDue, Bool.false_eq_true, ↓reduceIte, lt_irrefl]
  have rowReceive : arrive_row_with bRef bMut eRef eMut client host.key host.micros wire.decoded wire.seg bytes
      loopbackFinalAckNet wire.decoded.fields.source_port wire.decoded.fields.destination_port false
      (TcpEffect.rowSynOffer client wire.seg) client.now = ok (.None, after) := by
    rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec bRef bMut eRef eMut client client host.key
      wire.decoded wire.seg bytes loopbackFinalAckNet _ _ false (TcpEffect.rowSynOffer client wire.seg)
      client.now tick (Or.inr (Or.inr (Or.inr (Or.inl ready.state)))),
      open_reverse_fin_general client ready finPosition localFin wire.decoded wire.seg bytes wire.decodedSack
        wire.segFlags]
    exact TcpLayerAnswers.no_wait_answer nativeRow ((congrArg ring.Ring.len actual.sendRing).trans ready.sendEmpty)
      (by unfold TcpLayerAnswers.FinSent; rw [fin, actual.sendNext]; exact ready.finSent)
  obtain ⟨rowsAfter, general, count, at1, other⟩ :=
    loopback_take_general_write_closing_row vecTcpMemory vecTcpStorageLaws host loopbackFinalAckNet
      bytes .Taken false 0#u64 wire.decode wire.segment keep select atOne (Or.inr (Or.inl ready.state))
      nowEq notDue notFar rowReceive
  have table := updated_client_rows host.rows rowsAfter server client after extra rows count at1 other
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

theorem loopback_native_take_reverse_fin
    (host : AppVecTcpHost) (server client sentFrom : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    {window : U16} (ready : LoopbackReverseFinReceiveReady client window) (finPosition : U64)
    (localFin : client.incarnation.send.fin = .Sent finPosition)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (now : client.now = 0#u64)
    (wake : 0#u64 < client.incarnation.timers.wake) (cookie : host.cookie_sent_at = none)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := sentFrom.incarnation.ends.remote_port
        remote_port := sentFrom.incarnation.ends.local_port })
    (serverLocal : server.incarnation.ends.local_port = sentFrom.incarnation.ends.local_port)
    (portsNe : sentFrom.incarnation.ends.local_port ≠ sentFrom.incarnation.ends.remote_port)
    (bytes : Slice U8) (sequence acknowledgment : U32) (size : bytes.length = 20)
    (sequenceAt : seq.wire client.incarnation.recv.next = ok sequence)
    (acknowledgmentAt : seq.wire client.incarnation.send.una = ok acknowledgment)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow sentFrom sequence acknowledgment window) [] []))
    (opened : 0 < window.val := by decide) :
    ∃ after, LoopbackReverseFinReceived client after window ∧ LoopbackReverseFinTimers client after ∧
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, loopbackReverseFinHost host server client after extra) := by
  obtain ⟨after, received, timers, _, _, _, actual⟩ :=
    loopback_native_take_reverse_fin_with_frame host server client sentFrom extra ready finPosition localFin rows clock now
      wake cookie ends serverLocal portsNe bytes sequence acknowledgment size sequenceAt acknowledgmentAt encoded opened
  exact ⟨after, received, timers, actual⟩

/-- The exact third public close frame enters the original client and
returns its native TimeWait row at the fourth poll's ingress. -/
theorem bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets_with_frame
    (ifc : iface.InterfaceOf R0 MB0) (sockets : AppVecSockets) (packet : Slice U8)
    (datagram : FictionetSpec.Ip.Ipv4Datagram) (sequence acknowledgment : U32) {window : U16}
    (server sentServer client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (quiet : BareIpLoopbackStackQuiet ifc.stack)
    (rows : sockets.tcp.host.rows = loopbackTcpRowsOf sentServer client extra)
    (frameLength : packet.length = 40)
    (ipv4 : FictionetSpec.Ip.Ipv4Encodes datagram
      (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) packet.val))
    (ihl : datagram.header.ihl.toNat = 5) (total : datagram.header.totalLength.toNat = 40)
    (tos : datagram.header.tos.toNat = 0) (mf : datagram.header.mf = false)
    (offset : datagram.header.fragmentOffset.toNat = 0) (protocol : datagram.header.protocol.toNat = 6)
    (source : datagram.header.src.toNat = bareIpLoopbackCidr.address.val)
    (destination : datagram.header.dst.toNat = bareIpLoopbackCidr.address.val)
    (payload : datagram.payload = TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf server.incarnation.ends.network)
      (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow (loopbackServerCloseRow server)
        sequence acknowledgment window) [] []))
    (ready : LoopbackReverseFinReceiveReady client window)
    (finPosition : U64) (localFin : client.incarnation.send.fin = .Sent finPosition)
    (hostClock : sockets.tcp.host.clock = 0#u64) (now : client.now = 0#u64)
    (wake : 0#u64 < client.incarnation.timers.wake)
    (cookie : sockets.tcp.host.cookie_sent_at = none)
    (net : server.incarnation.ends.network = loopbackFinalAckNet)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := server.incarnation.ends.remote_port
        remote_port := server.incarnation.ends.local_port })
    (sentPort : sentServer.incarnation.ends.local_port = server.incarnation.ends.local_port)
    (portsNe : server.incarnation.ends.local_port ≠ server.incarnation.ends.remote_port)
    (sequenceAt : seq.wire client.incarnation.recv.next = ok sequence)
    (acknowledgmentAt : seq.wire client.incarnation.send.una = ok acknowledgment)
    (count : sockets.tcp.count ≠ 0#usize)
    (opened : 0 < window.val := by decide) :
    ∃ after, LoopbackReverseFinReceived client after window ∧ LoopbackReverseFinTimers client after ∧
      LoopbackReverseFinRowFrame client after ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧
      after.incarnation.send.iss = client.incarnation.send.iss ∧
      let nativeHost := loopbackReverseFinHost sockets.tcp.host sentServer client after extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        ifc loopbackZeroInstant ⟨[packet], none⟩ (tableClocked sockets 0#u64) =
          ok (true, ifc, ⟨[], none⟩, loopbackPeerFinReceivedSockets sockets nativeHost) := by
  have bound : (packet.val.drop 20).length ≤ Usize.max :=
    Nat.le_trans (by rw [List.length_drop]; omega) packet.length_ineq
  let bytes : Slice U8 := Slice.from (packet.val.drop 20) bound
  have view : bytes.val = packet.val.drop 20 := Slice.from_val _ _
  have size : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [view, List.length_drop, show packet.val.length = 40 from frameLength]
  let queued := loopbackServerCloseRow server
  have encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow queued sequence acknowledgment window) [] []) := by
    rw [view, ipv4_encodes_drop20_eq_payload packet datagram ipv4 ihl, ← net]
    exact payload
  obtain ⟨after, fields, timers, frame, fin, iss, takes⟩ := loopback_native_take_reverse_fin_with_frame sockets.tcp.host
    sentServer client queued extra ready finPosition localFin rows hostClock now wake cookie ends
    sentPort portsNe bytes sequence acknowledgment size sequenceAt acknowledgmentAt encoded opened
  refine ⟨after, fields, timers, frame, fin, iss, ?_⟩
  apply bare_ip_loopback_receive_one_tcp_frame ifc (tableClocked sockets 0#u64) packet datagram
    (.Row 1#usize) _ quiet count (by rw [frameLength]; decide) (by rw [frameLength]; decide)
    ipv4 ihl (total.trans frameLength.symm) tos mf offset
    protocol source destination
  intro seg val
  have same : seg = bytes := by
    apply Slice.ext
    exact val.trans view.symm
  rwa [same]

theorem bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets
    (ifc : iface.InterfaceOf R0 MB0) (sockets : AppVecSockets) (packet : Slice U8)
    (datagram : FictionetSpec.Ip.Ipv4Datagram) (sequence acknowledgment : U32) {window : U16}
    (server sentServer client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (quiet : BareIpLoopbackStackQuiet ifc.stack)
    (rows : sockets.tcp.host.rows = loopbackTcpRowsOf sentServer client extra)
    (frameLength : packet.length = 40)
    (ipv4 : FictionetSpec.Ip.Ipv4Encodes datagram
      (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) packet.val))
    (ihl : datagram.header.ihl.toNat = 5) (total : datagram.header.totalLength.toNat = 40)
    (tos : datagram.header.tos.toNat = 0) (mf : datagram.header.mf = false)
    (offset : datagram.header.fragmentOffset.toNat = 0) (protocol : datagram.header.protocol.toNat = 6)
    (source : datagram.header.src.toNat = bareIpLoopbackCidr.address.val)
    (destination : datagram.header.dst.toNat = bareIpLoopbackCidr.address.val)
    (payload : datagram.payload = TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf server.incarnation.ends.network)
      (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow (loopbackServerCloseRow server)
        sequence acknowledgment window) [] []))
    (ready : LoopbackReverseFinReceiveReady client window)
    (finPosition : U64) (localFin : client.incarnation.send.fin = .Sent finPosition)
    (hostClock : sockets.tcp.host.clock = 0#u64) (now : client.now = 0#u64)
    (wake : 0#u64 < client.incarnation.timers.wake)
    (cookie : sockets.tcp.host.cookie_sent_at = none)
    (net : server.incarnation.ends.network = loopbackFinalAckNet)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := server.incarnation.ends.remote_port
        remote_port := server.incarnation.ends.local_port })
    (sentPort : sentServer.incarnation.ends.local_port = server.incarnation.ends.local_port)
    (portsNe : server.incarnation.ends.local_port ≠ server.incarnation.ends.remote_port)
    (sequenceAt : seq.wire client.incarnation.recv.next = ok sequence)
    (acknowledgmentAt : seq.wire client.incarnation.send.una = ok acknowledgment)
    (count : sockets.tcp.count ≠ 0#usize)
    (opened : 0 < window.val := by decide) :
    ∃ after, LoopbackReverseFinReceived client after window ∧ LoopbackReverseFinTimers client after ∧
      let nativeHost := loopbackReverseFinHost sockets.tcp.host sentServer client after extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        ifc loopbackZeroInstant ⟨[packet], none⟩ (tableClocked sockets 0#u64) =
          ok (true, ifc, ⟨[], none⟩, loopbackPeerFinReceivedSockets sockets nativeHost) := by
  obtain ⟨after, received, timers, _, _, _, actual⟩ :=
    bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets_with_frame ifc sockets packet datagram sequence acknowledgment
      server sentServer client extra quiet rows frameLength ipv4 ihl total tos mf offset protocol source destination payload
      ready finPosition localFin hostClock now wake cookie net ends sentPort portsNe sequenceAt acknowledgmentAt count opened
  exact ⟨after, received, timers, actual⟩

/-- The exact third public close frame enters the original client and
returns its native TimeWait row at the fourth poll's ingress. -/
theorem bare_ip_loopback_tcp_reverse_fin_ingress
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {prev : Slice U8}
    {handle : sockets.TcpHandle} {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (third : LoopbackTcpThirdClosePoll ifc ss prev handle server client extra)
    (ready : LoopbackReverseFinReceiveReady client)
    (finPosition : U64) (localFin : client.incarnation.send.fin = .Sent finPosition)
    (hostClock : third.socketsAfter.tcp.host.clock = 0#u64) (now : client.now = 0#u64)
    (wake : 0#u64 < client.incarnation.timers.wake)
    (cookie : third.socketsAfter.tcp.host.cookie_sent_at = none)
    (net : server.incarnation.ends.network = loopbackFinalAckNet)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := server.incarnation.ends.remote_port
        remote_port := server.incarnation.ends.local_port })
    (sentPort : third.sent.incarnation.ends.local_port = server.incarnation.ends.local_port)
    (portsNe : server.incarnation.ends.local_port ≠ server.incarnation.ends.remote_port)
    (sequenceAt : seq.wire client.incarnation.recv.next = ok third.sequence)
    (acknowledgmentAt : seq.wire client.incarnation.send.una = ok third.acknowledgment)
    (count : third.socketsAfter.tcp.count ≠ 0#usize) :
    ∃ after, LoopbackReverseFinReceived client after ∧ LoopbackReverseFinTimers client after ∧
      let nativeHost := loopbackReverseFinHost third.socketsAfter.tcp.host third.sent client after extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        third.ifcAfter loopbackZeroInstant ⟨[third.frame], none⟩ (tableClocked third.socketsAfter 0#u64) =
          ok (true, third.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets third.socketsAfter nativeHost) := by
  exact bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets third.ifcAfter third.socketsAfter third.frame
    third.datagram third.sequence third.acknowledgment server third.sent client extra third.quiet third.rows
    third.frameLength third.ipv4 third.ihl third.total third.tos third.mf third.offset third.protocol third.source
    third.destination third.payload ready finPosition localFin hostClock now wake cookie net ends sentPort
    portsNe sequenceAt acknowledgmentAt count

#print axioms loopback_native_take_reverse_fin_with_frame
#print axioms loopback_native_take_reverse_fin
#print axioms bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets_with_frame
#print axioms bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets
#print axioms bare_ip_loopback_tcp_reverse_fin_ingress

end StackGlue.Poll
