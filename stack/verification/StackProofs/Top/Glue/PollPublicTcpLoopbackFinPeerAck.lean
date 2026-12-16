import StackProofs.Top.Glue.PollPublicTcpLoopbackFinIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckHost
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSchedule

/-! # Native pure ACK of the first peer FIN -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- FIN consumes one sequence number within the retained window. The freed
applications' room falls below the update threshold, so the next ACK advertises 8185. -/
theorem loopback_fin_peer_receive_window_8185 (row : LoopbackTcpRow)
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvLen : row.recv_buffer.len = 0#usize)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8185)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64) :
    conn.Conn.window_offered bRef bMut eRef eMut row = ok 8185#u64 := by
  have read : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
  have cap : row.recv_buffer.storage.slice.len = 8192#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact recvCap)
  have kept : conn.Conn.receive_window bRef bMut eRef eMut row = ok 8185#u64 := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val, recvEdge]
    change row.incarnation.recv.next.val + 8185 - row.incarnation.recv.next.val = 8185
    omega
  have roomOf : ∀ (n room : Usize), row.recv_buffer.len = n → 8192#usize - n = ok room →
      conn.Conn.room bRef bMut eRef eMut row = ok (UScalar.cast .U64 room) := by
    intro n room len sub
    rw [conn.Conn.room_eq]
    have ringRoom : ring.Ring.room bRef bMut row.recv_buffer = ok room := by
      unfold ring.Ring.room
      rw [read, Std.bind_ok, cap, len]
      exact sub
    simp only [ringRoom, Std.bind_ok]
  rw [conn.Conn.window_offered_eq, kept, Std.bind_ok]
  have sub : (8192#usize : Usize) - 0#usize = ok 8192#usize := by
    obtain ⟨res, run, val⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by scalar_tac))
    rwa [show res = 8192#usize from UScalar.eq_of_val_eq (by simpa using val)] at run
  have room := roomOf 0#usize 8192#usize recvLen sub
  have cast : UScalar.cast .U64 8192#usize = 8192#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  rw [room, Std.bind_ok, cast, ite_eq_right (by decide : (8192#u64 : U64) ≠ 8185#u64)]
  have division : core.num.Usize.div_ceil 8192#usize 2#usize = ok 4096#usize := by
    obtain ⟨half, run, val⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec 8192#usize 2#usize (by decide))
    have val4096 : (8192 : Nat) ⌈/⌉ 2 = 4096 := by decide
    rwa [show half = 4096#usize from UScalar.eq_of_val_eq (val.trans val4096)] at run
  have step : conn.Conn.update_step bRef bMut eRef eMut row = ok 1460#u64 := by
    rw [conn.Conn.update_step_eq, TcpEffect.capacity_eq read, Std.bind_ok, cap, division, Std.bind_ok]
    have castHalf : (lift (UScalar.cast .U64 4096#usize) : Result U64) = ok 4096#u64 := by
      have eq : UScalar.cast .U64 4096#usize = 4096#u64 :=
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
      rw [eq]
      rfl
    rw [castHalf, Std.bind_ok, sendMss, TcpEffect.min64_eq]
    rfl
  have threshold : (8185#u64 : U64) + 1460#u64 = ok 9645#u64 := by
    obtain ⟨res, run, val⟩ := Library.ok_of_spec
      (U64.add_spec (x := 8185#u64) (y := 1460#u64) (by scalar_tac))
    rwa [show res = 9645#u64 from UScalar.eq_of_val_eq val] at run
  rw [step, Std.bind_ok, threshold, Std.bind_ok, ite_eq_right (by decide : ¬ (8192#u64 : U64) ≥ 9645#u64)]

/-- The retained receive window after the peer FIN occupies one sequence number. -/
theorem loopback_fin_peer_receive_window_field_8185 (row : LoopbackTcpRow) (flags : U8)
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvLen : row.recv_buffer.len = 0#usize)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8185)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (shift : row.incarnation.agreed.receive_shift = 0#u8)
    (notSyn : flags &&& arrive.SYN = 0#u8) :
    output.Conn.window_field bRef bMut eRef eMut row flags = ok 8185#u16 := by
  have cast : UScalar.cast .U16 8185#u64 = 8185#u16 := rfl
  have scale : (8185#u64 >>> 0#u8 : Result U64) = ok 8185#u64 := by
    obtain ⟨v, run, val, _⟩ := Library.ok_of_spec (U64.ShiftRight_spec 8185#u64 0#u8 (by decide))
    rwa [show v = 8185#u64 from UScalar.eq_of_val_eq (by simpa using val)] at run
  rw [← cast]
  exact (TcpEffect.window_field_effect bRef bMut eRef eMut _ _ _).2
    (.scaled notSyn (loopback_fin_peer_receive_window_8185 row recvCap recvLen recvEdge sendMss)
      (by rw [shift]; exact scale) (by rw [TcpEffect.min64_eq]; rfl))


/-- The native CloseWait planner acknowledges the consumed FIN with an empty ACK. -/
theorem loopback_native_close_wait_ack_plan
    (row : LoopbackTcpRow)
    (state : row.incarnation.state = .CloseWait)
    (ackOwed : row.incarnation.ack_owed = true)
    (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (drained : row.incarnation.send.next = row.incarnation.send.una)
    (empty : row.send_buffer.len = 0#usize)
    (fin : row.incarnation.send.fin = .None)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (resend : row.incarnation.resend = .No)
    (retry : row.flight.retry_end = 0#u64) :
    output.Conn.plan bRef bMut eRef eMut row = ok (.Segment (TcpEffect.ackPlan row)) := by
  have ack : output.Conn.plan_ack bRef bMut eRef eMut row = ok (some (TcpEffect.ackPlan row)) :=
    (TcpEffect.plan_ack_effect bRef bMut eRef eMut row _).mpr
      (.owed ackOwed (by simp [state, TcpEffect.BeforeSync]))
  have castZero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; change 0 % _ = 0; simp)
  have unsent : conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
    rw [conn.Conn.unsent_eq, drained, empty, castZero]
    simp only [TcpEffect.sub0_eq, Std.bind_ok, lift]
    congr 1
    apply UScalar.eq_of_val_eq
    simp [Library.u64_saturating_sub_val]
  have new : output.Conn.plan_new bRef bMut eRef eMut row = ok (.Segment (TcpEffect.ackPlan row)) :=
    (TcpEffect.plan_new_effect bRef bMut eRef eMut row _).mpr (.ack_only unsent fin keepAlive ack rfl)
  have opened : output.Conn.plan_open bRef bMut eRef eMut row = ok (.Segment (TcpEffect.ackPlan row)) :=
    (TcpEffect.plan_open_effect bRef bMut eRef eMut row _).mpr
      (.fresh past resend (.inl (by rw [TcpEffect.flight_has_retry_eq, retry]; rfl)) new)
  exact (TcpEffect.plan_effect bRef bMut eRef eMut row _).mpr
    (.opened (by simp [TcpEffect.Opened, state]) opened)


structure LoopbackFinPeerAckFields (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .CloseWait
  ackOwed : row.incarnation.ack_owed = true
  owes : row.owes = true
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  drained : row.incarnation.send.next = row.incarnation.send.una
  empty : row.send_buffer.len = 0#usize
  fin : row.incarnation.send.fin = .None
  keepAlive : row.incarnation.keep_alive_owed = .No
  resend : row.incarnation.resend = .No
  retry : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  idle : row.incarnation.idle = .Off
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  wake : 0#u64 < row.incarnation.timers.wake
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8185
  recvCap : row.recv_buffer.storage.val.length = 8192
  recvLen : row.recv_buffer.len = 0#usize
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  coldClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  stamps : row.incarnation.agreed.stamps = .Off
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk row
  now : row.now = 0#u64

structure LoopbackFinAckNativeFields (row : LoopbackTcpRow) : Prop where
  owes : row.owes = true
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  drained : row.incarnation.send.next = row.incarnation.send.una
  empty : row.send_buffer.len = 0#usize
  fin : TcpEffect.finUnsent row = false
  keepAlive : row.incarnation.keep_alive_owed = .No
  resend : row.incarnation.resend = .No
  retry : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  idle : row.incarnation.idle = .Off
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  wake : 0#u64 < row.incarnation.timers.wake
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8185
  recvCap : row.recv_buffer.storage.val.length = 8192
  recvLen : row.recv_buffer.len = 0#usize
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  coldClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  stamps : row.incarnation.agreed.stamps = .Off
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk row
  now : row.now = 0#u64

private def peerFinAckBuilt (row : LoopbackTcpRow) : output.Built :=
  { plan := ackPlan row, header := 20#usize, window := 8185#u16 }

/-- The native host marked prepared for an actual selected pure ACK. -/
def loopbackPeerFinAckPrepared (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize) : AppVecTcpHost :=
  { host with prepared := .Row slot, built := peerFinAckBuilt row }

private theorem plan_peer_fin_ack (host : AppVecTcpHost) (row : LoopbackTcpRow)
    (syn : user.Conn.syn_unsent bRef bMut eRef eMut row = ok false)
    (plan : output.Conn.plan bRef bMut eRef eMut row = ok (.Segment (ackPlan row)))
    (now : row.now = 0#u64)
    (build : output.Conn.build bRef bMut eRef eMut row (ackPlan row) = ok (some (peerFinAckBuilt row))) :
    plan_row bRef bMut eRef eMut row host.key host.built 0#u64 = ok (1#u8, row, peerFinAckBuilt row) := by
  have zero : ¬ (ackPlan row).text > 0#u64 := by change ¬ (0#u64 : U64) < 0#u64; decide
  have fresh : ¬ (ackPlan row).seq < row.incarnation.send.max := lt_irrefl _
  have sameTime : ¬ (0#u64 : U64) > row.now := by rw [now]; exact lt_irrefl _
  rw [plan_row_eq, syn, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
    plan, Std.bind_ok]
  dsimp only
  rw [ite_eq_right zero, ite_eq_right fresh, ite_eq_right sameTime, Std.bind_ok]
  have eta : ({ row with now := row.now } : LoopbackTcpRow) = row := rfl
  rw [eta, build, Std.bind_ok]

private theorem select_peer_fin_ack (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (fields : LoopbackFinAckNativeFields row) (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row)
    (planned : plan_row bRef bMut eRef eMut row host.key host.built 0#u64 = ok (1#u8, row, peerFinAckBuilt row)) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackPeerFinAckPrepared host row slot) := by
  let put := fun next => alloc.vec.Vec.mk (host.rows.slice.set_opt slot next)
  have mutableRow : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slot =
      ok (some row, put) := (loopback_vec_row_mut host.rows slot).trans (congrArg (fun found => ok (found, put)) lookup)
  have restore : put (some row) = host.rows := loopback_restore_tcp_row host.rows slot row lookup
  have eta : ({ row with owes := true, reset := .None } : LoopbackTcpRow) = row := by
    rw [← fields.reset, ← fields.owes]
  have length : output.Built.length (peerFinAckBuilt row) = ok 20#usize := by
    unfold output.Built.length
    have cast : UScalar.cast .Usize (0#u64 : U64) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
    simp only [peerFinAckBuilt, ackPlan, lift, Std.bind_ok, cast]
    exact StackDifftest.usize_add_eq 20#usize 0#usize 20#usize rfl
  have planOnce : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  have future : ¬ row.incarnation.timers.wake ≤ 0#u64 := not_le_of_gt fields.wake
  rw [Tcp.offer_eq, mutableRow, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  cases TcpLayerTier1.offerWakeActive row <;>
    simp only [Bool.false_eq_true, ↓reduceIte, fields.owes, fields.reset, clock,
      show ¬ (0#u64 : U64) > 0#u64 by decide, future, Std.bind_ok, Std.uncurry_apply_pair] <;>
    rw [eta, planned, Std.bind_ok, Std.uncurry_apply_pair] <;>
    simp only [planOnce, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true] <;>
    rw [length, Std.bind_ok, restore, loopbackPeerFinAckPrepared, clock]

/-- Prepare and emit the exact reached row's 20-byte pure ACK with native
round-robin writeback. The same native selected row determines all wire bytes. -/
theorem loopback_fin_ack_host_with_plan (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (fields : LoopbackFinAckNativeFields row)
    (syn : user.Conn.syn_unsent bRef bMut eRef eMut row = ok false)
    (plan : output.Conn.plan bRef bMut eRef eMut row = ok (.Segment (ackPlan row)))
    (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row) (increment : slot + 1#usize = ok next)
    (choose : Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackPeerFinAckPrepared host row slot) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 20#usize, loopbackPeerFinAckPrepared host row slot)) :
    ∃ sequence acknowledgment,
      seq.wire row.incarnation.send.max = ok sequence ∧ seq.wire row.incarnation.recv.next = ok acknowledgment ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize },
          loopbackPeerFinAckPrepared host row slot) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        let chosen := loopbackPeerFinAckPrepared host row slot
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some (loopbackPureAckSentRow row)))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf row.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing row sequence acknowledgment 8185#u16) [] []) := by
  let chosen := loopbackPeerFinAckPrepared host row slot
  have window := loopback_fin_peer_receive_window_field_8185 row arrive.ACK fields.recvCap fields.recvLen
    fields.edge fields.sendMss fields.receiveShift (by unfold arrive.ACK arrive.SYN; decide)
  have build := loopback_native_pure_ack_build row 8185#u16 window fields.coldClear fields.stamps
  have selected := select_peer_fin_ack host row slot fields clock lookup (plan_peer_fin_ack host row syn plan fields.now build)
  have request : send_of_with row.incarnation.ends.network 20#usize 0#u8 none = ok loopbackHdr20IpSend := by
    rw [fields.network]
    simpa [loopbackAckIpSend, loopbackSynIpSend, loopbackHdr20IpSend, PROTOCOL_eq] using loopback_send_of_with_ack
  have prepare := loopback_echo_host_prepare_request host chosen row slot 20#usize loopbackHdr20IpSend
    (choose selected) rfl lookup fields.coldClear request
  have sent := loopback_native_pure_ack_sent_with_fin_state row (peerFinAckBuilt row) 0#u64 rfl fields.drained fields.past
    fields.empty fields.fin fields.keepAlive fields.resend fields.retry fields.reset fields.idle fields.ackTimer
    fields.persistTimer fields.receiveShift fields.edge
  obtain ⟨sequence, seqWire, _⟩ := TcpEffect.wire_exists row.incarnation.send.max
  obtain ⟨acknowledgment, ackWire, _⟩ := TcpEffect.wire_exists row.incarnation.recv.next
  refine ⟨sequence, acknowledgment, seqWire, ackWire, prepare, ?_⟩
  intro out outLen
  obtain ⟨built, out', _, _, _, builtRun, write, writtenLen, _, _, _, _, _, _, _,
    seq', ack', seqRun, ackRun, encoded⟩ := loopback_native_pure_ack_write_exact row 8185#u16 out window
      fields.coldClear fields.stamps fields.network fields.checksum outLen
  have sameBuilt : built = peerFinAckBuilt row := Option.some.inj (Library.ok_inj (builtRun.symm.trans build))
  rw [sameBuilt] at write
  rw [seqWire, Result.ok.injEq] at seqRun
  rw [ackWire, Result.ok.injEq] at ackRun
  subst seq'
  subst ack'
  exact ⟨out', loopback_echo_six_bytes_host_emit chosen row (loopbackPureAckSentRow row) slot next out out'
    clock rfl lookup fields.now write sent increment, writtenLen, encoded⟩

/-- Prepare and emit the exact reached row's 20-byte pure ACK with native
round-robin writeback. The same native selected row determines all wire bytes. -/
theorem loopback_peer_fin_ack_host (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (fields : LoopbackFinPeerAckFields row) (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row) (increment : slot + 1#usize = ok next)
    (choose : Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackPeerFinAckPrepared host row slot) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 20#usize, loopbackPeerFinAckPrepared host row slot)) :
    ∃ sequence acknowledgment,
      seq.wire row.incarnation.send.max = ok sequence ∧ seq.wire row.incarnation.recv.next = ok acknowledgment ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize },
          loopbackPeerFinAckPrepared host row slot) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        let chosen := loopbackPeerFinAckPrepared host row slot
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some (loopbackPureAckSentRow row)))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf row.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing row sequence acknowledgment 8185#u16) [] []) := by
  have syn : user.Conn.syn_unsent bRef bMut eRef eMut row = ok false := by
    unfold user.Conn.syn_unsent
    rw [fields.state]
    cases row.incarnation.isn <;> simp
  have plan := loopback_native_close_wait_ack_plan row fields.state fields.ackOwed fields.past fields.drained
    fields.empty fields.fin fields.keepAlive fields.resend fields.retry
  have candidate : LoopbackFinAckNativeFields row :=
    ⟨fields.owes, fields.past, fields.drained, fields.empty,
      by simp [TcpEffect.finUnsent, fields.fin], fields.keepAlive, fields.resend, fields.retry, fields.reset,
      fields.idle, fields.ackTimer, fields.persistTimer, fields.wake, fields.receiveShift, fields.edge,
      fields.recvCap, fields.recvLen, fields.sendMss, fields.coldClear, fields.stamps, fields.network,
      fields.checksum, fields.now⟩
  exact loopback_fin_ack_host_with_plan host row slot next candidate syn plan clock lookup increment choose

#print axioms loopback_fin_peer_receive_window_field_8185
#print axioms loopback_native_close_wait_ack_plan
#print axioms loopback_fin_ack_host_with_plan
#print axioms loopback_peer_fin_ack_host

end StackGlue.Poll
