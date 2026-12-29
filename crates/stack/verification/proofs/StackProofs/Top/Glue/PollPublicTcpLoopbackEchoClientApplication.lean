import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthPoll
import StackProofs.Top.Glue.PollPublicTcpApplicationOps
import StackProofs.Lemmas.StandardMessages

/-! # The actual client read returns the echoed octets and clears the same native row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem loopback_echo_recv_wide (row : LoopbackTcpRow)
    (edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186)
    (cap : row.recv_buffer.storage.val.length = 8192) :
    ∃ (win cap : U64),
      conn.Conn.receive_window bRef bMut eRef eMut (loopbackEchoClearedReceive row) = ok win ∧
      ring.Ring.capacity bRef bMut (loopbackEchoClearedReceive row).recv_buffer = ok (UScalar.cast .Usize cap) ∧
      ∃ prod, 2#u64 * win = ok prod ∧ ¬ (prod ≤ cap) ∧ cap.val < 2 ^ UScalarTy.Usize.numBits := by
  have advertised : conn.Conn.receive_window bRef bMut eRef eMut (loopbackEchoClearedReceive row) = ok 8186#u64 := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val]
    change row.incarnation.recv.edge.val - row.incarnation.recv.next.val = 8186
    rw [edge]
    omega
  have nativeCap : ring.Ring.capacity bRef bMut (loopbackEchoClearedReceive row).recv_buffer = ok 8192#usize := by
    rw [TcpEffect.capacity_eq (s := row.recv_buffer.storage.slice) rfl]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact cap)
  have convert : UScalar.cast .Usize (8192#u64 : U64) = 8192#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change 8192 % 2 ^ UScalarTy.Usize.numBits = 8192
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with n | n <;> simp [UScalarTy.numBits, n]
  have doubled : (2#u64 : U64) * 8186#u64 = ok 16372#u64 := by
    obtain ⟨product, run, value⟩ := Library.ok_of_spec
      (UScalar.mul_spec (x := 2#u64) (y := 8186#u64) (by scalar_tac))
    rwa [show product = 16372#u64 from UScalar.eq_of_val_eq value] at run
  exact ⟨8186#u64, 8192#u64, advertised, convert.symm ▸ nativeCap, 16372#u64, doubled, by decide,
    by rcases System.Platform.numBits_eq with n | n <;> simp [UScalarTy.numBits, n]⟩

/-- The actual client read binds the native return count and exact output slice
to the one cleared row and preserves the public sockets facade. -/
structure LoopbackTcpEchoClientApplication (ss : AppVecSockets) (hClient : sockets.TcpHandle)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) (out : Slice U8) where
  read : AppVecSockets
  bytes : Slice U8
  recv : sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory ss.tcp hClient out = ok (.Ok 6#usize, read.tcp, bytes)
  exactBytes : bytes.val = loopbackEchoPayload.val ++ out.val.drop 6
  length : bytes.length = out.length
  otherSockets : read = { ss with tcp := read.tcp }
  host : read.tcp.host = { ss.tcp.host with rows := loopbackTcpRowsOf server (loopbackEchoClearedReceive client) extra }
  entries : read.tcp.entries = ss.tcp.entries
  set : read.tcp.set = ss.tcp.set
  count : read.tcp.count = ss.tcp.count
  now : read.tcp.now = ss.tcp.now
  pending : read.tcp.pending = ss.tcp.pending
  room : read.tcp.room_given = ss.tcp.room_given

/-- Exact six-byte native recv_slice on the named client row emitted by the
fourth public poll, using the true receive window and preserving the server
and optional listener. -/
theorem bare_ip_loopback_tcp_echo_client_application_after_ack
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver server : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpEchoAckPoll ifc ss pkt true receiver server extra)
    (hClient : sockets.TcpHandle) (out : Slice U8) (outFits : 6 ≤ out.length)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hClient = ok (.Ok 1#usize))
    (fresh : LoopbackNoneShown ss.tcp)
    (fields : LoopbackTcpEchoAckFields receiver)
    (owned : receiver.orphaned = false)
    (rxStart : receiver.recv_buffer.start = 0#usize)
    (rxCap : ((bufLaw vecTcpStorageLaws).view receiver.recv_buffer.storage).length = 8192)
    (rxWf : RingWf (bufLaw vecTcpStorageLaws) receiver.recv_buffer)
    (rxBytes : ringBytes (bufLaw vecTcpStorageLaws) receiver.recv_buffer = loopbackEchoPayload.val)
    (early : receiver.early.len = 0#usize) (cold : receiver.incarnation.cold_mask &&& conn.COLD_RX = 0#u8) :
    Nonempty (LoopbackTcpEchoClientApplication fourth.socketsAfter hClient server (loopbackPureAckSentRow receiver) extra out) := by
  let row := loopbackPureAckSentRow receiver
  have rowRead : tcpRows.row fourth.socketsAfter.tcp.host.rows 1#usize = ok (some row) := by
    rw [fourth.rows]
    exact loopbackTcpRowsOf_row1 server row extra
  obtain ⟨empty, emptyLen, ready⟩ := loopback_echo_ready_of row rxStart fields.recvLen rxCap rxWf rxBytes
  have wide := loopback_echo_recv_wide row fields.edge fields.recvCap
  have fill : loopbackEchoPayload.len = row.recv_buffer.len := loopbackEchoPayload_len_usize.trans fields.recvLen.symm
  obtain ⟨ts, output, cleared, native, bytes, len, clearedEq, _, _, _, entries, set, count, now, pending, room, host⟩ :=
    tcpSockets_recv_slice_single_run_clear (tcp := vecTcpSocketsMemory) (out := out) vecTcpStorageLaws vecTcpEntriesLawful
      (row_of_of_same_entries fourth.readback.tcpEntries lookup) rowRead fields.state owned ready emptyLen fill early cold
      (by rw [loopbackEchoPayload_len]; decide) (by rw [loopbackEchoPayload_len]; exact outFits) wide
  have hostEq : ts.host = { fourth.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf server (loopbackEchoClearedReceive row) extra } := by
    rw [tcpCallClock, effNow_idle (by rw [fourth.readback.tcpNow, fourth.clock])] at host
    apply host
    obtain ⟨put, rowMut, putRow⟩ := loopbackTcpRowsOf_row_mut1 server row extra
    refine ⟨put, ?_, ?_⟩
    · rw [fourth.rows]
      exact rowMut
    · rw [clearedEq]
      exact putRow _
  let socketsRead : AppVecSockets := { fourth.socketsAfter with tcp := ts }
  exact ⟨{
    read := socketsRead
    bytes := output
    recv := loopbackEchoPayload_len_usize ▸ native
    exactBytes := loopbackEchoPayload_len ▸ bytes
    length := len
    otherSockets := rfl
    host := hostEq
    entries := entries ((fresh.of_same fourth.readback.tcpEntries).shown_at _)
    set := set
    count := count
    now := now
    pending := pending
    room := room }⟩

#print axioms bare_ip_loopback_tcp_echo_client_application_after_ack

end StackGlue.Poll
