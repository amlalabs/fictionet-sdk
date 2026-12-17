import StackProofs.Top.Glue.PollPublicTcpLifecycleSliceOps
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open fictionet_interface_streams.tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem tcp_copy_prefix_fitting {src dst : Slice U8}
    (positive : 0 < src.length) (fits : src.length ≤ dst.length) :
    ∃ out,
      sockets.tcp_calls.copy_prefix dst src = ok (src.len, out) ∧
      out.val = src.val ++ dst.val.drop src.length ∧ out.length = dst.length := by
  have hChoose : (if src.len < dst.len then ok src.len else ok dst.len) = ok src.len := by
    split
    · rfl
    · rename_i h
      congr 1
      apply UScalar.eq_of_val_eq
      change ¬ src.length < dst.length at h
      change dst.length = src.length
      omega
  have hPos : src.len > 0#usize := by
    change 0 < src.length
    exact positive
  obtain ⟨⟨dstPrefix, back⟩, hDst, _, dstLen, hBack⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := src.len } : core.ops.range.RangeTo Usize) dst fits)
  obtain ⟨srcPrefix, hSrc, hSrcVal⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := src.len } : core.ops.range.RangeTo Usize) src (by simp))
  have eqSrc : srcPrefix = src := by
    apply Slice.ext
    rw [hSrcVal.1]
    simp [List.slice]
  subst srcPrefix
  obtain ⟨copied, hCopy, copyEq⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dstPrefix src dstLen)
  rw [copyEq] at hCopy
  refine ⟨back src, ?_, ?_, ?_⟩
  · unfold sockets.tcp_calls.copy_prefix
    dsimp only
    rw [hChoose, Std.bind_ok, ite_eq_left hPos, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      hDst, Std.bind_ok, Std.uncurry_apply_pair, Slice.index_SliceIndexRangeToUsizeSliceInst,
      hSrc, Std.bind_ok, hCopy, Std.bind_ok]
  · rw [hBack]
    simp [List.setSlice!, Slice.length, min_eq_left (show src.val.length ≤ dst.val.length from fits)]
  · change (back src).val.length = dst.val.length
    rw [hBack]
    simp [List.setSlice!, List.length_drop]

/-- Peek the contiguous ready payload of the selected socket. The native
read leaves the receive ring alone and overwrites exactly the prefix of
the caller's scratch slice. -/
theorem tcpSockets_peek_slice_single_run
    {ts : TcpSocks} {handle : sockets.TcpHandle} {row : Usize} {nm : TcpName}
    {first second scratch : Slice U8}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (positive : 0 < first.length) (oneRun : second.length = 0)
    (fits : first.length ≤ scratch.length) :
    ∃ out,
      sockets.tcp_data.TcpSockets.peek_slice tcp ts handle scratch = ok (.Ok first.len, out) ∧
      out.val = first.val ++ scratch.val.drop first.length ∧ out.length = scratch.length := by
  obtain ⟨out, copy, bytes, len⟩ := tcp_copy_prefix_fitting positive fits
  have hFirst : core.slice.Slice.is_empty first = ok false := by
    unfold core.slice.Slice.is_empty
    simpa [Slice.len_val] using (show ¬ first.length = 0 by omega)
  have hSecond : core.slice.Slice.is_empty second = ok true := by
    unfold core.slice.Slice.is_empty
    simp [oneRun]
  refine ⟨out, ?_, bytes, len⟩
  unfold sockets.tcp_data.TcpSockets.peek_slice
  rw [lookup, Std.bind_ok]
  dsimp only
  rw [named, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  rw [readable, Std.bind_ok, Std.uncurry_apply_pair, hFirst, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold sockets.tcp_calls.copy_runs
  rw [copy, Std.bind_ok, Std.uncurry_apply_pair, hSecond, Std.bind_ok]
  simp

/-- Consume the exact positive prefix reported by the lower receive call on
the selected socket, preserving the socket facade fields returned by
the native input update. -/
theorem tcpSockets_consume_received_prefix
    {ts : TcpSocks} {hostAfter : Tcp TM B G C O}
    {handle : sockets.TcpHandle} {row count : Usize} {nm : TcpName}
    {first second : Slice U8}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (positive : count ≠ 0#usize) (fits : count ≤ first.len)
    (read : Tcp.host_call TcpMem ts.host ts.now (.ReceiveRead nm count) =
      ok (.Received count, hostAfter)) :
    sockets.tcp_data.TcpSockets.consume tcp ts handle count =
      ok (.Ok (), { ts with host := hostAfter, due_at := 0#u64, input := true, touched := true }) := by
  unfold sockets.tcp_data.TcpSockets.consume
  rw [lookup, Std.bind_ok]
  dsimp only
  rw [named, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  rw [ite_eq_right positive, readable, Std.bind_ok, Std.uncurry_apply_pair,
    ite_eq_right (not_lt_of_ge fits)]
  simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok]
  rw [read, Std.bind_ok]
  rfl

/-- A reached selected row with a nonempty ready prefix produces a native
receive acknowledgement for exactly the requested count. -/
theorem tcpSockets_consume_ready_prefix
    {ts : TcpSocks} {handle : sockets.TcpHandle} {row count : Usize} {nm : TcpName}
    {first second : Slice U8} {conn : conn.Conn B G}
    (laws : TcpStorageLaws TcpMem)
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (rowRead : layer.Rows.row TcpRows ts.host.rows nm.row = ok (some conn))
    (owner : TcpEffect.ownsName conn nm.generation)
    (positive : 0 < count.val) (fits : count ≤ first.len)
    (fitRing : count.val ≤ conn.recv_buffer.len.val)
    (ring : RingWf (bufLaw laws) conn.recv_buffer)
    (window : conn.incarnation.recv.edge.val - conn.incarnation.recv.next.val ≤ 1073741824)
    (scale :
      conn.incarnation.state = .Established ∨ conn.incarnation.state = .FinWait1 ∨
        conn.incarnation.state = .FinWait2 →
      conn.incarnation.agreed.receive_shift.val ≤ 14 ∧ conn.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ after,
      Tcp.host_call TcpMem ts.host ts.now (.ReceiveRead nm count) = ok (.Received count, after.host) ∧
      sockets.tcp_data.TcpSockets.consume tcp ts handle count = ok (.Ok (), after) := by
  let stepped := TcpLayerStepClock.stepped ts.host ts.now
  have sameRows : stepped.rows = ts.host.rows := by
    change (TcpLayerStepClock.stepped ts.host ts.now).rows = ts.host.rows
    rw [TcpLayerStepClock.stepped_eq]
  have rowStepped : layer.Rows.row TcpRows stepped.rows nm.row = ok (some conn) := by
    rw [sameRows]
    exact rowRead
  obtain ⟨ans, hostAfter, native, _plan, _clk, _gen, _owed, _start, _len, _key, _turn, _reports,
    _advice, _mask, _deadline, _cookies, _ackMtu, _mtu, _count, _other, _none, selected⟩ :=
      TcpLayerTopDataUser.tcp_host_receive_spec TcpMem laws stepped
        (TcpLayerStepClock.effNow ts.host ts.now) nm count (by
          intro c atRow
          have eq := Option.some.inj (Library.ok_inj (atRow.symm.trans rowStepped))
          subst c
          exact ⟨ring, window, scale⟩)
  have unread : conn.recv_buffer.len > 0#usize := show 0 < conn.recv_buffer.len.val by omega
  obtain ⟨received, _, hAnswer, hCount, _, _⟩ := ((selected conn rowStepped).2 owner).2 (by
    unfold TcpEffect.receiveRefusal; rw [ite_eq_left unread])
  have countEq : received = count := UScalar.eq_of_val_eq (hCount.trans (min_eq_left fitRing))
  subst received
  have read : Tcp.host_call TcpMem ts.host ts.now (.ReceiveRead nm count) =
      ok (.Received count, hostAfter) := by
    rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair]
    exact native.trans (by rw [hAnswer])
  have nonzero : count ≠ 0#usize := by
    intro zero
    rw [zero] at positive
    exact Nat.lt_irrefl _ positive
  exact ⟨_, read, tcpSockets_consume_received_prefix lookup named readable nonzero fits read⟩

/-- A count across the first readable run is rejected before any mutation. -/
theorem tcpSockets_consume_past_first_run
    {ts : TcpSocks} {handle : sockets.TcpHandle} {row count : Usize} {nm : TcpName}
    {first second : Slice U8}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (positive : count ≠ 0#usize) (tooLarge : first.len < count) :
    sockets.tcp_data.TcpSockets.consume tcp ts handle count = ok (.Err .InvalidCount, ts) := by
  unfold sockets.tcp_data.TcpSockets.consume
  rw [lookup, Std.bind_ok]
  dsimp only
  rw [named, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  rw [ite_eq_right positive, readable, Std.bind_ok, Std.uncurry_apply_pair,
    ite_eq_left tooLarge]

#print axioms tcpSockets_peek_slice_single_run
#print axioms tcpSockets_consume_received_prefix
#print axioms tcpSockets_consume_ready_prefix
#print axioms tcpSockets_consume_past_first_run

end StackGlue.Poll
