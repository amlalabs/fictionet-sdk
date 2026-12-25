import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Top.Glue.PollPublicTcpLifecycleSliceOps
import StackProofs.Top.Glue.PollTcpPeekThenConsume
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Calls.Readable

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
read leaves the receive ring alone, overwrites exactly the prefix of
the caller's scratch slice, and counts the octets as shown. -/
theorem tcpSockets_peek_slice_single_run
    {ts after : TcpSocks} {handle : sockets.TcpHandle} {row shown : Usize} {nm : TcpName}
    {first second scratch : Slice U8}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (positive : 0 < first.length) (oneRun : second.length = 0)
    (fits : first.length ≤ scratch.length)
    (showed : sockets.tcp_data.TcpSockets.shown_at tcp ts row = ok shown) (more : shown.val < first.len.val)
    (written : StackEffect.TcpShownWritten tcp row first.len ts after) :
    ∃ out,
      sockets.tcp_data.TcpSockets.peek_slice tcp ts handle scratch = ok (.Ok first.len, after, out) ∧
      out.val = first.val ++ scratch.val.drop first.length ∧ out.length = scratch.length := by
  obtain ⟨out, copy, bytes, len⟩ := tcp_copy_prefix_fitting positive fits
  have hSecond : core.slice.Slice.is_empty second = ok true := by
    unfold core.slice.Slice.is_empty
    simp [oneRun]
  refine ⟨out, ?_, bytes, len⟩
  refine StackEffect.tcpSockets_peek_slice_effect.mpr
    (.copied lookup named readable (by omega) ?_ showed (by rw [ite_eq_left more]; exact written))
  unfold sockets.tcp_calls.copy_runs
  rw [copy, Std.bind_ok, Std.uncurry_apply_pair, hSecond, Std.bind_ok]
  simp

/-- A reached selected row with a nonempty ready prefix produces a native
receive acknowledgement for exactly the requested count. No more octets count as shown than are left. -/
theorem tcpSockets_consume_ready_prefix
    {ts left_ : TcpSocks} {handle : sockets.TcpHandle} {row count shown : Usize} {nm : TcpName}
    {first second : Slice U8} {conn : conn.Conn B G}
    (laws : TcpStorageLaws TcpMem)
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (rowRead : layer.Rows.row TcpRows ts.host.rows nm.row = ok (some conn))
    (owner : TcpEffect.ownsName conn nm.generation)
    (small : first.length + second.length ≤ Usize.max)
    (showed : sockets.tcp_data.TcpSockets.shown_at tcp ts row = ok shown)
    (written : StackEffect.TcpShownWritten tcp row (core.num.Usize.saturating_sub shown count) ts left_)
    (positive : 0 < count.val) (fits : count.val ≤ first.length)
    (fitRing : count.val ≤ conn.recv_buffer.len.val)
    (ring : RingWf (bufLaw laws) conn.recv_buffer)
    (window : conn.incarnation.recv.edge.val - conn.incarnation.recv.next.val ≤ 1073741824)
    (scale :
      conn.incarnation.state = .Established ∨ conn.incarnation.state = .FinWait1 ∨
        conn.incarnation.state = .FinWait2 →
      conn.incarnation.agreed.receive_shift.val ≤ 14 ∧ conn.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ host,
      Tcp.host_call TcpMem ts.host ts.now (.ReceiveRead nm count) = ok (.Received count, host) ∧
      sockets.tcp_data.TcpSockets.consume tcp ts handle count =
        ok (.Ok (), { left_ with host := host, due_at := 0#u64, input := true, touched := true }) := by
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
  exact ⟨_, read, StackEffect.tcpSockets_consume_effect.mpr
    (.taken lookup named nonzero readable small showed (.inl fits) written read)⟩

/-- Under the layer's storage and row invariants, `consume` right after `peek_slice` is never
refused and, whenever `count ≠ 0`, the TCP layer takes all `count` copied octets
(`TcpHostAnswer.Received count`), even when the ready octets wrap across both runs of the receive
ring. -/
theorem tcpSockets_consume_after_peek_slice_received
    (entriesLaw : Machines.Storage.SliceLawful
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (laws : TcpStorageLaws TcpMem)
    {table after next : TcpSocks} {handle : sockets.TcpHandle}
    {out written : Slice U8} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError}
    {slot : Usize} {nm : TcpName} {conn : conn.Conn B G}
    (lookup : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm))
    (rowRead : layer.Rows.row TcpRows table.host.rows nm.row = ok (some conn))
    (owner : TcpEffect.ownsName conn nm.generation)
    (ring : RingWf (bufLaw laws) conn.recv_buffer)
    (window : conn.incarnation.recv.edge.val - conn.incarnation.recv.next.val ≤ 1073741824)
    (scale :
      conn.incarnation.state = .Established ∨ conn.incarnation.state = .FinWait1 ∨
        conn.incarnation.state = .FinWait2 →
      conn.incarnation.agreed.receive_shift.val ≤ 14 ∧ conn.recv.next.val ≤ seq.LIMIT.val - 2)
    (peeked : sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (.Ok count, after, written))
    (ran : sockets.tcp_data.TcpSockets.consume tcp after handle count = ok (answer, next)) :
    answer = .Ok () ∧ (count ≠ 0#usize → ∃ first second shownAfter mid,
      stream.Tcp.readable TcpMem table.host nm = ok (first, second) ∧
      first.length + second.length = conn.recv_buffer.len.val ∧
      count.val = min out.length (first.length + second.length) ∧
      written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val ∧
      Tcp.host_call TcpMem table.host table.now (.ReceiveRead nm count) = ok (.Received count, next.host) ∧
      sockets.tcp_data.TcpSockets.shown_at tcp after slot = ok shownAfter ∧
      StackEffect.TcpShownWritten tcp slot (core.num.Usize.saturating_sub shownAfter count) after mid ∧
      next = { mid with host := next.host, due_at := 0#u64, input := true, touched := true }) := by
  obtain ⟨okAns, rest⟩ := tcpSockets_consume_after_peek_slice entriesLaw peeked ran
  refine ⟨okAns, fun nonzero => ?_⟩
  obtain ⟨slot', nm', first, second, said, shownAfter, mid,
    row', named', runs, counted, bytes, called, showedAfter, wroteMid, nextEq⟩ := rest nonzero
  cases Library.ok_inj (lookup.symm.trans row')
  cases Library.ok_inj (named.symm.trans named')
  have ringLen : first.length + second.length = conn.recv_buffer.len.val :=
    TcpTop.readable_total_len (bufLaw laws) rowRead owner ring runs
  have pos : 0 < count.val := by
    by_contra h
    exact nonzero (UScalar.eq_of_val_eq (by change count.val = 0; omega))
  have fitRing : count.val ≤ conn.recv_buffer.len.val := by
    have hMin := Nat.min_le_right out.length (first.length + second.length)
    omega
  let stepped := TcpLayerStepClock.stepped table.host table.now
  have sameRows : stepped.rows = table.host.rows := by
    change (TcpLayerStepClock.stepped table.host table.now).rows = table.host.rows
    rw [TcpLayerStepClock.stepped_eq]
  have rowStepped : layer.Rows.row TcpRows stepped.rows nm.row = ok (some conn) := by
    rw [sameRows]
    exact rowRead
  obtain ⟨ans, hostAfter, native, _plan, _clk, _gen, _owed, _start, _len, _key, _turn, _reports,
    _advice, _mask, _deadline, _cookies, _ackMtu, _mtu, _count, _other, _none, selected⟩ :=
      TcpLayerTopDataUser.tcp_host_receive_spec TcpMem laws stepped
        (TcpLayerStepClock.effNow table.host table.now) nm count (by
          intro c atRow
          have eq := Option.some.inj (Library.ok_inj (atRow.symm.trans rowStepped))
          subst c
          exact ⟨ring, window, scale⟩)
  have unread : conn.recv_buffer.len > 0#usize := show 0 < conn.recv_buffer.len.val by omega
  obtain ⟨received, _, hAnswer, hCount, _, _⟩ := ((selected conn rowStepped).2 owner).2 (by
    unfold TcpEffect.receiveRefusal; rw [ite_eq_left unread])
  have countEq : received = count := UScalar.eq_of_val_eq (hCount.trans (min_eq_left fitRing))
  subst received
  have read : Tcp.host_call TcpMem table.host table.now (.ReceiveRead nm count) =
      ok (.Received count, hostAfter) := by
    rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair]
    exact native.trans (by rw [hAnswer])
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans read)
  exact ⟨first, second, shownAfter, mid, runs, ringLen, counted, bytes, called, showedAfter, wroteMid, nextEq⟩

#print axioms tcpSockets_peek_slice_single_run
#print axioms tcpSockets_consume_ready_prefix
#print axioms tcpSockets_consume_after_peek_slice_received

end StackGlue.Poll
