import CodecMeaning.Copy
import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.StackStorageSliceVec
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice
import UdpLayer.Step.Receive

/-! # The native UDP `recv_slice` on owned storage

A datagram that fits the caller's buffer is copied and leaves the queue. One
that does not fit stays at the head, and neither the set nor the buffer
changes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
  (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- The set with row `idx` replaced. -/
def ownedUdpSetRow (us : OwnedUdp) (idx : Usize) (row : Row) : OwnedUdp :=
  { us with udp := { us.udp with rows := alloc.vec.Vec.mk (us.udp.rows.slice.set_opt idx (some row)) } }

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem mutable_row (s : OwnedUdp) (idx : Usize) (row : Row)
    (read : s.udp.rows.slice.val[idx.val]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.udp.rows idx =
      ok (some row, fun next => alloc.vec.Vec.mk (s.udp.rows.slice.set_opt idx next)) := by
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Row) s.udp.rows idx = _
  unfold layer.Rows.Blanket.row_mut
  apply thenOk (a := (s.udp.rows.slice, alloc.vec.Vec.mk)) rfl
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Row)
      s.udp.rows.slice idx = ok (some row, fun next => s.udp.rows.slice.set_opt idx next) := by
    unfold core.slice.Slice.get_mut
    rw [← read]
    rfl
  exact thenOk get rfl

private theorem set_row_same (s : OwnedUdp) (idx : Usize) (row : Row)
    (read : s.udp.rows.slice.val[idx.val]? = some row) : ownedUdpSetRow s idx row = s := by
  have old := (List.getElem?_eq_some_iff.mp read).2
  have rows : alloc.vec.Vec.mk (s.udp.rows.slice.set_opt idx (some row)) = s.udp.rows := by
    apply congrArg alloc.vec.Vec.mk
    apply Slice.ext
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, ← old, List.set_getElem_self]
  unfold ownedUdpSetRow
  rw [rows]

private theorem copied_prefix (out payload : Slice U8) (fits : payload.length ≤ out.length) :
    ∃ bytes, sockets.udp_calls.copy_into out payload = ok bytes ∧
      bytes.val = payload.val ++ out.val.drop payload.length := by
  have payloadLen : payload.len.val = payload.length := by simp [Slice.len, Slice.length]
  obtain ⟨window, put, write, spec⟩ := UdpLayerSim.range_to_mut_spec payload.len out (by
    rwa [payloadLen])
  have sameLength : window.length = payload.length := spec.length.trans payloadLen
  obtain ⟨next, copy, read⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window payload sameLength)
  refine ⟨put next, ?_, ?_⟩
  · unfold sockets.udp_calls.copy_into
    have index : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out ⟨payload.len⟩ = ok (window, put) := write
    exact thenOk index (thenOk copy rfl)
  · rw [spec.write, read, CodecMeaning.setSlice_eq out.val payload.val 0 (by simpa [Slice.length] using fits)]
    simp [Slice.length]

private theorem receive_payload
    (q : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8))
    (m : Meta) (rest : List Meta) (met : Slice Meta) (pay : Slice U8)
    (view : UdpQueue.View metaRead payloadRead q (m :: rest) met pay)
    (noOptions : Meta.options m = ok 0#usize) :
    ∃ d, Queue.data metaRead metaWrite payloadRead payloadWrite q m = ok d ∧
      d.val = UdpQueue.octetsOf pay.val m := by
  have layout := UdpRing.layout_bounds view.layout (UdpQueue.run m)
    (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  change m.offset.val + m.len.val ≤ pay.length at layout
  have start : (m.offset + 0#usize : Result Usize) = ok m.offset :=
    StackDifftest.usize_add_eq m.offset 0#usize m.offset (by simp)
  obtain ⟨limit, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (by
    have size := pay.property
    simp only [Slice.length] at layout
    scalar_tac))
  obtain ⟨data, read, reads, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ({ start := m.offset, «end» := limit } : core.ops.range.Range Usize) pay
      (by change m.offset.val ≤ limit.val; omega)
      (by change limit.val ≤ pay.length; omega))
  refine ⟨data, ?_, ?_⟩
  · unfold Queue.data
    apply thenOk noOptions
    have fits : ¬ (0#usize : Usize) > m.len := by scalar_tac
    simp only [fits, ↓reduceIte]
    apply thenOk view.hpay
    exact thenOk start (thenOk add read)
  · rw [reads, UdpQueue.octetsOf, List.slice, value, Nat.add_sub_cancel_left]

/-- An empty receive queue: `WouldBlock`, and nothing is written. -/
theorem owned_udp_recv_slice_empty (us : OwnedUdp) (h : sockets.UdpHandle) (idx : Usize) (row : Row)
    (out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us h = ok (.Ok idx))
    (read : us.udp.rows.slice.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    sockets.udp_calls.UdpSockets.recv_slice (vecUdpSocketsMemory .Off) us h out =
      ok (.Err .WouldBlock, us, out) := by
  have front : Queue.front metaRead metaWrite payloadRead payloadWrite row.rx = ok none := by
    unfold Queue.front
    simp only [empty, ↓reduceIte]
  unfold sockets.udp_calls.UdpSockets.recv_slice
  apply thenOk handle
  apply thenOk (mutable_row us idx row read)
  apply thenOk front
  change ok ((core.result.Result.Err .WouldBlock :
    core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError), ownedUdpSetRow us idx row, out) = _
  rw [set_row_same us idx row read]

/-- A head that fits: its octets are the front of the returned buffer, the
rest of the buffer is as it was, and exactly that datagram left the queue. -/
theorem owned_udp_recv_slice_fits (us : OwnedUdp) (h : sockets.UdpHandle) (idx : Usize) (row : Row)
    (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us h = ok (.Ok idx))
    (read : us.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length) :
    ∃ (count : Usize) (q : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8)) (buf : Slice U8),
      sockets.udp_calls.UdpSockets.recv_slice (vecUdpSocketsMemory .Off) us h out =
        ok (.Ok (count, ⟨⟨m.remote, m.port⟩, some m.local⟩), ownedUdpSetRow us idx { row with rx := q }, buf) ∧
      count.val = (UdpQueue.octetsOf pay.val m).length ∧
      buf.val = UdpQueue.octetsOf pay.val m ++ out.val.drop count.val ∧
      Queue.pop metaRead metaWrite payloadRead payloadWrite row.rx = ok q ∧
      UdpQueue.View metaRead payloadRead q rest met pay := by
  obtain ⟨src, check, entry⟩ := optionless
  have noOptions : Meta.options m = ok 0#usize := by unfold Meta.options; rw [entry]
  have front := UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view
  obtain ⟨payload, data, exactData⟩ := receive_payload row.rx m rest met pay view noOptions
  have length : payload.len.val = (UdpQueue.octetsOf pay.val m).length := by
    rw [← exactData]
    simp [Slice.len]
  obtain ⟨copied, copy, exactCopy⟩ := copied_prefix out payload (by simpa only [Slice.length, exactData] using fits)
  obtain ⟨q, pop, popped⟩ := UdpQueue.pop_view metaRead metaWrite payloadRead payloadWrite view
  have sizeOk : ¬ out.len < payload.len := by
    change ¬ out.len.val < payload.len.val
    rw [length]
    simpa [Slice.len, Slice.length] using fits
  refine ⟨payload.len, q, copied, ?_, length, ?_, pop, popped⟩
  · unfold sockets.udp_calls.UdpSockets.recv_slice
    apply thenOk handle
    apply thenOk (mutable_row us idx row read)
    apply thenOk front
    apply thenOk data
    simp only [sizeOk, ↓reduceIte]
    apply thenOk copy
    apply thenOk pop
    exact thenOk (a := ⟨⟨m.remote, m.port⟩, some m.local⟩) rfl rfl
  · rw [exactCopy, exactData, length, ← exactData]

/-- A head longer than the buffer: `Truncated`, with the whole set, the
datagram still queued in it, and the buffer returned as they were. -/
theorem owned_udp_recv_slice_truncated (us : OwnedUdp) (h : sockets.UdpHandle) (idx : Usize) (row : Row)
    (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us h = ok (.Ok idx))
    (read : us.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (short : out.length < (UdpQueue.octetsOf pay.val m).length) :
    sockets.udp_calls.UdpSockets.recv_slice (vecUdpSocketsMemory .Off) us h out =
      ok (.Err .Truncated, us, out) := by
  obtain ⟨src, check, entry⟩ := optionless
  have noOptions : Meta.options m = ok 0#usize := by unfold Meta.options; rw [entry]
  have front := UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view
  obtain ⟨payload, data, exactData⟩ := receive_payload row.rx m rest met pay view noOptions
  have tooLong : out.len < payload.len := by
    change out.len.val < payload.len.val
    rw [← exactData] at short
    simpa [Slice.len, Slice.length] using short
  unfold sockets.udp_calls.UdpSockets.recv_slice
  apply thenOk handle
  apply thenOk (mutable_row us idx row read)
  apply thenOk front
  apply thenOk data
  simp only [tooLong, ↓reduceIte]
  change ok ((core.result.Result.Err .Truncated :
    core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError), ownedUdpSetRow us idx row, out) = _
  rw [set_row_same us idx row read]

#print axioms owned_udp_recv_slice_empty
#print axioms owned_udp_recv_slice_fits
#print axioms owned_udp_recv_slice_truncated

end StackGlue.Poll
