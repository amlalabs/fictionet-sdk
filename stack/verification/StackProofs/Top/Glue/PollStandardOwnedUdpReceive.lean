import StackProofs.Top.Glue.PollStandardOwnedUdpSend
import UdpLayer.Step.Receive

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

/-- Read using the owned socket set's public UDP accessor and `recv_slice`. -/
def ownedUdpRecv (ss : AppVecSockets) (h : sockets.UdpHandle) (out : Slice U8) :
    Result (core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError ×
      AppVecSockets × Slice U8) := do
  let (udp, put) ← sockets.SocketSet.udp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next, bytes) ← sockets.udp_calls.UdpSockets.recv_slice (vecUdpSocketsMemory .Off) udp h out
  ok (answer, put next, bytes)

private theorem receive_owned (ss : AppVecSockets) (h : sockets.UdpHandle) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
    (next : OwnedUdp) (bytes : Slice U8)
    (run : sockets.udp_calls.UdpSockets.recv_slice udpMemory ss.udp h out = ok (answer, next, bytes)) :
    ownedUdpRecv ss h out = ok (answer, { ss with udp := next }, bytes) := by
  unfold ownedUdpRecv
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

private theorem restore_row (s : OwnedUdp) (idx : Usize) (row : Row)
    (read : s.udp.rows.slice.val[idx.val]? = some row) :
    (alloc.vec.Vec.mk (s.udp.rows.slice.set_opt idx (some row))) = s.udp.rows := by
  have inside : idx.val < s.udp.rows.slice.val.length := by
    by_contra beyond
    rw [List.getElem?_eq_none (by omega)] at read
    contradiction
  have exactRow : s.udp.rows.slice.val[idx.val]'inside = row := by
    rw [List.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  apply congrArg alloc.vec.Vec.mk
  apply Slice.ext
  rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, ← exactRow, List.set_getElem_self]

/-- A valid handle on an empty receive queue returns `WouldBlock` and the
same socket set and output buffer. -/
theorem owned_udp_recv_empty (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.slice.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    ownedUdpRecv ss h out = ok (.Err .WouldBlock, ss, out) := by
  have front : Queue.front metaRead metaWrite payloadRead payloadWrite row.rx = ok none := by
    unfold Queue.front
    simp only [empty, ↓reduceIte]
  have run : sockets.udp_calls.UdpSockets.recv_slice udpMemory ss.udp h out =
      ok (.Err .WouldBlock, ss.udp, out) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice
    apply thenOk handle
    apply thenOk (mutable_row ss.udp idx row read)
    apply thenOk front
    have restored := restore_row ss.udp idx row read
    change ok ((core.result.Result.Err .WouldBlock :
      core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError), { ss.udp with
      udp := { ss.udp.udp with rows := alloc.vec.Vec.mk (ss.udp.udp.rows.slice.set_opt idx (some row)) } },
      out) = _
    rw [restored]
  exact receive_owned ss h out _ _ _ run

private theorem copied_prefix (out payload : Slice U8) (fits : payload.length ≤ out.length) :
    ∃ bytes, sockets.udp_calls.copy_into out payload = ok bytes ∧
      bytes.val.take payload.length = payload.val := by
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
  · rw [spec.write, read]
    simpa [Slice.length] using UdpQueue.setSlice_reads out.val payload.val 0 (by
      simpa [Slice.length] using fits)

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

/-- A receive observation records success on the selected handle, the actual
local and remote endpoints, and the exact nonempty prefix returned to the caller. -/
def OwnedUdpReceiveObserved (ss : AppVecSockets) (h : sockets.UdpHandle) (out : Slice U8)
    (dest : sockets.udp.UdpTo) (bytes : List U8) : Prop :=
  bytes ≠ [] ∧
  ∃ (count : Usize) (next : AppVecSockets) (buf : Slice U8),
    ownedUdpRecv ss h out = ok (.Ok (count, dest), next, buf) ∧
    count.val = bytes.length ∧ buf.val.take count.val = bytes

/-- An optionless datagram at a resolved socket's receive head can be read
through `recv_slice`, including its actual endpoints and exact payload. -/
theorem owned_udp_recv_observed (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (rowRead : ss.udp.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (nonempty : UdpQueue.octetsOf pay.val m ≠ [])
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length) :
    OwnedUdpReceiveObserved ss h out ⟨⟨m.remote, m.port⟩, some m.local⟩ (UdpQueue.octetsOf pay.val m) := by
  obtain ⟨src, check, entry⟩ := optionless
  have noOptions : Meta.options m = ok 0#usize := by unfold Meta.options; rw [entry]
  have front := UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view
  obtain ⟨payload, data, exactData⟩ := receive_payload row.rx m rest met pay view noOptions
  have fitsPayload : payload.length ≤ out.length := by simpa only [Slice.length, exactData] using fits
  obtain ⟨copied, copy, exactCopy⟩ := copied_prefix out payload fitsPayload
  obtain ⟨q', pop, _⟩ := UdpQueue.pop_view metaRead metaWrite payloadRead payloadWrite view
  let dest : sockets.udp.UdpTo := ⟨⟨m.remote, m.port⟩, some m.local⟩
  let row' := { row with rx := q' }
  let rows' := alloc.vec.Vec.mk (ss.udp.udp.rows.slice.set_opt idx (some row'))
  let next : OwnedUdp := { ss.udp with udp := { ss.udp.udp with rows := rows' } }
  have sizeOk : payload.len ≤ out.len := by
    change payload.len.val ≤ out.len.val
    simpa [Slice.len, Slice.length] using fitsPayload
  have run : sockets.udp_calls.UdpSockets.recv_slice udpMemory ss.udp h out =
      ok (.Ok (payload.len, dest), next, copied) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice
    apply thenOk handle
    apply thenOk (mutable_row ss.udp idx row rowRead)
    apply thenOk front
    apply thenOk data
    simp only [sizeOk, ↓reduceIte]
    apply thenOk copy
    apply thenOk pop
    exact thenOk (a := dest) rfl rfl
  have exactLength : payload.len.val = (UdpQueue.octetsOf pay.val m).length := by
    rw [← exactData]
    simp [Slice.len]
  have bytes : copied.val.take payload.len.val = UdpQueue.octetsOf pay.val m := by
    rw [exactLength]
    simpa only [Slice.length, exactData] using exactCopy
  exact ⟨nonempty, payload.len, { ss with udp := next }, copied,
    receive_owned ss h out _ _ _ run, exactLength, bytes⟩

/-- Empty receive queues admit no successful nonempty receive observation,
even when the handle resolves to a valid row. -/
theorem owned_udp_empty_no_observation (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (out : Slice U8) (dest : sockets.udp.UdpTo) (bytes : List U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.slice.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    ¬ OwnedUdpReceiveObserved ss h out dest bytes := by
  intro observation
  obtain ⟨_, _, _, _, success, _, _⟩ := observation
  rw [owned_udp_recv_empty ss h idx row out handle read empty] at success
  cases congrArg Prod.fst (Result.ok_injective success)

/-- A socket pair with a nonempty datagram on its receiving row and no
datagram on its other row gives the requested observation only on the
receiving handle. The readbacks identify the two actual receive queues. -/
theorem owned_udp_recv_pair_observed {ss : AppVecSockets} {receiver other : sockets.UdpHandle}
    {recvIdx otherIdx : Usize} {recvRow otherRow : Row}
    (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (recvHandle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp receiver = ok (.Ok recvIdx))
    (otherHandle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp other = ok (.Ok otherIdx))
    (recvRead : ss.udp.udp.rows.slice.val[recvIdx.val]? = some recvRow)
    (otherRead : ss.udp.udp.rows.slice.val[otherIdx.val]? = some otherRow)
    (view : UdpQueue.View metaRead payloadRead recvRow.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (nonempty : UdpQueue.octetsOf pay.val m ≠ [])
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length)
    (otherEmpty : otherRow.rx.len = 0#usize) :
    OwnedUdpReceiveObserved ss receiver out ⟨⟨m.remote, m.port⟩, some m.local⟩
      (UdpQueue.octetsOf pay.val m) ∧
    ¬ OwnedUdpReceiveObserved ss other out ⟨⟨m.remote, m.port⟩, some m.local⟩
      (UdpQueue.octetsOf pay.val m) :=
  ⟨owned_udp_recv_observed ss receiver recvIdx recvRow m rest met pay out recvHandle recvRead
      view optionless nonempty fits,
    owned_udp_empty_no_observation ss other otherIdx otherRow out _ _ otherHandle otherRead otherEmpty⟩

/-- Omitting the interface poll from the constructor-to-send sequence
leaves both receive queues empty. Neither handle can observe the datagram. -/
theorem standard_owned_udp_send_without_poll {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (ip : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data out : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ s₃ s₄ s₅,
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      ownedUdpSend s₄ a data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅) ∧
      ownedUdpRecv s₅ a out = ok (.Err .WouldBlock, s₅, out) ∧
      ownedUdpRecv s₅ b out = ok (.Err .WouldBlock, s₅, out) ∧
      ∀ dest, ¬ OwnedUdpReceiveObserved s₅ b out dest data.val := by
  obtain ⟨s₃, s₄, s₅, rowA, rowB, _, _, _, _, bindA, bindB, sent, rows,
    _, _, _, _, _, _, _, _, _, _, emptyA, emptyB, _, _, lookupA, lookupB, _, _, _, _, _, _, _, _⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB differentPorts
      ip remoteValid data nonempty fits
  have readA : s₅.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some rowA := by rw [rows]; rfl
  have readB : s₅.udp.udp.rows.slice.val[(1#usize : Usize).val]? = some rowB := by rw [rows]; rfl
  exact ⟨s₃, s₄, s₅, bindA, bindB, sent,
    owned_udp_recv_empty s₅ a 0#usize rowA out lookupA readA emptyA,
    owned_udp_recv_empty s₅ b 1#usize rowB out lookupB readB emptyB,
    fun dest => owned_udp_empty_no_observation s₅ b 1#usize rowB out dest data.val lookupB readB emptyB⟩

#print axioms ownedUdpRecv
#print axioms OwnedUdpReceiveObserved
#print axioms owned_udp_recv_empty
#print axioms owned_udp_recv_observed
#print axioms owned_udp_empty_no_observation
#print axioms owned_udp_recv_pair_observed
#print axioms standard_owned_udp_send_without_poll

end StackGlue.Poll
