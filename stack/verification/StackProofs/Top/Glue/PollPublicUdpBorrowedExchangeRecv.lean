import StackProofs.Top.Glue.PollPublicUdpLifecycleConcreteSetup
import UdpLayer.Lemmas.Queue
import UdpLayer.Step.Receive

/-! # Borrowed-storage UDP public accessors and receive readback

Defines the public mutable UDP accessors (`borrowedUdpBind`, `borrowedUdpSend`,
`borrowedUdpRecv`) and `BorrowedUdpReceiveObserved` over the borrowed-slice
`SocketSet` (`borrowTcpSocketsMemory`, `borrowUdpSocketsMemory .Off`), and
proves empty-queue `WouldBlock` and `UdpQueue.View`-backed receive observation
and post-drain `WouldBlock` readbacks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev BorrowUdpSocks := sockets.udp.UdpSockets Unit (Slice sockets.UdpEntry)
  (Slice Meta) (Slice U8) (Slice BorrowRow) UdpAddresses
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Bind a UDP socket through the borrowed socket set's public mutable UDP accessor. -/
def borrowedUdpBind (ss : AppBorrowSockets) (h : sockets.UdpHandle) (port : U16) :
    Result (core.result.Result Unit sockets.udp.BindError × AppBorrowSockets) := do
  let (udp, put) ← sockets.SocketSet.udp_mut borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss
  let (answer, next) ← sockets.udp_calls.UdpSockets.bind (borrowUdpSocketsMemory .Off) udp h
    { address := none, port }
  ok (answer, put next)

/-- Enqueue a UDP datagram through the borrowed socket set's public mutable UDP accessor. -/
def borrowedUdpSend (ss : AppBorrowSockets) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (h : sockets.UdpHandle) (data : Slice U8)
    (dest : sockets.udp.UdpTo) :
    Result (core.result.Result Unit sockets.udp.UdpSendError × AppBorrowSockets) := do
  let (udp, put) ← sockets.SocketSet.udp_mut borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss
  let (answer, next) ← sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory .Off) udp st h data dest
  ok (answer, put next)

/-- Read a UDP datagram through the borrowed socket set's public mutable UDP accessor. -/
def borrowedUdpRecv (ss : AppBorrowSockets) (h : sockets.UdpHandle) (out : Slice U8) :
    Result (core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError ×
      AppBorrowSockets × Slice U8) := do
  let (udp, put) ← sockets.SocketSet.udp_mut borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss
  let (answer, next, bytes) ← sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) udp h out
  ok (answer, put next, bytes)

/-- A borrowed-storage receive observation records success on the selected
handle, the actual local and remote endpoints, and the exact nonempty prefix
copied into the caller buffer. -/
def BorrowedUdpReceiveObserved (ss : AppBorrowSockets) (h : sockets.UdpHandle) (out : Slice U8)
    (dest : sockets.udp.UdpTo) (bytes : List U8) : Prop :=
  bytes ≠ [] ∧
  ∃ (count : Usize) (next : AppBorrowSockets) (buf : Slice U8),
    borrowedUdpRecv ss h out = ok (.Ok (count, dest), next, buf) ∧
    count.val = bytes.length ∧ buf.val.take count.val = bytes

theorem borrow_mutable_row (s : BorrowUdpSocks) (idx : Usize) (row : BorrowRow)
    (read : s.udp.rows.val[idx.val]? = some row) :
    borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.udp.rows idx =
      ok (some row, fun next => s.udp.rows.set_opt idx next) := by
  change layer.Rows.Blanket.row_mut (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice BorrowRow))
    (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice BorrowRow)) s.udp.rows idx = _
  unfold layer.Rows.Blanket.row_mut
  apply thenOk (a := (s.udp.rows, id)) rfl
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice BorrowRow)
      s.udp.rows idx = ok (some row, fun next => s.udp.rows.set_opt idx next) := by
    unfold core.slice.Slice.get_mut
    rw [← read]; rfl
  exact thenOk get rfl

private theorem borrow_restore_row (s : BorrowUdpSocks) (idx : Usize) (row : BorrowRow)
    (read : s.udp.rows.val[idx.val]? = some row) :
    s.udp.rows.set_opt idx (some row) = s.udp.rows := by
  have inside : idx.val < s.udp.rows.val.length := by
    by_contra beyond
    rw [List.getElem?_eq_none (by omega)] at read
    contradiction
  have exactRow : s.udp.rows.val[idx.val]'inside = row := by
    rw [List.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  apply Slice.ext
  rw [Slice.set_opt_val_eq, list_set_opt_some, ← exactRow, List.set_getElem_self]

/-- A valid handle on an empty borrowed receive queue returns `WouldBlock` and
leaves the socket set and caller buffer unchanged. -/
theorem borrowed_udp_recv_empty (ss : AppBorrowSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : BorrowRow) (out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    borrowedUdpRecv ss h out = ok (.Err .WouldBlock, ss, out) := by
  have front : Queue.front bMetaRead bMetaWrite bPayRead bPayWrite row.rx = ok none := by
    unfold Queue.front; simp only [empty, ↓reduceIte]
  have run : sockets.udp_calls.UdpSockets.recv_slice borrowUdpSockMem ss.udp h out =
      ok (.Err .WouldBlock, ss.udp, out) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice
    apply thenOk handle
    apply thenOk (borrow_mutable_row ss.udp idx row read)
    apply thenOk front
    have restored := borrow_restore_row ss.udp idx row read
    change ok ((core.result.Result.Err .WouldBlock :
      core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError),
      { ss.udp with udp := { ss.udp.udp with rows := ss.udp.udp.rows.set_opt idx (some row) } },
      out) = _
    rw [restored]
  unfold borrowedUdpRecv
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

/-- An empty borrowed receive queue admits no nonempty receive observation. -/
theorem borrowed_udp_empty_no_observation (ss : AppBorrowSockets) (h : sockets.UdpHandle)
    (idx : Usize) (row : BorrowRow) (out : Slice U8) (dest : sockets.udp.UdpTo) (bytes : List U8)
    (handle : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    ¬ BorrowedUdpReceiveObserved ss h out dest bytes := by
  intro obs
  obtain ⟨_, _, _, _, success, _, _⟩ := obs
  rw [borrowed_udp_recv_empty ss h idx row out handle read empty] at success
  cases congrArg Prod.fst (Result.ok_injective success)

private theorem borrow_copied_prefix (out payload : Slice U8) (fits : payload.length ≤ out.length) :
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

private theorem borrow_receive_payload
    (q : Queue (Slice Meta) (Slice U8)) (m : Meta) (rest : List Meta) (met : Slice Meta) (pay : Slice U8)
    (view : UdpQueue.View bMetaRead bPayRead q (m :: rest) met pay)
    (noOptions : Meta.options m = ok 0#usize) :
    ∃ d, Queue.data bMetaRead bMetaWrite bPayRead bPayWrite q m = ok d ∧
      d.val = UdpQueue.octetsOf pay.val m := by
  have layout := UdpRing.layout_bounds view.layout (UdpQueue.run m)
    (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  change m.offset.val + m.len.val ≤ pay.length at layout
  have start : (m.offset + 0#usize : Result Usize) = ok m.offset :=
    StackDifftest.usize_add_eq m.offset 0#usize m.offset (by simp)
  obtain ⟨limit, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (by
    have size := pay.property; simp only [Slice.length] at layout; scalar_tac))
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

/-- The short-buffer result retains the complete borrowed socket set and buffer.
The original head is still available to a later fitting receive. -/
theorem borrowed_udp_recv_truncated (ss : AppBorrowSockets) (h : sockets.UdpHandle)
    (idx : Usize) (row : BorrowRow) (m : Meta) (rest : List Meta) (met : Slice Meta)
    (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of borrowUdpSockMem ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.val[idx.val]? = some row)
    (view : UdpQueue.View bMetaRead bPayRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (short : out.length < (UdpQueue.octetsOf pay.val m).length) :
    borrowedUdpRecv ss h out = ok (.Err .Truncated, ss, out) := by
  obtain ⟨src, check, entry⟩ := optionless
  have noOptions : Meta.options m = ok 0#usize := by unfold Meta.options; rw [entry]
  have front := UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite view
  obtain ⟨payload, data, exactData⟩ := borrow_receive_payload row.rx m rest met pay view noOptions
  have tooShort : out.len < payload.len := by
    change out.len.val < payload.len.val
    simpa [Slice.len, Slice.length, exactData] using short
  have run : sockets.udp_calls.UdpSockets.recv_slice borrowUdpSockMem ss.udp h out =
      ok (.Err .Truncated, ss.udp, out) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice
    apply thenOk handle
    apply thenOk (borrow_mutable_row ss.udp idx row read)
    apply thenOk front
    apply thenOk data
    simp only [tooShort, ↓reduceIte]
    change ok ((core.result.Result.Err .Truncated :
      core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError),
      { ss.udp with udp := { ss.udp.udp with rows := ss.udp.udp.rows.set_opt idx (some row) } },
      out) = _
    rw [borrow_restore_row ss.udp idx row read]
  unfold borrowedUdpRecv
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

/-- An optionless datagram at a resolved borrowed socket's receive head is read
by `borrowedUdpRecv` with exact byte count, copied prefix, and endpoints; when
the datagram was the sole queued entry, a second `borrowedUdpRecv` returns
`WouldBlock`. -/
theorem borrowed_udp_recv_observed_and_drained (ss : AppBorrowSockets) (h : sockets.UdpHandle)
    (idx : Usize) (row : BorrowRow) (m : Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (rowRead : ss.udp.udp.rows.val[idx.val]? = some row)
    (view : UdpQueue.View bMetaRead bPayRead row.rx [m] met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (nonempty : UdpQueue.octetsOf pay.val m ≠ [])
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length) :
    ∃ (count : Usize) (next : AppBorrowSockets) (buf : Slice U8),
      borrowedUdpRecv ss h out = ok (.Ok (count, ⟨⟨m.remote, m.port⟩, some m.local⟩), next, buf) ∧
      count.val = (UdpQueue.octetsOf pay.val m).length ∧
      buf.val.take count.val = UdpQueue.octetsOf pay.val m ∧
      BorrowedUdpReceiveObserved ss h out ⟨⟨m.remote, m.port⟩, some m.local⟩ (UdpQueue.octetsOf pay.val m) ∧
      borrowedUdpRecv next h out = ok (.Err .WouldBlock, next, out) := by
  obtain ⟨src, check, entry⟩ := optionless
  have noOptions : Meta.options m = ok 0#usize := by unfold Meta.options; rw [entry]
  have front := UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite view
  obtain ⟨payload, data, exactData⟩ := borrow_receive_payload row.rx m [] met pay view noOptions
  have fitsPayload : payload.length ≤ out.length := by simpa only [Slice.length, exactData] using fits
  obtain ⟨copied, copy, exactCopy⟩ := borrow_copied_prefix out payload fitsPayload
  obtain ⟨q', pop, vEmpty⟩ := UdpQueue.pop_view bMetaRead bMetaWrite bPayRead bPayWrite view
  let dest : sockets.udp.UdpTo := ⟨⟨m.remote, m.port⟩, some m.local⟩
  let row' := { row with rx := q' }
  let rows' := ss.udp.udp.rows.set_opt idx (some row')
  let nextUdp : BorrowUdpSocks := { ss.udp with udp := { ss.udp.udp with rows := rows' } }
  let next : AppBorrowSockets := { ss with udp := nextUdp }
  have sizeOk : ¬ out.len < payload.len := by
    change ¬ out.len.val < payload.len.val
    simpa [Slice.len, Slice.length] using Nat.not_lt.mpr fitsPayload
  have run : sockets.udp_calls.UdpSockets.recv_slice borrowUdpSockMem ss.udp h out =
      ok (.Ok (payload.len, dest), nextUdp, copied) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice
    apply thenOk handle
    apply thenOk (borrow_mutable_row ss.udp idx row rowRead)
    apply thenOk front
    apply thenOk data
    simp only [sizeOk, ↓reduceIte]
    apply thenOk copy
    apply thenOk pop
    exact thenOk (a := dest) rfl rfl
  have recvOk : borrowedUdpRecv ss h out = ok (.Ok (payload.len, dest), next, copied) := by
    unfold borrowedUdpRecv
    exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)
  have exactLength : payload.len.val = (UdpQueue.octetsOf pay.val m).length := by
    rw [← exactData]; simp [Slice.len]
  have bytes : copied.val.take payload.len.val = UdpQueue.octetsOf pay.val m := by
    rw [exactLength]; simpa only [Slice.length, exactData] using exactCopy
  have idxLt : idx.val < ss.udp.udp.rows.val.length := by
    by_contra beyond; rw [List.getElem?_eq_none (by omega)] at rowRead; contradiction
  have rowRead' : next.udp.udp.rows.val[idx.val]? = some row' := by
    change (ss.udp.udp.rows.set_opt idx (some row')).val[idx.val]? = some row'
    rw [Slice.set_opt_val_eq, list_set_opt_some, List.getElem?_set_self idxLt]
  have empty' : row'.rx.len = 0#usize := UScalar.eq_of_val_eq vEmpty.len
  have handle' : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) next.udp h = ok (.Ok idx) := handle
  exact ⟨payload.len, next, copied, recvOk, exactLength, bytes,
    ⟨nonempty, payload.len, next, copied, recvOk, exactLength, bytes⟩,
    borrowed_udp_recv_empty next h idx row' out handle' rowRead' empty'⟩

/-- `source4_of` on a zero default source and an all-zero address table returns `0`. -/
theorem borrow_source4_of_zeros :
    source4_of (borrowUdpMemory .Off).AddressListInst 0#u32
      fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE = ok 0#u32 := by
  have hLoop : ∀ (k : Nat) (i : Usize), i.val + k = 4 →
      source4_of_loop (Array.repeat 4#usize 0#u32).to_slice i = ok 0#u32 := by
    intro k; induction k with
    | zero =>
      intro i hi
      have hGe : ¬ i < (Array.repeat 4#usize 0#u32).to_slice.len := by
        change ¬ i.val < (Array.repeat 4#usize 0#u32).to_slice.len.val
        simp [Slice.len, Array.val_to_slice, Array.repeat_val]; omega
      rw [source4_of_loop, ite_eq_right hGe]
    | succ m ih =>
      intro i hi
      have hLt : i < (Array.repeat 4#usize 0#u32).to_slice.len := by
        change i.val < (Array.repeat 4#usize 0#u32).to_slice.len.val
        simp [Slice.len, Array.val_to_slice, Array.repeat_val]; omega
      have hGet : Slice.index_usize (Array.repeat 4#usize 0#u32).to_slice i = ok 0#u32 := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
          (Slice.index_usize_spec (Array.repeat 4#usize 0#u32).to_slice i
            (by simp [Slice.length, Array.val_to_slice, Array.repeat_val]; omega))
        have hEq : x = 0#u32 := by
          rw [hxv]; simp only [Array.val_to_slice, Array.repeat_val, List.getElem_replicate]
        rwa [hEq] at hx
      obtain ⟨i1, hAdd, hVal⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hI1 : i1.val = i.val + 1 := hVal
      rw [source4_of_loop, ite_eq_left hLt]
      simp only [hGet, Std.bind_ok, UdpEffect.group4_eq, bne_self_eq_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, hAdd]
      exact ih i1 (by omega)
  unfold source4_of
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hIpv4 : (borrowUdpMemory .Off).AddressListInst.ipv4
      fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE =
      ok (Array.repeat 4#usize 0#u32).to_slice := by
    unfold borrowUdpMemory fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
    rfl
  exact thenOk hIpv4 (hLoop 4 0#usize rfl)

/-- `check` on IPv4 wildcard with zero default source returns `Unchecked`. -/
theorem borrow_check_wildcard4_zero (addrs : UdpAddresses) :
    check borrowUdpMem.AddressListInst 0#u32 0#u128 addrs (.V4 (Array.repeat 4#usize 0#u8)) =
      ok .Unchecked := by
  have hZero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  unfold check; simp [hZero, lift, UdpEffect.group4_eq]

/-- `check` on IPv6 wildcard with zero default source returns `Unchecked`. -/
theorem borrow_check_wildcard6_zero (s4 : U32) (addrs : UdpAddresses) :
    check borrowUdpMem.AddressListInst s4 0#u128 addrs (.V6 (Array.repeat 16#usize 0#u8)) =
      ok .Unchecked := by
  have hZero : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
  unfold check; simp [hZero, lift, UdpEffect.group6_eq]

/-- `Queue.check_sources` on any empty borrowed queue is a no-op. -/
theorem borrow_check_sources_empty (q : Queue (Slice Meta) (Slice U8)) (s4 : U32) (s6 : U128)
    (addrs : UdpAddresses) (empty : q.len = 0#usize) :
    Queue.check_sources bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
      q s4 s6 addrs = ok q := by
  unfold Queue.check_sources
  apply thenOk (a := q.meta) rfl
  have hLoop : Queue.check_sources_loop bMetaRead bMetaWrite borrowUdpMem.AddressListInst
      q.meta q.start q.len s4 s6 addrs q.meta.len 0#usize = ok q.meta := by
    rw [Queue.check_sources_loop, empty]; simp
  exact thenOk hLoop rfl

#print axioms borrowedUdpBind
#print axioms borrowedUdpSend
#print axioms borrowedUdpRecv
#print axioms BorrowedUdpReceiveObserved
#print axioms borrowed_udp_recv_empty
#print axioms borrowed_udp_recv_truncated
#print axioms borrowed_udp_empty_no_observation
#print axioms borrowed_udp_recv_observed_and_drained
#print axioms borrow_source4_of_zeros
#print axioms borrow_check_wildcard4_zero
#print axioms borrow_check_wildcard6_zero
#print axioms borrow_check_sources_empty

end StackGlue.Poll
