import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsUdpReads

/-! # The two receives of a UDP socket return

The queue the socket reads from is well formed in every reached state. So its oldest datagram has its
octets in the queue's storage, and dropping it leaves the rest. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- `Queue.data` reads a datagram whose run lies in the storage. -/
private theorem datagram_data_returns {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P} {pay : Slice U8} {m : Meta}
    {source : Option addresses.Address} {sum : Checksummed} {k : Usize} (payload : refP.as_ref q.payload = ok pay)
    (datagram : DatagramAt m source sum k) (inside : m.offset.val + m.len.val ≤ pay.length) :
    ∃ data, Queue.data refM mutM refP mutP q m = ok data := by
  have options : Meta.options m = ok k := by simp [UdpQueue.options_eq, UdpQueue.optionsOf, datagram.entry]
  have fits := datagram.options_le
  have size : pay.length ≤ Usize.max := pay.property
  obtain ⟨first, firstEq, firstVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := k) (by scalar_tac))
  obtain ⟨last, lastEq, lastVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (by scalar_tac))
  obtain ⟨data, read, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ({ start := first, «end» := last } : core.ops.range.Range Usize) pay
      (by change first.val ≤ last.val; omega) (by change last.val ≤ pay.length; omega))
  refine ⟨data, ?_⟩
  unfold Queue.data
  have none_ : ¬ k > m.len := by change ¬ m.len.val < k.val; omega
  simp only [options, Std.bind_ok, none_, ↓reduceIte, payload, firstEq, lastEq]
  exact read

private theorem copy_into_returns {dst src : Slice U8} (fits : src.length ≤ dst.length) :
    ∃ done, sockets.udp_calls.copy_into dst src = ok done := by
  have size : (Slice.len src).val = src.length := UdpLayerRfc.slice_len_val src
  obtain ⟨window, put, write, shape⟩ := range_to_mut_spec (Slice.len src) dst (by rwa [size])
  obtain ⟨next, copy, _⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window src (shape.length.trans size))
  have index : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) dst
      ⟨Slice.len src⟩ = ok (window, put) := write
  refine ⟨put next, ?_⟩
  unfold sockets.udp_calls.copy_into
  simp only [index, Std.bind_ok, uncurry_apply_pair, copy]

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem udpSockets_recv_returns (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : sockets.udp.UdpSockets UM UE U P Rows Addr} (queues : UdpQueuesRead udp table)
    (handle : sockets.UdpHandle) : ∃ answer, sockets.udp_calls.UdpSockets.recv udp table handle = ok answer := by
  unfold sockets.udp_calls.UdpSockets.recv
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, selected, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · simp [refused]
  obtain ⟨found, back, rowAt, place⟩ := storage.rows.1 table.udp.rows slot
  simp only [selected, Std.bind_ok, place, uncurry_apply_pair]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    obtain ⟨⟨held, metas, octets, view, datagrams⟩, _⟩ := queues slot row rowAt
    cases held with
    | nil => simp [front_none _ _ _ _ view]
    | cons m rest =>
      obtain ⟨_, _, _, datagram⟩ := datagrams m List.mem_cons_self
      obtain ⟨q, pop, after⟩ := pop_view _ udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
        _ udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst view
      obtain ⟨data, read⟩ := datagram_data_returns (q := q)
        (refM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst)
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) after.hpay datagram
        (UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩))
      simp only [front_view _ _ _ _ view, Std.bind_ok, pop, read, sockets.udp_calls.to_of]
      exact ⟨_, rfl⟩

theorem udpSockets_recv_slice_returns (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : sockets.udp.UdpSockets UM UE U P Rows Addr} (queues : UdpQueuesRead udp table)
    (handle : sockets.UdpHandle) (out : Slice U8) :
    ∃ answer, sockets.udp_calls.UdpSockets.recv_slice udp table handle out = ok answer := by
  unfold sockets.udp_calls.UdpSockets.recv_slice
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, selected, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · simp [refused]
  obtain ⟨found, back, rowAt, place⟩ := storage.rows.1 table.udp.rows slot
  simp only [selected, Std.bind_ok, place, uncurry_apply_pair]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    obtain ⟨⟨held, metas, octets, view, datagrams⟩, _⟩ := queues slot row rowAt
    cases held with
    | nil => simp [front_none _ _ _ _ view]
    | cons m rest =>
      obtain ⟨_, _, _, datagram⟩ := datagrams m List.mem_cons_self
      obtain ⟨q, pop, after⟩ := pop_view _ udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
        _ udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst view
      obtain ⟨data, read⟩ := datagram_data_returns (q := row.rx)
        (refM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst)
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) view.hpay datagram
        (UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩))
      simp only [front_view _ _ _ _ view, Std.bind_ok, read]
      by_cases short : Slice.len out < Slice.len data
      · exact ⟨_, ite_eq_left short⟩
      · have dataLen : (Slice.len data).val = data.length := UdpLayerRfc.slice_len_val data
        have outLen : (Slice.len out).val = out.length := UdpLayerRfc.slice_len_val out
        obtain ⟨written, copy⟩ := copy_into_returns (dst := out) (src := data) (by
          have : ¬ (Slice.len out).val < (Slice.len data).val := short
          omega)
        exact ⟨_, (ite_eq_right short).trans (by
          simp only [copy, Std.bind_ok, pop, sockets.udp_calls.to_of]; rfl)⟩

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicReached.udpQueuesRead (reached : PublicReached p before model) :
    UdpQueuesRead p.udp before.sockets.udp :=
  udpQueuesRead_of_source_history p.storage.udpLayer reached.udp.carrier.rows

theorem PublicReached.udpRecv_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.udpRecv handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_recv]
  obtain ⟨⟨answer, next⟩, run⟩ :=
    udpSockets_recv_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle
  exact ⟨answer, next, run⟩

theorem PublicReached.udpRecvSlice_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (out : Slice U8) :
    (PublicAsk.udpRecvSlice handle minted out : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_recv_slice]
  obtain ⟨⟨answer, next, filled⟩, run⟩ :=
    udpSockets_recv_slice_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle out
  exact ⟨answer, next, filled, run⟩

#print axioms PublicReached.udpRecv_returns
#print axioms PublicReached.udpRecvSlice_returns

end StackGlue.Poll
