import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup

/-! # The native results of the UDP `peek` and `peek_slice` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `Queue.data` of a datagram: its run without its IP options. -/
private theorem observed_queue_data {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P} {pay : Slice U8} {m : Meta}
    {source : Option addresses.Address} {sum : Checksummed} {k : Usize} (payload : refP.as_ref q.payload = ok pay)
    (datagram : DatagramAt m source sum k) (inside : m.offset.val + m.len.val ≤ pay.length) :
    ∃ data, Queue.data refM mutM refP mutP q m = ok data ∧ data.val = (octetsOf pay.val m).drop (optLen m) ∧
      data.length + optLen m = m.len.val := by
  have options : Meta.options m = ok k := by simp [UdpQueue.options_eq, UdpQueue.optionsOf, datagram.entry]
  have size_ : optLen m = k.val := by simp [optLen, datagram.entry]
  have fits := datagram.options_le
  have size : pay.length ≤ Usize.max := pay.property
  obtain ⟨first, firstEq, firstVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := k) (by scalar_tac))
  obtain ⟨last, lastEq, lastVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (by scalar_tac))
  obtain ⟨data, read, value, length⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ({ start := first, «end» := last } : core.ops.range.Range Usize) pay
      (by change first.val ≤ last.val; omega) (by change last.val ≤ pay.length; omega))
  refine ⟨data, ?_, ?_, ?_⟩
  · unfold Queue.data
    have none_ : ¬ k > m.len := by change ¬ m.len.val < k.val; omega
    simp only [options, Std.bind_ok, none_, ↓reduceIte, payload, firstEq, lastEq]
    exact read
  · rw [value, List.slice, firstVal, lastVal, size_]
    simp only [octetsOf, List.drop_take, List.drop_drop]
    congr 1
    omega
  · have : data.length = last.val - first.val := length
    omega

/-- `copy_into`: `src` at the front of `dst`, the rest as it was. -/
private theorem observed_copy_into {dst src : Slice U8} (fits : src.length ≤ dst.length) :
    ∃ done, sockets.udp_calls.copy_into dst src = ok done ∧ done.val = src.val ++ dst.val.drop src.length := by
  have size : (Slice.len src).val = src.length := UdpLayerRfc.slice_len_val src
  obtain ⟨window, put, write, shape⟩ := range_to_mut_spec (Slice.len src) dst (by rwa [size])
  obtain ⟨next, copy, read⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window src (shape.length.trans size))
  have index : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) dst
      ⟨Slice.len src⟩ = ok (window, put) := write
  refine ⟨put next, ?_, ?_⟩
  · unfold sockets.udp_calls.copy_into
    simp only [index, Std.bind_ok, uncurry_apply_pair, copy]
  · rw [shape.write, read, UdpLayerRfc.setSlice_eq _ _ _ (by simpa [Slice.length] using fits)]
    simp [Slice.length]

/-- `peek` returns for every handle. -/
theorem udpSockets_peek_returns
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) :
    ∃ answer, sockets.udp_calls.UdpSockets.peek udp table handle = ok answer ∧
      UdpPeekRead udp table handle answer := by
  obtain ⟨entries, read, ⟨refused, _⟩ | ⟨slot, entry, selected, place, entryAt, tag⟩⟩ :=
    udpSockets_lookup entriesLaw table handle
  · exact ⟨_, by unfold sockets.udp_calls.UdpSockets.peek; simp only [refused, Std.bind_ok], .stale refused⟩
  · obtain ⟨found, _, rowAt, _⟩ := storage.rows.1 table.udp.rows slot
    cases found with
    | none =>
      exact ⟨_, by unfold sockets.udp_calls.UdpSockets.peek; simp only [selected, rowAt, Std.bind_ok],
        .missing slot selected rowAt⟩
    | some row =>
      have at_ : UdpSocketAt udp table handle slot entry row :=
        ⟨selected, place, ⟨entries, read, entryAt⟩, tag, rowAt⟩
      obtain ⟨⟨held, metas, octets, view, datagrams⟩, _⟩ := queues slot row rowAt
      cases held with
      | nil =>
        exact ⟨_, by
          unfold sockets.udp_calls.UdpSockets.peek
          simp only [selected, rowAt, Std.bind_ok, front_none _ _ _ _ view],
          .empty slot entry row at_ (UScalar.eq_of_val_eq view.len)⟩
      | cons m rest =>
        have kind := datagrams m List.mem_cons_self
        obtain ⟨_, _, _, datagram⟩ := kind
        obtain ⟨data, run, value, length⟩ := observed_queue_data
          (refM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst)
          (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
          (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) view.hpay datagram
          (UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩))
        exact ⟨_, by
          unfold sockets.udp_calls.UdpSockets.peek
          simp only [selected, rowAt, Std.bind_ok, front_view _ _ _ _ view, run, sockets.udp_calls.to_of],
          .datagram slot entry row m rest metas octets data at_ view (datagrams m List.mem_cons_self) value length⟩

/-- The same, from a literal call. -/
theorem UdpPeekRead.of_run
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) {handle : sockets.UdpHandle} {answer}
    (ran : sockets.udp_calls.UdpSockets.peek udp table handle = ok answer) :
    UdpPeekRead udp table handle answer := by
  obtain ⟨_, returned, read⟩ := udpSockets_peek_returns entriesLaw storage queues handle
  obtain rfl := Library.ok_inj (returned.symm.trans ran)
  exact read

/-- `peek_options` returns for every handle. -/
theorem udpSockets_peek_options_returns
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) :
    ∃ answer, sockets.udp_calls.UdpSockets.peek_options udp table handle = ok answer ∧
      UdpPeekOptionsRead udp table handle answer := by
  obtain ⟨_, _, read⟩ := udpSockets_peek_returns entriesLaw storage queues handle
  unfold sockets.udp_calls.UdpSockets.peek_options
  cases read with
  | stale refused => exact ⟨_, by simp only [refused, Std.bind_ok], .refused _ (.stale refused)⟩
  | missing slot selected noRow =>
    exact ⟨_, by simp only [selected, noRow, Std.bind_ok], .refused _ (.missing slot selected noRow)⟩
  | empty slot entry row at_ nothing =>
    obtain ⟨⟨held, _, _, view, _⟩, _⟩ := queues slot row at_.rowAt
    obtain rfl : held = [] := List.length_eq_zero_iff.mp (by simpa [nothing] using view.len.symm)
    exact ⟨_, by simp only [at_.selected, at_.rowAt, Std.bind_ok, front_none _ _ _ _ view],
      .refused _ (.empty slot entry row at_ nothing)⟩
  | datagram slot _ row m rest metas octets _ at_ held kind =>
    obtain ⟨_, back, again, access⟩ := storage.rows.1 table.udp.rows slot
    cases Library.ok_inj (again.symm.trans at_.rowAt)
    have found : UdpHeadFound udp table handle slot row back m rest metas octets :=
      ⟨at_.selected, at_.rowAt, access, held, kind⟩
    simp only [at_.selected, at_.rowAt, Std.bind_ok, front_view _ _ _ _ held]
    cases remote : m.remote with
    | V4 _ =>
      obtain ⟨lent, run, value⟩ := UdpLayerTop.options_lent
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) held kind
      exact ⟨_, by simp only [run, Std.bind_ok],
        .datagram slot row back m rest metas octets lent found (by rw [remote]; exact value)⟩
    | V6 _ =>
      exact ⟨_, by simp only [lift, Std.bind_ok],
        .datagram slot row back m rest metas octets (Array.to_slice (Std.Array.empty U8)) found (by rw [remote]; rfl)⟩

/-- The same, from a literal call. -/
theorem UdpPeekOptionsRead.of_run
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) {handle : sockets.UdpHandle} {answer}
    (ran : sockets.udp_calls.UdpSockets.peek_options udp table handle = ok answer) :
    UdpPeekOptionsRead udp table handle answer := by
  obtain ⟨_, returned, read⟩ := udpSockets_peek_options_returns entriesLaw storage queues handle
  obtain rfl := Library.ok_inj (returned.symm.trans ran)
  exact read

/-- `peek_slice` returns for every handle and buffer. -/
theorem udpSockets_peek_slice_returns
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) (out : Slice U8) :
    ∃ answer written, sockets.udp_calls.UdpSockets.peek_slice udp table handle out = ok (answer, written) ∧
      UdpPeekSliceRead udp table handle out answer written := by
  obtain ⟨answer, ran, read⟩ := udpSockets_peek_returns entriesLaw storage queues handle
  unfold sockets.udp_calls.UdpSockets.peek_slice
  rw [ran, Std.bind_ok]
  cases answer with
  | Err why =>
    refine ⟨.Err why, out, ?_, .refused why read⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok found =>
    obtain ⟨data, peer⟩ := found
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have dataLen : (Slice.len data).val = data.length := UdpLayerRfc.slice_len_val data
    have outLen : (Slice.len out).val = out.length := UdpLayerRfc.slice_len_val out
    by_cases short : Slice.len out < Slice.len data
    · refine ⟨_, _, ite_eq_left short, .tooShort data peer read ?_⟩
      have : (Slice.len out).val < (Slice.len data).val := short
      omega
    · have fits : data.length ≤ out.length := by
        have : ¬ (Slice.len out).val < (Slice.len data).val := short
        omega
      obtain ⟨written, copy, bytes⟩ := observed_copy_into fits
      exact ⟨_, _, (ite_eq_right short).trans (by rw [copy, Std.bind_ok]), .copied data peer _ written read fits dataLen bytes⟩

/-- The same, from a literal call. -/
theorem UdpPeekSliceRead.of_run
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) {handle : sockets.UdpHandle} {out written : Slice U8} {answer}
    (ran : sockets.udp_calls.UdpSockets.peek_slice udp table handle out = ok (answer, written)) :
    UdpPeekSliceRead udp table handle out answer written := by
  obtain ⟨_, _, returned, read⟩ := udpSockets_peek_slice_returns entriesLaw storage queues handle out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (returned.symm.trans ran))
  exact read

/-- The buffer keeps its length, whatever the answer. -/
theorem UdpPeekSliceRead.length {table : UdpSocks} {handle : sockets.UdpHandle} {out written : Slice U8}
    {answer} (read : UdpPeekSliceRead udp table handle out answer written) :
    written.length = out.length := by
  cases read with
  | refused => rfl
  | tooShort => rfl
  | copied data peer count written peek fits counted bytes =>
    change written.val.length = out.val.length
    rw [bytes, List.length_append, List.length_drop]
    exact Nat.add_sub_cancel' fits

end StackGlue.Poll
