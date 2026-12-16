import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationFrame
import UdpLayer.Step.Receive

/-! # Public `recv` and `recv_slice`: what the native code read and wrote -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The octets the application gets of the datagram `m`: its run without the IP
options in front. -/
def udpDatagramOctets (pay : List U8) (m : Meta) : List U8 := (octetsOf pay m).drop (optLen m)

/-- The addresses the application gets with it. -/
def udpDatagramPeer (m : Meta) : sockets.udp.UdpTo := ⟨⟨m.remote, m.port⟩, some m.local⟩

/-- The call took `m`, the oldest datagram of row `slot`, off its receive queue.
Nothing else of the sockets changed. -/
structure UdpDatagramTaken (udp : sockets.UdpMemory UM UE U P Rows Addr) (us us' : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P) (m : Meta) (rest : List Meta)
    (met : Slice Meta) (pay : Slice U8) (rx' : Queue U P) : Prop where
  rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot)
  fields : us' = { us with udp := us'.udp }
  write : UdpRowWritten (udpMemOf udp) us.udp us'.udp slot row { row with rx := rx' }
  pop : Queue.pop
    (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.rx = ok rx'
  before : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx (m :: rest) met pay
  after : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst rx' rest met pay

/-- What a receive that took nothing read. Nothing is written. -/
inductive UdpReceiveRefused (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    (handle : sockets.UdpHandle) : sockets.udp.UdpRecvError → Prop where
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) :
      UdpReceiveRefused udp us handle .InvalidHandle
  | missing (slot : Usize) (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (noRow : (udpRowsOf udp).row us.udp.rows slot = ok none) :
      UdpReceiveRefused udp us handle .InvalidHandle
  | empty (slot : Usize) (row : Socket U P)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row)) (nothing : row.rx.len = 0#usize) :
      UdpReceiveRefused udp us handle .WouldBlock

/-- The receive queue of each row reads back, each entry a datagram whose IP
options fit in it. -/
def UdpReceiveReads (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks) : Prop :=
  ∀ slot row, (udpRowsOf udp).row us.udp.rows slot = ok (some row) → ∃ es met pay,
    View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx es met pay ∧
    ∀ m ∈ es, ∃ sp ch k, DatagramAt m sp ch k

section Queue

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- `Queue.data` of a datagram: its run without its IP options. -/
theorem udp_queue_data {q : Queue M P} {pay : Slice U8} {m : Meta} {sp : Option addresses.Address}
    {ch : Checksummed} {k : Usize} (payload : refP.as_ref q.payload = ok pay) (datagram : DatagramAt m sp ch k)
    (inside : m.offset.val + m.len.val ≤ pay.length) :
    ∃ data, Queue.data refM mutM refP mutP q m = ok data ∧ data.val = udpDatagramOctets pay.val m := by
  have options : Meta.options m = ok k := by simp [UdpQueue.options_eq, UdpQueue.optionsOf, datagram.entry]
  have fits := datagram.options_le
  have size : pay.length ≤ Usize.max := pay.property
  obtain ⟨first, firstEq, firstVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := k) (by scalar_tac))
  obtain ⟨last, lastEq, lastVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (by scalar_tac))
  obtain ⟨data, read, value, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ({ start := first, «end» := last } : core.ops.range.Range Usize) pay
      (by change first.val ≤ last.val; omega) (by change last.val ≤ pay.length; omega))
  refine ⟨data, ?_, ?_⟩
  · unfold Queue.data
    have none_ : ¬ k > m.len := by change ¬ m.len.val < k.val; omega
    simp only [options, Std.bind_ok, none_, ↓reduceIte, payload, firstEq, lastEq]
    exact read
  · rw [value, List.slice, firstVal, lastVal]
    simp only [udpDatagramOctets, octetsOf, optLen, datagram.entry, List.drop_take, List.drop_drop]
    congr 1
    omega

end Queue

/-- `copy_into`: `src` at the front of `dst`, the rest as it was. -/
theorem udp_copy_into {dst src : Slice U8} (fits : src.length ≤ dst.length) :
    ∃ done, sockets.udp_calls.copy_into dst src = ok done ∧ done.val = src.val ++ dst.val.drop src.length := by
  have size : (Slice.len src).val = src.length := slice_len_val src
  obtain ⟨window, put, write, shape⟩ := UdpLayerSim.range_to_mut_spec (Slice.len src) dst (by rwa [size])
  obtain ⟨next, copy, read⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window src (shape.length.trans size))
  have index : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) dst
      ⟨Slice.len src⟩ = ok (window, put) := write
  refine ⟨put next, ?_, ?_⟩
  · unfold sockets.udp_calls.copy_into
    simp only [index, Std.bind_ok, uncurry_apply_pair, copy]
  · rw [shape.write, read, UdpLayerRfc.setSlice_eq _ _ _ (by simpa [Slice.length] using fits)]
    simp [Slice.length]

theorem udp_recv_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {us us' : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (reads : UdpReceiveReads udp us)
    (ran : sockets.udp_calls.UdpSockets.recv udp us handle = ok (answer, us')) :
    match answer with
    | .Ok (data, peer) => ∃ slot row m rest met pay rx',
        UdpDatagramTaken udp us us' handle slot row m rest met pay rx' ∧
        data.val = udpDatagramOctets pay.val m ∧ peer = udpDatagramPeer m
    | .Err why => UdpReceiveRefused udp us handle why ∧ UdpRowsExtEq (udpMemOf udp) us.udp us'.udp ∧
        us' = { us with udp := us'.udp } := by
  unfold sockets.udp_calls.UdpSockets.recv at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨.stale rowOf, .refl _ _, rfl⟩
  | Ok slot =>
    dsimp only at ran
    obtain ⟨place, back, read, access⟩ := storage.rows.1 us.udp.rows slot
    rw [access, Std.bind_ok] at ran
    cases place with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      refine ⟨.missing slot rowOf read, ?_, rfl⟩
      rw [storage.rows.2.2.2 us.udp.rows slot back access]
      exact .refl _ _
    | some row =>
      obtain ⟨es, met, pay, view, datagrams⟩ := reads slot row read
      simp only [uncurry_apply_pair] at ran
      cases es with
      | nil =>
        rw [front_none _ _ _ _ view, Std.bind_ok] at ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨.empty slot row rowOf read (UScalar.eq_of_val_eq view.len), .of_row_write_same storage.rows read
          access, rfl⟩
      | cons m rest =>
        obtain ⟨sp, ch, k, datagram⟩ := datagrams m List.mem_cons_self
        obtain ⟨rx', pop, view'⟩ := pop_view _ (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst _
          (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst view
        obtain ⟨data, octets, value⟩ := udp_queue_data
          (refM := (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst)
          (mutM := (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst)
          (mutP := (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst) view'.hpay datagram
          (UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩))
        rw [front_view _ _ _ _ view, Std.bind_ok] at ran
        simp only [pop, octets, sockets.udp_calls.to_of, Std.bind_ok] at ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨slot, row, m, rest, met, pay, rx',
          ⟨rowOf, rfl, .of_native storage.rows read access _, pop, view, view'⟩,
          value, rfl⟩

theorem udp_recv_slice_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {us us' : UdpSocks} {handle : sockets.UdpHandle}
    {out out' : Slice U8} {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (reads : UdpReceiveReads udp us)
    (ran : sockets.udp_calls.UdpSockets.recv_slice udp us handle out = ok (answer, us', out')) :
    match answer with
    | .Ok (size, peer) => ∃ slot row m rest met pay rx',
        UdpDatagramTaken udp us us' handle slot row m rest met pay rx' ∧
        size.val = (udpDatagramOctets pay.val m).length ∧ size.val ≤ out.length ∧
        out'.val = udpDatagramOctets pay.val m ++ out.val.drop size.val ∧ peer = udpDatagramPeer m
    | .Err .Truncated => out' = out ∧ (∃ slot row m rest met pay,
        sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx (m :: rest) met pay ∧
        out.length < (udpDatagramOctets pay.val m).length) ∧
        UdpRowsExtEq (udpMemOf udp) us.udp us'.udp ∧ us' = { us with udp := us'.udp }
    | .Err why => out' = out ∧ UdpReceiveRefused udp us handle why ∧
        UdpRowsExtEq (udpMemOf udp) us.udp us'.udp ∧ us' = { us with udp := us'.udp } := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨rfl, .stale rowOf, .refl _ _, rfl⟩
  | Ok slot =>
    dsimp only at ran
    obtain ⟨place, back, read, access⟩ := storage.rows.1 us.udp.rows slot
    rw [access, Std.bind_ok] at ran
    cases place with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      refine ⟨rfl, .missing slot rowOf read, ?_, rfl⟩
      rw [storage.rows.2.2.2 us.udp.rows slot back access]
      exact .refl _ _
    | some row =>
      obtain ⟨es, met, pay, view, datagrams⟩ := reads slot row read
      simp only [uncurry_apply_pair] at ran
      cases es with
      | nil =>
        rw [front_none _ _ _ _ view, Std.bind_ok] at ran
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨rfl, .empty slot row rowOf read (UScalar.eq_of_val_eq view.len),
          .of_row_write_same storage.rows read access, rfl⟩
      | cons m rest =>
        obtain ⟨sp, ch, k, datagram⟩ := datagrams m List.mem_cons_self
        obtain ⟨rx', pop, view'⟩ := pop_view _ (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst _
          (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst view
        obtain ⟨data, octets, value⟩ := udp_queue_data
          (refM := (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst)
          (mutM := (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst)
          (mutP := (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst) view.hpay datagram
          (UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩))
        have taken : UdpDatagramTaken udp us
          { us with udp := { us.udp with rows := back (some { row with rx := rx' }) } }
            handle slot row m rest met pay rx' :=
          ⟨rowOf, rfl, .of_native storage.rows read access _, pop, view, view'⟩
        have size : (Slice.len data).val = (udpDatagramOctets pay.val m).length := by rw [slice_len_val, ← value]
        rw [front_view _ _ _ _ view, Std.bind_ok] at ran
        simp only [octets, Std.bind_ok] at ran
        by_cases short : Slice.len out < Slice.len data
        · simp only [short, ↓reduceIte] at ran
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          have : (Slice.len out).val < (Slice.len data).val := short
          rw [size, slice_len_val] at this
          exact ⟨rfl, ⟨slot, row, m, rest, met, pay, rowOf, read, view, this⟩,
            .of_row_write_same storage.rows read access, rfl⟩
        · have room : data.length ≤ out.length := by
            have : ¬ (Slice.len out).val < (Slice.len data).val := short
            rw [slice_len_val, slice_len_val] at this; omega
          obtain ⟨done, copy, copied⟩ := udp_copy_into room
          simp only [short, ↓reduceIte, copy, pop, sockets.udp_calls.to_of, Std.bind_ok] at ran
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact ⟨slot, row, m, rest, met, pay, rx', taken, size, by rw [slice_len_val]; exact room,
            by rw [copied, value, slice_len_val], rfl⟩

#print axioms udp_recv_of_run
#print axioms udp_recv_slice_of_run

end StackGlue.Poll
