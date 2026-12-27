import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Step.Receive
import FictionetStack

/-! # Native `recv` and `recv_slice`: the literal answer and the returned sockets

`UdpHeadFound` is what both calls read first: the row of the handle and its
oldest datagram. From there each call is followed to the state it returns. A
`recv_slice` into a buffer that is too short answers `Truncated`, writes nothing,
and leaves that datagram the oldest, so the next read finds the same one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
private abbrev memRn (udp : sockets.UdpMemory UM UE U P Rows Addr) := udp.fictionet_layer_udpmemoryMemoryInst
private abbrev rowsRn (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  (memRn udp).fictionet_corelayerRowsSelf_RowsSocketInst

/-- Every receive queue reads back, each entry a datagram whose IP options fit
in it. -/
def UdpRxReadable (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks) : Prop :=
  ∀ slot row, (rowsRn udp).row us.udp.rows slot = ok (some row) → ∃ es met pay,
    View (memRn udp).coreconvertAsRefSelf_MetaSliceMetaInst (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      row.rx es met pay ∧ ∀ m ∈ es, ∃ sp ch k, DatagramAt m sp ch k

/-- `handle` names row `slot`, and `m` is its oldest datagram. `back` writes the
row back. -/
structure UdpHeadFound (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P) (back : Option (Socket U P) → Rows)
    (m : Meta) (rest : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot)
  read : (rowsRn udp).row us.udp.rows slot = ok (some row)
  access : (rowsRn udp).row_mut us.udp.rows slot = ok (some row, back)
  view : View (memRn udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx (m :: rest) met pay
  datagram : ∃ sp ch k, DatagramAt m sp ch k

/-- The sockets with row `back` writes. Every other field is the same value. -/
def udpRowPut (us : UdpSocks) (back : Option (Socket U P) → Rows) (row : Socket U P) : UdpSocks :=
  { us with udp := { us.udp with rows := back (some row) } }

/-- A read that found no datagram: its answer and the sockets it returned. -/
inductive UdpNoHead (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    (handle : sockets.UdpHandle) : sockets.udp.UdpRecvError → UdpSocks → Prop where
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) :
      UdpNoHead udp us handle .InvalidHandle us
  | missing {slot : Usize} (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (noRow : (rowsRn udp).row us.udp.rows slot = ok none) : UdpNoHead udp us handle .InvalidHandle us
  | empty {slot : Usize} {row : Socket U P} {back : Option (Socket U P) → Rows}
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (read : (rowsRn udp).row us.udp.rows slot = ok (some row))
      (access : (rowsRn udp).row_mut us.udp.rows slot = ok (some row, back)) (nothing : row.rx.len = 0#usize) :
      UdpNoHead udp us handle .WouldBlock (udpRowPut us back row)

/-- The oldest datagram left its queue: the popped queue and what it still holds. -/
structure UdpHeadPopped (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) (rx' : Queue U P)
    (rest : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  pop : Queue.pop (memRn udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (memRn udp).coreconvertAsMutSelf_MetaSliceMetaInst (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (memRn udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.rx = ok rx'
  view : View (memRn udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst rx' rest met pay

/-- What the application gets of `m`: its octets after the IP options, and the
two addresses with the remote port. -/
def udpReadOctets (pay : List U8) (m : Meta) : List U8 := (octetsOf pay m).drop (optLen m)

def udpReadPeer (m : Meta) : sockets.udp.UdpTo := ⟨⟨m.remote, m.port⟩, some m.local⟩

section Octets

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- `Queue.data` of a datagram: its run without its IP options. -/
private theorem read_data {q : Queue M P} {pay : Slice U8} {m : Meta} {sp : Option addresses.Address}
    {ch : Checksummed} {k : Usize} (payload : refP.as_ref q.payload = ok pay) (datagram : DatagramAt m sp ch k)
    (inside : m.offset.val + m.len.val ≤ pay.length) :
    ∃ data, Queue.data refM mutM refP mutP q m = ok data ∧ data.val = udpReadOctets pay.val m := by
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
    simp only [udpReadOctets, octetsOf, optLen, datagram.entry, List.drop_take, List.drop_drop]
    congr 1
    omega

end Octets

/-- `copy_into`: `src` at the front of `dst`, the rest as it was. -/
private theorem read_copy {dst src : Slice U8} (fits : src.length ≤ dst.length) :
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

/-- The native steps of both reads on the datagram they found. -/
private theorem UdpHeadFound.steps {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (head : UdpHeadFound udp us handle slot row back m rest met pay) :
    ∃ rx', UdpHeadPopped udp row rx' rest met pay ∧
      Queue.front (memRn udp).coreconvertAsRefSelf_MetaSliceMetaInst (memRn udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst (memRn udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row.rx = ok (some m) ∧
      ∀ q : Queue U P, (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref q.payload = ok pay →
        ∃ data, Queue.data (memRn udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (memRn udp).coreconvertAsMutSelf_MetaSliceMetaInst (memRn udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          (memRn udp).coreconvertAsMutSelf_PayloadSliceU8Inst q m = ok data ∧ data.val = udpReadOctets pay.val m := by
  obtain ⟨_, _, _, datagram⟩ := head.datagram
  obtain ⟨rx', pop, view⟩ := pop_view _ (memRn udp).coreconvertAsMutSelf_MetaSliceMetaInst _
    (memRn udp).coreconvertAsMutSelf_PayloadSliceU8Inst head.view
  exact ⟨rx', ⟨pop, view⟩, front_view _ _ _ _ head.view, fun q payload => read_data payload datagram
    (UdpRing.layout_bounds head.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩))⟩

/-- A `recv_slice` that fits takes the datagram it finds. -/
theorem UdpHeadFound.recv_slice {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay out : Slice U8}
    (head : UdpHeadFound udp us handle slot row back m rest met pay)
    (fits : (udpReadOctets pay.val m).length ≤ out.length) :
    ∃ rx' size out', UdpHeadPopped udp row rx' rest met pay ∧
      sockets.udp_calls.UdpSockets.recv_slice udp us handle out =
        ok (.Ok (size, udpReadPeer m), udpRowPut us back { row with rx := rx' }, out') ∧
      size.val = (udpReadOctets pay.val m).length ∧
      out'.val = udpReadOctets pay.val m ++ out.val.drop size.val := by
  obtain ⟨rx', popped, front, octets⟩ := head.steps
  obtain ⟨data, read, value⟩ := octets row.rx head.view.hpay
  have size : (Slice.len data).val = (udpReadOctets pay.val m).length := by rw [slice_len_val, ← value]
  obtain ⟨done, copy, copied⟩ := read_copy (dst := out) (src := data) (by
    have := size; rw [slice_len_val] at this; omega)
  have room : ¬ Slice.len out < Slice.len data := by
    change ¬ (Slice.len out).val < (Slice.len data).val
    rw [size, slice_len_val]; omega
  refine ⟨rx', Slice.len data, done, popped, ?_, size, by rw [copied, value, slice_len_val]⟩
  unfold sockets.udp_calls.UdpSockets.recv_slice
  simp only [head.rowOf, head.access, front, read, room, copy, popped.pop, sockets.udp_calls.to_of, Std.bind_ok,
    uncurry_apply_pair, ↓reduceIte]
  rfl

theorem UdpHeadFound.recv_slice_short {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay out : Slice U8}
    (head : UdpHeadFound udp us handle slot row back m rest met pay)
    (short : out.length < (udpReadOctets pay.val m).length) :
    sockets.udp_calls.UdpSockets.recv_slice udp us handle out =
      ok (.Err .Truncated, udpRowPut us back row, out) := by
  obtain ⟨_, _, front, octets⟩ := head.steps
  obtain ⟨data, read, value⟩ := octets row.rx head.view.hpay
  have long : Slice.len out < Slice.len data := by
    change (Slice.len out).val < (Slice.len data).val
    rw [slice_len_val, slice_len_val, show data.length = _ from congrArg List.length value]; exact short
  unfold sockets.udp_calls.UdpSockets.recv_slice
  simp only [head.rowOf, head.access, front, read, long, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
  rfl

theorem UdpHeadFound.recv {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (head : UdpHeadFound udp us handle slot row back m rest met pay) :
    ∃ rx' data, UdpHeadPopped udp row rx' rest met pay ∧
      sockets.udp_calls.UdpSockets.recv udp us handle =
        ok (.Ok (data, udpReadPeer m), udpRowPut us back { row with rx := rx' }) ∧
      data.val = udpReadOctets pay.val m := by
  obtain ⟨rx', popped, front, octets⟩ := head.steps
  obtain ⟨data, read, value⟩ := octets rx' popped.view.hpay
  refine ⟨rx', data, popped, ?_, value⟩
  unfold sockets.udp_calls.UdpSockets.recv
  simp only [head.rowOf, head.access, front, read, popped.pop, sockets.udp_calls.to_of, Std.bind_ok,
    uncurry_apply_pair]
  rfl

/-- The sockets `Truncated` returned hold the same datagram first. -/
theorem UdpHeadFound.kept {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memRn udp))
    {us : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (head : UdpHeadFound udp us handle slot row back m rest met pay) :
    ∃ back', UdpHeadFound udp (udpRowPut us back row) handle slot row back' m rest met pay := by
  obtain ⟨_, after⟩ := storage.rows.2.1 us.udp.rows slot row back head.access row
  have read : (rowsRn udp).row (back (some row)) slot = ok (some row) := by rw [after]; simp
  obtain ⟨place, back', read', access⟩ := storage.rows.1 (back (some row)) slot
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  exact ⟨back', head.rowOf, read, access, head.view, head.datagram⟩

/-- What both reads find for a handle: a datagram, or nothing, and then what each
of them returns. -/
private theorem udp_head_or_none {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memRn udp)) {us : UdpSocks} (reads : UdpRxReadable udp us)
    {handle : sockets.UdpHandle} {found : core.result.Result Usize sockets.InvalidHandle}
    (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok found) :
    (∃ slot row back m rest met pay, UdpHeadFound udp us handle slot row back m rest met pay) ∨
    ∃ why us', why ≠ .Truncated ∧ UdpNoHead udp us handle why us' ∧
      sockets.udp_calls.UdpSockets.recv udp us handle = ok (.Err why, us') ∧
      ∀ out, sockets.udp_calls.UdpSockets.recv_slice udp us handle out = ok (.Err why, us', out) := by
  unfold sockets.udp_calls.UdpSockets.recv sockets.udp_calls.UdpSockets.recv_slice
  cases found with
  | Err _ => exact .inr ⟨.InvalidHandle, us, nofun, .stale rowOf, by simp only [rowOf, Std.bind_ok],
      fun _ => by simp only [rowOf, Std.bind_ok]⟩
  | Ok slot =>
    obtain ⟨place, back, read, access⟩ := storage.rows.1 us.udp.rows slot
    cases place with
    | none =>
      have same_ := storage.rows.2.2.2 us.udp.rows slot back access
      exact .inr ⟨.InvalidHandle, us, nofun, .missing rowOf read,
        by simp only [rowOf, access, same_, Std.bind_ok, uncurry_apply_pair],
        fun _ => by simp only [rowOf, access, same_, Std.bind_ok, uncurry_apply_pair]⟩
    | some row =>
      obtain ⟨es, met, pay, view, datagrams⟩ := reads slot row read
      cases es with
      | nil =>
        have front := front_none _ (memRn udp).coreconvertAsMutSelf_MetaSliceMetaInst _
          (memRn udp).coreconvertAsMutSelf_PayloadSliceU8Inst view
        exact .inr ⟨.WouldBlock, udpRowPut us back row, nofun,
          .empty rowOf read access (UScalar.eq_of_val_eq view.len),
          by simp only [rowOf, access, front, Std.bind_ok, uncurry_apply_pair]; rfl,
          fun _ => by simp only [rowOf, access, front, Std.bind_ok, uncurry_apply_pair]; rfl⟩
      | cons m rest => exact .inl ⟨slot, row, back, m, rest, met, pay, rowOf, read, access, view,
          datagrams m List.mem_cons_self⟩

theorem native_udp_recv_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memRn udp)) {us us' : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (reads : UdpRxReadable udp us)
    (ran : sockets.udp_calls.UdpSockets.recv udp us handle = ok (answer, us')) :
    match answer with
    | .Ok (data, peer) => ∃ slot row back m rest met pay rx',
        UdpHeadFound udp us handle slot row back m rest met pay ∧ UdpHeadPopped udp row rx' rest met pay ∧
        us' = udpRowPut us back { row with rx := rx' } ∧ data.val = udpReadOctets pay.val m ∧ peer = udpReadPeer m
    | .Err why => UdpNoHead udp us handle why us' := by
  have called := ran
  unfold sockets.udp_calls.UdpSockets.recv at called
  obtain ⟨_, rowOf, _⟩ := Library.bind_ok_inv called
  rcases udp_head_or_none storage reads rowOf with ⟨slot, row, back, m, rest, met, pay, head⟩ | ⟨why, _, _, none_, ret, _⟩
  · obtain ⟨rx', data, popped, ret, value⟩ := head.recv
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ret.symm.trans ran)
    exact ⟨slot, row, back, m, rest, met, pay, rx', head, popped, rfl, value, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ret.symm.trans ran)
    exact none_

/-- `Truncated` returns the caller's buffer and the row as they were. -/
theorem native_udp_recv_slice_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memRn udp)) {us us' : UdpSocks} {handle : sockets.UdpHandle}
    {out out' : Slice U8} {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (reads : UdpRxReadable udp us)
    (ran : sockets.udp_calls.UdpSockets.recv_slice udp us handle out = ok (answer, us', out')) :
    match answer with
    | .Ok (size, peer) => ∃ slot row back m rest met pay rx',
        UdpHeadFound udp us handle slot row back m rest met pay ∧ UdpHeadPopped udp row rx' rest met pay ∧
        us' = udpRowPut us back { row with rx := rx' } ∧
        size.val = (udpReadOctets pay.val m).length ∧ size.val ≤ out.length ∧
        out'.val = udpReadOctets pay.val m ++ out.val.drop size.val ∧ peer = udpReadPeer m
    | .Err .Truncated => out' = out ∧ ∃ slot row back m rest met pay,
        UdpHeadFound udp us handle slot row back m rest met pay ∧
        out.length < (udpReadOctets pay.val m).length ∧ us' = udpRowPut us back row
    | .Err why => out' = out ∧ UdpNoHead udp us handle why us' := by
  have called := ran
  unfold sockets.udp_calls.UdpSockets.recv_slice at called
  obtain ⟨_, rowOf, _⟩ := Library.bind_ok_inv called
  rcases udp_head_or_none storage reads rowOf with ⟨slot, row, back, m, rest, met, pay, head⟩ | ⟨why, _, plain, none_, _, ret⟩
  · by_cases fits : (udpReadOctets pay.val m).length ≤ out.length
    · obtain ⟨rx', size, _, popped, ret, sized, value⟩ := head.recv_slice fits
      obtain ⟨rfl, last⟩ := Library.ok_pair_inj (ret.symm.trans ran)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj last
      exact ⟨slot, row, back, m, rest, met, pay, rx', head, popped, rfl, sized, by omega, value, rfl⟩
    · have short := Nat.lt_of_not_le fits
      obtain ⟨rfl, last⟩ := Library.ok_pair_inj ((head.recv_slice_short short).symm.trans ran)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj last
      exact ⟨rfl, slot, row, back, m, rest, met, pay, head, short, rfl⟩
  · obtain ⟨rfl, last⟩ := Library.ok_pair_inj ((ret out).symm.trans ran)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj last
    cases why with
    | Truncated => exact (plain rfl).elim
    | InvalidHandle | WouldBlock => exact ⟨rfl, none_⟩

/-- After `Truncated`, a read into a buffer that holds it takes the same datagram,
from the same row. -/
theorem native_udp_recv_slice_retry {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memRn udp)) {us us' : UdpSocks} {handle : sockets.UdpHandle}
    {out out' next : Slice U8} (reads : UdpRxReadable udp us)
    (short : sockets.udp_calls.UdpSockets.recv_slice udp us handle out = ok (.Err .Truncated, us', out')) :
    ∃ slot row back m rest met pay back', UdpHeadFound udp us handle slot row back m rest met pay ∧
      UdpHeadFound udp us' handle slot row back' m rest met pay ∧
      ((udpReadOctets pay.val m).length ≤ next.length → ∃ rx' size next',
        UdpHeadPopped udp row rx' rest met pay ∧
        sockets.udp_calls.UdpSockets.recv_slice udp us' handle next =
          ok (.Ok (size, udpReadPeer m), udpRowPut us' back' { row with rx := rx' }, next') ∧
        size.val = (udpReadOctets pay.val m).length ∧
        next'.val = udpReadOctets pay.val m ++ next.val.drop size.val) := by
  obtain ⟨_, slot, row, back, m, rest, met, pay, head, _, rfl⟩ := native_udp_recv_slice_of_run storage reads short
  obtain ⟨back', again⟩ := head.kept storage
  exact ⟨slot, row, back, m, rest, met, pay, back', head, again, fun fits => again.recv_slice fits⟩

#print axioms native_udp_recv_of_run
#print axioms native_udp_recv_slice_of_run
#print axioms UdpHeadFound.kept
#print axioms UdpHeadFound.recv_slice
#print axioms UdpHeadFound.recv_slice_short
#print axioms UdpHeadFound.recv
#print axioms native_udp_recv_slice_retry

end StackGlue.Poll
