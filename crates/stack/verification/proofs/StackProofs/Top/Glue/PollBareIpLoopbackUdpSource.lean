import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollBareIpLoopbackSource
import StackProofs.Top.Glue.PollStandardOwnedUdpSend
import UdpLayer.Effect.Check
import UdpLayer.Effect.Source4Of
import StackProofs.Top.Glue.PollConfiguredPublicApplications

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst
private abbrev OwnedQueue := Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private def addressLists (ad : UdpAddresses) : UdpEffect.AddressLists :=
  ⟨ad.v4.to_slice, ad.v6.to_slice, ad.any_ip⟩

private theorem reads_addresses (ad : UdpAddresses) :
    UdpEffect.ReadsAs mem.AddressListInst ad (addressLists ad) := by
  refine ⟨rfl, rfl, ?_⟩
  change memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
    (Array.Insts.CoreConvertAsRefSlice U32 4#usize)
    (Array.Insts.CoreConvertAsRefSlice U128 4#usize) ad = ok ad.any_ip
  unfold memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
  rfl

private abbrev wildcard4 : addresses.Address := .V4 (Array.repeat 4#usize 0#u8)
private abbrev wildcard6 : addresses.Address := .V6 (Array.repeat 16#usize 0#u8)

private theorem check4_held (ad : UdpAddresses) :
    check mem.AddressListInst bareIpLoopbackCidr.address 0#u128 ad wildcard4 = ok .Held := by
  have zero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide
  have ordinary : UdpEffect.isGroup4 bareIpLoopbackCidr.address = false := by
    unfold UdpEffect.isGroup4 bareIpLoopbackCidr
    decide
  rw [UdpEffect.check_eq (reads_addresses ad)]
  simp [UdpEffect.checkOf, UdpEffect.checkHeld, zero, ordinary,
    show bareIpLoopbackCidr.address ≠ 0#u32 by unfold bareIpLoopbackCidr; decide]

private theorem check6_unspecified (ad : UdpAddresses) :
    check mem.AddressListInst bareIpLoopbackCidr.address 0#u128 ad wildcard6 = ok .Unchecked := by
  have zero : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    decide
  rw [UdpEffect.check_eq (reads_addresses ad)]
  simp [UdpEffect.checkOf, UdpEffect.checkHeld, zero]

private theorem check_empty_queue (q : OwnedQueue) (ad : UdpAddresses)
    (empty : q.len = 0#usize) :
    Queue.check_sources metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      q bareIpLoopbackCidr.address 0#u128 ad = ok q := by
  unfold Queue.check_sources
  apply thenOk (a := q.meta.slice) rfl
  have read : Queue.check_sources_loop metaRead metaWrite mem.AddressListInst q.meta q.start
      q.len bareIpLoopbackCidr.address 0#u128 ad q.meta.slice.len 0#usize = ok q.meta := by
    rw [Queue.check_sources_loop, empty]
    simp
  exact thenOk read rfl

private theorem check_socket (row : Row) (q' : OwnedQueue) (ad : UdpAddresses)
    (anyAddress : row.address = none)
    (queueRun : Queue.check_sources metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      row.tx bareIpLoopbackCidr.address 0#u128 ad = ok q') :
    Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      row bareIpLoopbackCidr.address 0#u128 ad =
      ok { row with address := none, checked4 := .Held, checked6 := .Unchecked, tx := q' } := by
  unfold Socket.check_source
  simp only [anyAddress, check4_held, check6_unspecified, Std.bind_ok, queueRun]
  rfl

/-- A bound wildcard row with an empty send queue can be synchronized
without changing either of its queues. -/
theorem bare_ip_loopback_check_empty_send (row : Row) (ad : UdpAddresses)
    (anyAddress : row.address = none) (empty : row.tx.len = 0#usize) :
    Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      row bareIpLoopbackCidr.address 0#u128 ad =
      ok { row with address := none, checked4 := .Held, checked6 := .Unchecked } :=
  check_socket row row.tx ad anyAddress (check_empty_queue row.tx ad empty)

theorem owned_udp_layer_row_mut (rows : alloc.vec.Vec Row) (idx : Usize) (row : Row)
    (read : rows.slice.val[idx.val]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows idx =
      ok (some row, fun item => alloc.vec.Vec.mk (rows.slice.set_opt idx item)) := by
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Row) rows idx = _
  unfold layer.Rows.Blanket.row_mut
  apply thenOk (a := (rows.slice, alloc.vec.Vec.mk)) rfl
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Row) rows.slice idx =
      ok (some row, fun item => rows.slice.set_opt idx item) := by
    unfold core.slice.Slice.get_mut
    rw [← read]
    rfl
  exact thenOk get rfl

private theorem recheck_at (rows : alloc.vec.Vec Row) (ad : UdpAddresses) (idx next : Usize)
    (row updated : Row)
    (inside : idx < 2#usize) (read : rows.slice.val[idx.val]? = some row)
    (checkRow : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      row bareIpLoopbackCidr.address 0#u128 ad = ok updated)
    (advance : idx + 1#usize = ok next) :
    Udp.check_sources_loop mem rows bareIpLoopbackCidr.address 0#u128 ad 2#usize idx =
      Udp.check_sources_loop mem ⟨rows.slice.set_opt idx (some updated)⟩
        bareIpLoopbackCidr.address 0#u128 ad 2#usize next := by
  rw [Udp.check_sources_loop]
  simp only [inside, ↓reduceIte]
  exact thenOk (owned_udp_layer_row_mut rows idx row read)
    (thenOk (thenOk checkRow rfl) (thenOk advance rfl))

/-- UDP's check of the sources of two owned rows writes the checked rows and the source it used. -/
theorem bare_ip_loopback_check_pair (u : AppVecUdpState) (rowA rowB a' b' : Row)
    (rows : u.rows.slice.val = [rowA, rowB])
    (src4 : u.source4 = bareIpLoopbackCidr.address) (src6 : u.source6 = 0#u128)
    (checkedA : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      rowA bareIpLoopbackCidr.address 0#u128 u.addresses = ok a')
    (checkedB : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      rowB bareIpLoopbackCidr.address 0#u128 u.addresses = ok b') :
    ∃ next : AppVecUdpState, Udp.check_sources (vecUdpMemory .Off) u = ok next ∧
      next.rows.slice.val = [a', b'] ∧
      next = { u with rows := next.rows, source4 := bareIpLoopbackCidr.address } := by
  let ad := u.addresses
  let first : alloc.vec.Vec Row := ⟨u.rows.slice.set_opt 0#usize (some a')⟩
  let second : alloc.vec.Vec Row := ⟨first.slice.set_opt 1#usize (some b')⟩
  have count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 2#usize := by
    have len : u.rows.slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, rows]
    change (do let slice ← ok u.rows.slice; ok slice.len) = _
    exact thenOk (a := u.rows.slice) rfl (congrArg Result.ok len)
  have aRead : u.rows.slice.val[(0#usize : Usize).val]? = some rowA := by
    change u.rows.slice.val[0]? = _
    rw [rows]
    rfl
  have firstRows : first.slice.val = [a', rowB] := by
    change (u.rows.slice.set_opt 0#usize (some a')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  have bRead : first.slice.val[(1#usize : Usize).val]? = some rowB := by rw [firstRows]; rfl
  have secondRows : second.slice.val = [a', b'] := by
    change (first.slice.set_opt 1#usize (some b')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, firstRows]
    rfl
  have done : Udp.check_sources_loop mem second bareIpLoopbackCidr.address 0#u128 ad 2#usize 2#usize =
      ok second := by
    rw [Udp.check_sources_loop]
    simp
  have loop : Udp.check_sources_loop mem u.rows bareIpLoopbackCidr.address 0#u128 ad 2#usize 0#usize =
      ok second := by
    have zeroOne := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
    have oneTwo := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
    exact (recheck_at u.rows ad 0#usize 1#usize rowA a' (by decide) aRead checkedA zeroOne).trans
      ((recheck_at first ad 1#usize 2#usize rowB b' (by decide) bRead checkedB oneTwo).trans done)
  have source : source4_of mem.AddressListInst u.source4 ad = ok bareIpLoopbackCidr.address := by
    rw [UdpEffect.source4_of_eq (reads_addresses ad)]
    rw [src4]
    simp [UdpEffect.source4Of, show bareIpLoopbackCidr.address ≠ 0#u32 by unfold bareIpLoopbackCidr; decide]
  let next : AppVecUdpState := { u with rows := second, source4 := bareIpLoopbackCidr.address }
  refine ⟨next, ?_, secondRows, rfl⟩
  unfold Udp.check_sources
  apply thenOk source
  apply thenOk count
  exact thenOk (by rw [src6]; exact loop) rfl

#print axioms bare_ip_loopback_check_pair
#print axioms bare_ip_loopback_check_empty_send

end StackGlue.Poll
