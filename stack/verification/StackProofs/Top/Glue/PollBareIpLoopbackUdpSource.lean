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

private abbrev localIp := addresses.Address.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)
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

private theorem check_one_queue (q : OwnedQueue) (ad : UdpAddresses)
    (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (view : UdpQueue.View metaRead payloadRead q [m] met pay)
    (port : U16) (tos : U8) (hopLimit : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (entry : m.entry = .Outbound port .Unchecked tos hopLimit df)
    (localAddr : m.local = localIp)
    (ip : Array U8 4#usize) (remote : m.remote = .V4 ip) :
    ∃ q' met', Queue.check_sources metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
        q bareIpLoopbackCidr.address 0#u128 ad = ok q' ∧
      q'.payload = q.payload ∧
      UdpQueue.View metaRead payloadRead q'
        [{ m with entry := .Outbound port .Held tos hopLimit df }] met' pay := by
  have one : q.len = 1#usize := UScalar.eq_of_val_eq view.len
  have start : q.start.val < (Slice.len met).val := by simpa [Slice.len, Slice.length] using view.start
  have readStart : met.val[q.start.val]? = some m := by
    have slot := view.slots 0 (by simp)
    simpa [Nat.mod_eq_of_lt view.start] using slot
  obtain ⟨slot, slotRun, slotValue⟩ :=
    UdpLayerRfc.wrap_slot_spec q.start (Slice.len met) (by omega)
  have sameSlot : slot = q.start := by
    apply UScalar.eq_of_val_eq
    rw [slotValue, Nat.mod_eq_of_lt start]
  have wrap : wrap_slot q.start met.len = ok q.start := sameSlot ▸ slotRun
  obtain ⟨selected, index, indexValue⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start view.start)
  have actual : selected = m := by
    rw [List.getElem?_eq_getElem view.start] at readStart
    exact indexValue.trans (Option.some.inj readStart)
  have indexRun : Slice.index_usize met q.start = ok m := index.trans (congrArg ok actual)
  let m' := { m with entry := .Outbound port .Held tos hopLimit df }
  let met' := met.set q.start m'
  let q' := { q with «meta» := alloc.vec.Vec.mk met' }
  have refMeta : metaRead.as_ref (alloc.vec.Vec.mk met') = ok met' := rfl
  have asMut : metaWrite.as_mut q.meta = ok (met, alloc.vec.Vec.mk) := by
    unfold metaWrite mem vecUdpMemory
    have same : q.meta.slice = met := Result.ok_injective view.hmeta
    exact congrArg (fun s => ok (s, alloc.vec.Vec.mk)) same
  have indexMut : Slice.index_mut_usize met q.start = ok (m, fun x => met.set q.start x) := by
    unfold Slice.index_mut_usize
    exact thenOk indexRun rfl
  have done : Queue.check_sources_loop metaRead metaWrite mem.AddressListInst q'.meta
      q.start q.len bareIpLoopbackCidr.address 0#u128 ad met.len q.len = ok q'.meta := by
    rw [Queue.check_sources_loop]
    simp
  have family : same_family m.local m.remote = ok true := by rw [localAddr, remote]; rfl
  have checkHeld : check mem.AddressListInst bareIpLoopbackCidr.address 0#u128 ad m.local = ok .Held := by
    rw [localAddr]
    exact bare_ip_loopback_held ad
  have loop : Queue.check_sources_loop metaRead metaWrite mem.AddressListInst q.meta
      q.start q.len bareIpLoopbackCidr.address 0#u128 ad met.len 0#usize = ok q'.meta := by
    rw [Queue.check_sources_loop]
    simp only [one, show (0#usize : Usize) < 1#usize by decide, ↓reduceIte]
    apply thenOk (StackDifftest.usize_add_eq q.start 0#usize q.start (by simp))
    apply thenOk wrap
    apply thenOk view.hmeta
    apply thenOk indexRun
    rw [entry]
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, family, checkHeld]
    obtain ⟨top, shifted, -⟩ := UdpEffect.group4_shift (core.num.U32.from_be_bytes (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))
    simp only [localAddr, lift, Std.bind_ok, shifted, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply thenOk asMut
    apply thenOk indexMut
    exact thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) (by rw [← one]; exact done)
  have sameLength : met'.length = met.length := by simp [met', Slice.length, Slice.set_val_eq]
  have newSlot : met'.val[q.start.val]? = some m' := by
    rw [show met' = met.set q.start m' from rfl, Slice.set_val_eq]
    exact List.getElem?_set_self view.start
  refine ⟨q', met', ?_, rfl, ?_⟩
  · unfold Queue.check_sources
    exact thenOk view.hmeta (thenOk loop rfl)
  · refine ⟨refMeta, view.hpay, ?_, view.len, ?_, ?_, ?_, ?_, view.fitsP, ?_⟩
    · rw [sameLength]; exact view.entries
    · rw [sameLength]; exact view.room
    · rw [sameLength]; exact view.start
    · intro k valid
      have zero : k = 0 := by simp at valid; omega
      subst k
      change met'.val[(q.start.val + 0) % met'.length]? = some m'
      rwa [sameLength, Nat.add_zero, Nat.mod_eq_of_lt view.start]
    · exact view.layout
    · rw [sameLength]; exact view.fitsM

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

/-- The actual queued-send source check on the configured bare-IP loopback marks
the datagram's source, which stands for the host's address, held, preserving the datagram and all its bytes. -/
theorem bare_ip_loopback_check_queued_send (row : Row) (ad : UdpAddresses)
    (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (view : UdpQueue.View metaRead payloadRead row.tx [m] met pay)
    (anyAddress : row.address = none)
    (port : U16) (tos : U8) (hopLimit : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (entry : m.entry = .Outbound port .Unchecked tos hopLimit df)
    (localAddr : m.local = localIp)
    (ip : Array U8 4#usize) (remote : m.remote = .V4 ip) :
    ∃ row' met',
      Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
        row bareIpLoopbackCidr.address 0#u128 ad = ok row' ∧
      row'.checked4 = .Held ∧ row'.rx = row.rx ∧ row'.tx.payload = row.tx.payload ∧
      (UdpQueue.View metaRead payloadRead row'.tx
        [{ m with entry := .Outbound port .Held tos hopLimit df }] met' pay) ∧
      row' = { row with address := none, checked4 := .Held, checked6 := .Unchecked, tx := row'.tx } := by
  obtain ⟨q', met', run, bytes, checked⟩ :=
    check_one_queue row.tx ad m met pay view port tos hopLimit df entry localAddr ip remote
  exact ⟨_, met', check_socket row q' ad anyAddress run, rfl, rfl, bytes, checked, rfl⟩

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

/-- The actual UDP source synchronization on a two-row owned socket state
rechecks the queued IPv4 send on the first row, leaves the second send queue
empty, and preserves both receive queues. -/
theorem bare_ip_loopback_udp_check_sources
    (ss : AppVecSockets) (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (rows : ss.udp.udp.rows.slice.val = [rowA, rowB])
    (src4 : ss.udp.udp.source4 = bareIpLoopbackCidr.address)
    (src6 : ss.udp.udp.source6 = 0#u128)
    (wildA : rowA.address = none) (wildB : rowB.address = none)
    (emptyB : rowB.tx.len = 0#usize)
    (view : UdpQueue.View metaRead payloadRead rowA.tx [m] met pay)
    (port : U16) (tos : U8) (hopLimit : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (entry : m.entry = .Outbound port .Unchecked tos hopLimit df)
    (localAddr : m.local = localIp)
    (ip : Array U8 4#usize) (remote : m.remote = .V4 ip) :
    ∃ (u : AppVecUdpState) (rowA' rowB' : Row) (met' : Slice Meta),
      Udp.check_sources (vecUdpMemory .Off) ss.udp.udp = ok u ∧
      u.rows.slice.val = [rowA', rowB'] ∧
      u.source4 = bareIpLoopbackCidr.address ∧
      rowA'.checked4 = .Held ∧ rowB'.checked4 = .Held ∧
      rowA'.rx = rowA.rx ∧ rowB'.rx = rowB.rx ∧
      rowB'.tx = rowB.tx ∧ rowA'.tx.payload = rowA.tx.payload ∧
      (UdpQueue.View metaRead payloadRead rowA'.tx
        [{ m with entry := .Outbound port .Held tos hopLimit df }] met' pay) ∧
      u.deferred_at = ss.udp.udp.deferred_at ∧
      u = { ss.udp.udp with rows := u.rows, source4 := bareIpLoopbackCidr.address } ∧
      rowA' = { rowA with address := none, checked4 := .Held, checked6 := .Unchecked, tx := rowA'.tx } ∧
      rowB' = { rowB with address := none, checked4 := .Held, checked6 := .Unchecked } := by
  let u := ss.udp.udp
  let ad := u.addresses
  obtain ⟨a', met', checkedA, flagA, keptRxA, keptBytes, queued, frameA⟩ :=
    bare_ip_loopback_check_queued_send rowA ad m met pay view wildA port tos hopLimit df entry localAddr ip remote
  let b' := { rowB with address := none, checked4 := SourceCheck.Held, checked6 := SourceCheck.Unchecked }
  have checkedB : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      rowB bareIpLoopbackCidr.address 0#u128 ad = ok b' :=
    bare_ip_loopback_check_empty_send rowB ad wildB emptyB
  let first : alloc.vec.Vec Row := ⟨u.rows.slice.set_opt 0#usize (some a')⟩
  let second : alloc.vec.Vec Row := ⟨first.slice.set_opt 1#usize (some b')⟩
  have count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 2#usize := by
    have len : u.rows.slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, rows, u]
    change (do let slice ← ok u.rows.slice; ok slice.len) = _
    exact thenOk (a := u.rows.slice) rfl (congrArg Result.ok len)
  have aRead : u.rows.slice.val[(0#usize : Usize).val]? = some rowA := by
    change ss.udp.udp.rows.slice.val[0]? = _
    rw [rows]
    rfl
  have firstRows : first.slice.val = [a', rowB] := by
    change (ss.udp.udp.rows.slice.set_opt 0#usize (some a')).val = _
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
    change ok (UdpEffect.source4Of ss.udp.udp.source4 (addressLists ad)) = _
    rw [src4]
    simp [UdpEffect.source4Of, show bareIpLoopbackCidr.address ≠ 0#u32 by unfold bareIpLoopbackCidr; decide]
  let next : AppVecUdpState := { u with rows := second, source4 := bareIpLoopbackCidr.address }
  refine ⟨next, a', b', met', ?_, secondRows, rfl, flagA, rfl, keptRxA, rfl, rfl, keptBytes,
    queued, rfl, rfl, frameA, rfl⟩
  unfold Udp.check_sources
  apply thenOk source
  apply thenOk count
  have src := src6
  exact thenOk (show Udp.check_sources_loop mem u.rows bareIpLoopbackCidr.address u.source6 ad 2#usize 0#usize =
      ok second by change Udp.check_sources_loop mem u.rows _ ss.udp.udp.source6 _ _ _ = _; rw [src]; exact loop) rfl

#print axioms bare_ip_loopback_udp_check_sources
#print axioms bare_ip_loopback_check_queued_send
#print axioms bare_ip_loopback_check_empty_send

end StackGlue.Poll
