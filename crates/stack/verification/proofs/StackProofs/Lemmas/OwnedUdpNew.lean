import StackProofs.Lemmas.EmptyQueue
import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Top.New
import UdpLayer.Top.NoAddresses
import UdpLayer.Top.RefitRow

/-! # UDP on the heap: a new row: `Udp::new` takes the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open StackEffect.StorageSliceVec SameVec

set_option autoImplicit false

namespace StackEffect

/-- `Udp::new` on `config.sockets` unbound sockets, each on two empty queues of a size it can have, and with no addresses
yet, always gives a host on these rows. The queues are vectors, and the rows may be any table that reads as those
sockets. -/
theorem udp_new_answers {UM Rows : Type} {mem : memory.Memory UM (alloc.vec.Vec Meta) (alloc.vec.Vec U8) Rows UdpAddresses}
    {boot : Bootstrap} (booted : mem.BOOTSTRAP = ok boot)
    (metaRef : mem.coreconvertAsRefSelf_MetaSliceMetaInst = alloc.vec.Vec.Insts.CoreConvertAsRefSlice Meta)
    (byteRef : mem.coreconvertAsRefSelf_PayloadSliceU8Inst = alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8)
    (addresses : mem.AddressListInst = udpAddressListInst)
    (rowsOk : UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (config : memory.Config) {rows : Rows}
    {table : List VecUdpRow} (each : ∀ row ∈ table, ∃ sizes, UdpLayerTop.SizesFit sizes ∧ row = emptySocket sizes)
    (length : table.length = config.sockets.val)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok config.sockets)
    (read : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok table[i.val]?) (key : Std.Array U8 32#usize) :
    ∃ host, Udp.new mem config { memory.HostConfig.ZERO with ephemeral_key := key }
        { rows, addresses := memory.AddressesArrayU324ArrayU1284.NONE } = ok (some host) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count host.rows = ok config.sockets := by
  obtain ⟨_, reads, no_group, no_any_ip⟩ := UdpLayerSim.no_addresses_read
  have empty {i sock} (is : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock)) :=
    each sock (List.mem_of_getElem? (Library.ok_inj ((read i).symm.trans is)))
  obtain ⟨made, run, takes, rows⟩ := UdpLayerSim.udp_new_answers (mem := mem) rowsOk
    config { memory.HostConfig.ZERO with ephemeral_key := key }
    { rows, addresses := memory.AddressesArrayU324ArrayU1284.NONE } booted counted (by rw [addresses]; exact reads)
    (fun i sock below is => by
      obtain ⟨_, _, rfl⟩ := empty is
      rw [metaRef, byteRef]
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)
  obtain ⟨host, rfl⟩ := Option.isSome_iff_exists.mp <| takes.mpr
    ⟨⟨.inl (by simp [memory.HostConfig.ZERO]), .inl (by simp [memory.HostConfig.ZERO]), no_group, no_any_ip, le_rfl⟩,
      fun i below => ⟨_, (read i).trans (congrArg ok (List.getElem?_eq_getElem (length ▸ below)))⟩, fun i sock below is => by
        obtain ⟨sizes, fit, rfl⟩ := empty is
        rw [metaRef, byteRef]
        exact ⟨_, _, _, fit.size, empty_socket_fits sizes fit.entries fit.octets⟩⟩
  exact ⟨host, run, rows host rfl⟩

end StackEffect
