import StackProofs.Effect.BindUdp
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Top.Glue.SocketSync
import UdpLayer.Top.BindSizes
import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.SliceWritten
import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Effect.Source4Of
import UdpLayer.Top.CheckSourcesUnsourced

/-! # UDP's sizes before the sockets are told of an address

A bind copies the interface's sizes to UDP's table. No later bind reads them there, and the word of the addresses writes
them again. So a program that binds its sockets before the interface has an address goes on as one whose table has no sizes
yet (`bind_udp_unsourced`, `sync_sockets_slow_sized`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {tcp : sockets.TcpMemory TM TE B G C O} {handle : sockets.UdpHandle}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The table with other sizes. -/
def sized (table : Table) (sizes : Usize × Usize) : Table :=
  { table with udp := { table.udp with size4_max := sizes.1, size6_max := sizes.2 } }

theorem bind_sized {table next : Table} {endpoint : sockets.ListenEndpoint} (sizes : Usize × Usize)
    (named : endpoint.port ≠ 0#u16)
    (run : sockets.udp_calls.UdpSockets.bind udp table handle endpoint = ok (.Ok (), next)) :
    sockets.udp_calls.UdpSockets.bind udp (sized table sizes) handle endpoint = ok (.Ok (), sized next sizes) := by
  generalize answered : (core.result.Result.Ok () : core.result.Result Unit sockets.udp.BindError) = answer at run ⊢
  cases udpSockets_checked_bind_of_run run with
  | checked _ _ _ _ found there free layer =>
    exact udpSockets_checked_bind_of_layer_run (before := sized table sizes) found there free
      (UdpLayerTop.bind_at_sized sizes.1 sizes.2 named layer)
  | _ => cases answered

/-- The sizes a sync finds are not read. -/
theorem sync_sockets_slow_sized (s : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (sizes : Usize × Usize) :
    iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s { set with udp := sized set.udp sizes } =
      iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s set := by
  have copy : ∀ sources addresses, iface.InterfaceOf.copy_to_udp lm.mem im.mem udp s (sized set.udp sizes) sources addresses =
      iface.InterfaceOf.copy_to_udp lm.mem im.mem udp s set.udp sources addresses := fun _ _ => by
    unfold iface.InterfaceOf.copy_to_udp
    simp only [udp_set_sizes_run]
    rfl
  unfold iface.InterfaceOf.sync_sockets_slow
  simp only [copy]

/-- A table on plain storage has only such rows when its list has. -/
theorem rows_unsourced {T : Type} {read : core.convert.AsRef T (Slice (fictionet_layer_udp.Socket U P))}
    {write : core.convert.AsMut T (Slice (fictionet_layer_udp.Socket U P))}
    {mem : fictionet_layer_udp.memory.Memory UM U P T Addr} {rows : T}
    {list : Slice (fictionet_layer_udp.Socket U P)} {back : Slice (fictionet_layer_udp.Socket U P) → T}
    (plain : mem.fictionet_corelayerRowsSelf_RowsSocketInst = layer.Rows.Blanket read write)
    (ref : read.as_ref rows = ok list) (edit : write.as_mut rows = ok (list, back)) (kept : back list = rows)
    (each : ∀ row ∈ list.val, UdpLayerTop.Unsourced row) : UdpLayerTop.RowsUnsourced mem rows := by
  refine ⟨list.len, ?_, fun i inside => ?_⟩
  · rw [plain]; simp [layer.Rows.Blanket.count, ref]
  · replace inside : i.val < list.val.length := inside
    have here : list.val[i.val]? = some list.val[i.val] := List.getElem?_eq_getElem inside
    refine ⟨list.val[i.val], fun row => back (list.set_opt i row), ?_, ?_, each _ (List.getElem_mem inside)⟩
    · rw [plain]
      change layer.Rows.Blanket.row_mut read write rows i = _
      unfold layer.Rows.Blanket.row_mut core.slice.Slice.get_mut
      rw [edit, ← here, Std.bind_ok, uncurry_apply_pair]
      exact SameVec.thenOk (a := (list.val[i.val]?, list.set_opt i)) rfl rfl
    · refine Eq.trans (congrArg back (Slice.ext _ _ ?_)) kept
      rw [Slice.set_opt_val_eq, list_set_opt_some, List.set_getElem_self]

/-- The table of a set that no sync has told of an address, and whose sockets name none. -/
structure UnsourcedTable (udp : sockets.UdpMemory UM UE U P Rows UdpAddresses)
    (table : sockets.udp.UdpSockets UM UE U P Rows UdpAddresses) : Prop where
  addresses : table.udp.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  source4 : table.udp.source4 = 0#u32
  source6 : table.udp.source6 = 0#u128
  rows : UdpLayerTop.RowsUnsourced udp.fictionet_layer_udpmemoryMemoryInst table.udp.rows

private theorem no_source :
    fictionet_layer_udp.source4_of udpAddressListInst 0#u32
      fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE = ok 0#u32 := by
  have reads (addresses : UdpAddresses) : UdpEffect.ReadsAs udpAddressListInst addresses
    ⟨addresses.v4.to_slice, addresses.v6.to_slice, addresses.any_ip⟩ := ⟨rfl, rfl, rfl⟩
  rw [UdpEffect.source4_of_eq (reads _)]
  unfold UdpEffect.source4Of fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  simp [Array.val_to_slice, Array.repeat_val, UdpEffect.source4Test]

theorem UnsourcedTable.sized {udp : sockets.UdpMemory UM UE U P Rows UdpAddresses}
    {table : sockets.udp.UdpSockets UM UE U P Rows UdpAddresses} (cold : UnsourcedTable udp table)
    (sizes : Usize × Usize) : UnsourcedTable udp (sized table sizes) :=
  ⟨cold.addresses, cold.source4, cold.source6, cold.rows⟩

/-- A bind of a named port, while the interface has no address and no socket names one. -/
theorem bind_udp_unsourced {udp : sockets.UdpMemory UM UE U P Rows UdpAddresses} {s : ifaceOn! lm im}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows UdpAddresses}
    {next : sockets.udp.UdpSockets UM UE U P Rows UdpAddresses} {endpoint : sockets.ListenEndpoint}
    (metas : UdpLayerRfc.Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (list : udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst = udpAddressListInst)
    (stores : ∀ old new, udp.set_addresses old new = ok new) (fresh : Unaddressed s.stack)
    (cold : UnsourcedTable udp set.udp) (named : endpoint.port ≠ 0#u16)
    (run : sockets.udp_calls.UdpSockets.bind udp set.udp handle endpoint = ok (.Ok (), next)) :
    iface.InterfaceOf.bind_udp lm.mem im.mem tcp udp s set handle endpoint =
      ok (.Ok (), { set with udp := sized next s.stack.sizes }) := by
  obtain ⟨no4, no6, off⟩ := fresh
  have all := all_addresses_empty s.stack no4 no6
  rw [off] at all
  refine StackEffect.bind_udp_iff.mpr ⟨_, sized set.udp s.stack.sizes, _,
    ⟨_, _, first_addresses_empty no4 no6, all, rfl⟩,
    copy_to_udp_iff.mpr ⟨_, _, stores _ _, ?_, rfl⟩, bind_sized _ named run, rfl⟩
  have checked := UdpLayerTop.check_sources_unsourced (u := (sized set.udp s.stack.sizes).udp) metas cold.rows cold.source4
    cold.source6 (by rw [list]; exact (congrArg _ cold.addresses).trans no_source)
  have same : { fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE with any_ip := false } =
      set.udp.udp.addresses :=
    cold.addresses.symm ▸ by unfold fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE; rfl
  rw [same]
  unfold syncedUdp
  rw [← cold.source4, ← cold.source6]
  exact checked

end StackGlue.Poll
