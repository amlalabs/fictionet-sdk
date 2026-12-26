import StackProofs.Effect.BindUdp
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeEgressCore
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Top.Glue.SocketSync
import UdpLayer.Top.BindSizes
import StackProofs.Lemmas.SameVec
import UdpLayer.Effect.Source4Of
import UdpLayer.Top.CheckSourcesUnsourced

/-! # UDP's sizes before the first poll

A bind copies the interface's sizes to UDP's table. No call of the program reads them there, and the first poll
writes them again. So a program that binds its sockets before the interface has an address sends, reads and polls as
one whose table has no sizes yet (`bind_udp_unsourced`, `send_slice_sized`, `recv_slice_sized`, `poll_sized`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {R MB : Usize} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {tcp : sockets.TcpMemory TM TE B G C O} {handle : sockets.UdpHandle}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The table with other sizes. -/
def sized (table : Table) (sizes : Usize × Usize) : Table :=
  { table with udp := { table.udp with size4_max := sizes.1, size6_max := sizes.2 } }

local macro "pop" value:rcasesPat "from" run:ident : tactic => `(tactic|
  (obtain ⟨$value, step, $run⟩ := Library.bind_ok_inv $run
   simp only [step, Std.bind_ok, uncurry_apply_pair] at $run:ident ⊢; clear step))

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

theorem send_slice_sized {table next : Table} {stack : Stack R MB} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer} (sizes : Usize × Usize)
    (run : sockets.udp_calls.UdpSockets.send_slice udp table stack handle data to_ = ok (answer, next)) :
    sockets.udp_calls.UdpSockets.send_slice udp (sized table sizes) stack handle data to_ =
      ok (answer, sized next sizes) := by
  have rowOf : sockets.udp.UdpSockets.row_of udp (sized table sizes) handle =
    sockets.udp.UdpSockets.row_of udp table handle := rfl
  have ends (entries : UE) (at_ mode len) :
      sockets.udp_calls.UdpSockets.ends_now udp { sized table sizes with entries } stack at_ mode to_ len =
        sockets.udp_calls.UdpSockets.ends_now udp { table with entries } stack at_ mode to_ len := rfl
  dsimp only [sized] at ends
  unfold sockets.udp_calls.UdpSockets.send_slice at run ⊢
  rw [rowOf]
  pop _ from run
  split at run
  · dsimp only [sized]
    pop ⟨_, _⟩ from run
    pop ⟨_, _⟩ from run
    split at run
    · cases Library.ok_inj run; rfl
    · simp only [ends]
      pop _ from run
      pop _ from run
      split at run
      · rename_i ends
        obtain ⟨_, _, _⟩ := ends
        pop ⟨_, _⟩ from run
        split at run
        · cases Library.ok_inj run; rfl
        · pop ⟨_, _⟩ from run
          split at run <;> rename_i pushed <;> simp only [pushed, ite_true, Bool.false_eq_true, ite_false] <;>
            cases Library.ok_inj run <;> rfl
      · pop _ from run
        cases Library.ok_inj run; rfl
  · cases Library.ok_inj run; rfl

theorem recv_slice_sized {table next : Table} {out filled : Slice U8} {answer} (sizes : Usize × Usize)
    (run : sockets.udp_calls.UdpSockets.recv_slice udp table handle out = ok (answer, next, filled)) :
    sockets.udp_calls.UdpSockets.recv_slice udp (sized table sizes) handle out =
      ok (answer, sized next sizes, filled) := by
  have rowOf : sockets.udp.UdpSockets.row_of udp (sized table sizes) handle =
    sockets.udp.UdpSockets.row_of udp table handle := rfl
  unfold sockets.udp_calls.UdpSockets.recv_slice at run ⊢
  rw [rowOf]
  pop _ from run
  split at run
  · dsimp only [sized]
    pop ⟨_, _⟩ from run
    split at run
    · cases Library.ok_inj run; rfl
    · pop _ from run
      split at run
      · cases Library.ok_inj run; rfl
      · pop _ from run
        split at run <;> rename_i few
        · rw [ite_eq_left few]; cases Library.ok_inj run; rfl
        · rw [ite_eq_right few]
          pop _ from run
          pop _ from run
          pop _ from run
          cases Library.ok_inj run; rfl
  · cases Library.ok_inj run; rfl

/-- The sizes a sync finds are not read. -/
theorem sync_sockets_slow_sized (s : iface.InterfaceOf R MB) (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (sizes : Usize × Usize) :
    iface.InterfaceOf.sync_sockets_slow tcp udp s { set with udp := sized set.udp sizes } =
      iface.InterfaceOf.sync_sockets_slow tcp udp s set := by
  have copy : ∀ sources addresses, iface.InterfaceOf.copy_to_udp udp s (sized set.udp sizes) sources addresses =
      iface.InterfaceOf.copy_to_udp udp s set.udp sources addresses := fun _ _ => by
    unfold iface.InterfaceOf.copy_to_udp
    simp only [udp_set_sizes_run]
    rfl
  unfold iface.InterfaceOf.sync_sockets_slow
  simp only [copy]

/-- The first poll writes the sizes, so it does the same whatever they are. -/
theorem poll_sized {driver : device.Device D} {s : iface.InterfaceOf R MB} {dev : D}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (sizes : Usize × Usize) (first : set.config_gen = 0#u64)
    (told : s.stack.config_gen ≠ 0#u64) (unchanged : s.changed = false) :
    iface.InterfaceOf.poll driver tcp udp s s.now dev { set with udp := sized set.udp sizes } =
      iface.InterfaceOf.poll driver tcp udp s s.now dev set := by
  have stale : (set.config_gen != s.stack.config_gen) = true := by rw [first]; simpa using told.symm
  have medium (ip : Bool) (table : Table) := poll_medium_dispatch ip driver tcp udp s s s s.now s.now dev
    { set with udp := table } (borrow_advance_time_same s) (by simp [unchanged])
  have same := sync_sockets_slow_sized (tcp := tcp) (udp := udp) s (clockedSockets set s.stack.last_now) sizes
  have flag : facade.has_aux_flag set.config_gen = ok false := by rw [first]; exact borrowed_has_aux_flag_zero
  rw [poll_dispatch, poll_dispatch]
  split <;> rw [medium _ (sized set.udp sizes), medium _ set.udp] <;>
    simp only [stale, flag, ite_true, Std.bind_ok, Bool.false_eq_true, ite_false] <;>
    exact congrArg₂ Std.bind same rfl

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
theorem bind_udp_unsourced {udp : sockets.UdpMemory UM UE U P Rows UdpAddresses} {s : iface.InterfaceOf R MB}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows UdpAddresses}
    {next : sockets.udp.UdpSockets UM UE U P Rows UdpAddresses} {endpoint : sockets.ListenEndpoint}
    (metas : UdpLayerRfc.Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (list : udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst = udpAddressListInst)
    (stores : ∀ old new, udp.set_addresses old new = ok new) (fresh : Unaddressed s.stack)
    (cold : UnsourcedTable udp set.udp) (named : endpoint.port ≠ 0#u16)
    (run : sockets.udp_calls.UdpSockets.bind udp set.udp handle endpoint = ok (.Ok (), next)) :
    iface.InterfaceOf.bind_udp tcp udp s set handle endpoint =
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
