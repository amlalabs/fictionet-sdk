import StackProofs.Top.Glue.PollPublicPollJoinSocketsCopy
import StackProofs.Top.Glue.PollReturnsCopied
import StackProofs.Top.Glue.PollReturnsSyncSockets
import StackProofs.Top.Glue.PollReturnsUdpReceive
import StackProofs.Top.Glue.PollReturnsUdpSocket
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd
import UdpLayer.Step.BindAt
import UdpLayer.Effect.PortShared
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Effect.EphemeralDraw
import UdpLayer.Lemmas.QueueRevoke

/-! # `bind` and the two bootstrap calls of a UDP socket return

The search for a free port looks at each of the 64,512 ports once. The checks of the queued sends
run over a queue that every reached state keeps well formed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "rowsIn" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Every send queue of the rows is well formed. -/
private def SendsRead (mem : memory.Memory UM U P Rows Addr) (rows : Rows) : Prop :=
  ∀ slot row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot = ok (some row) →
    ∃ sent metas octets, UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx sent metas octets

private theorem port_overlaps_returns (storage : UdpStorageLaws mem) {host : Udp UM U P Rows Addr} {count : Usize}
    (counts : layer.Rows.count rowsIn host.rows = ok count)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ b, Udp.port_overlaps mem host req = ok b := by
  obtain ⟨b, run, _⟩ := port_overlaps_loop_spec (X := UM) mem host.rows req count (fun i => by
    obtain ⟨o, _, read, _⟩ := storage.rows.1 host.rows i
    exact ⟨o, read⟩) count.val 0#usize (by simp) (by simp)
  refine ⟨b, ?_⟩
  unfold Udp.port_overlaps
  rw [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count host.rows = ok count from counts, Std.bind_ok]
  exact run

private theorem select_loop_returns (storage : UdpStorageLaws mem) {host : Udp UM U P Rows Addr} {count : Usize}
    (counts : layer.Rows.count rowsIn host.rows = ok count)
    (address : Option addresses.Address) (remote : Option (addresses.Address × U16)) :
    ∀ (left : Nat) (port : U16) (remaining : U32), remaining.val = left →
      ∃ found, Udp.select_ephemeral_loop mem host address remote port remaining = ok found := by
  intro left
  induction left with
  | zero =>
    intro port remaining none_
    rw [Udp.select_ephemeral_loop.eq_def, ite_eq_right (by
      intro more; change (0#u32).val < remaining.val at more; omega)]
    exact ⟨_, rfl⟩
  | succ left ih =>
    intro port remaining some_
    rw [Udp.select_ephemeral_loop.eq_def, ite_eq_left (show remaining > 0#u32 by
      change (0#u32).val < remaining.val; rw [some_]; exact Nat.succ_pos _)]
    obtain ⟨taken, overlaps⟩ := port_overlaps_returns storage counts ⟨address, port, remote⟩
    rw [overlaps, Std.bind_ok]
    cases taken with
    | false => exact ⟨_, rfl⟩
    | true =>
      obtain ⟨less, subtracts, lessVal⟩ := Library.ok_of_spec (U32.sub_spec (x := remaining) (y := 1#u32)
        (by rw [some_]; exact Nat.succ_le_succ (Nat.zero_le _)))
      obtain ⟨next, moves⟩ : ∃ next, (if port = EPHEMERAL_MAX then ok EPHEMERAL_MIN else port + 1#u16) = ok next := by
        split
        · exact ⟨_, rfl⟩
        · rename_i below
          have below : port.val ≠ 65535 := fun top => below (UScalar.eq_of_val_eq (by
            rw [top]; unfold EPHEMERAL_MAX; rfl))
          obtain ⟨next, adds, _⟩ := Library.ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by scalar_tac))
          exact ⟨next, adds⟩
      simp only [↓reduceIte, moves, subtracts, Std.bind_ok]
      exact ih next less (by
        have := lessVal.1
        have one : (1#u32).val = 1 := rfl
        omega)

private theorem select_ephemeral_returns (storage : UdpStorageLaws mem) {host : Udp UM U P Rows Addr} {count : Usize}
    (counts : layer.Rows.count rowsIn host.rows = ok count)
    (address : Option addresses.Address)
    (remote : Option (addresses.Address × U16)) (rand : U32) :
    ∃ found, Udp.select_ephemeral mem host address remote rand = ok found := by
  have many : EPHEMERAL_COUNT.val = 64512 := by unfold EPHEMERAL_COUNT; rfl
  have least : EPHEMERAL_MIN.val = 1024 := by unfold EPHEMERAL_MIN; rfl
  obtain ⟨rest, divides, restVal⟩ := Library.ok_of_spec
    (U32.rem_spec (x := rand) (y := EPHEMERAL_COUNT) (by rw [many]; decide))
  have small : (UScalar.cast .U16 rest).val < 64512 := by
    have : rest.val < 64512 := by rw [restVal, many]; exact Nat.mod_lt _ (by decide)
    rw [UScalar.cast_val_eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  obtain ⟨port, adds, _⟩ := Library.ok_of_spec
    (U16.add_spec (x := EPHEMERAL_MIN) (y := UScalar.cast .U16 rest) (by scalar_tac))
  unfold Udp.select_ephemeral
  simp only [divides, Std.bind_ok, lift, adds]
  exact select_loop_returns storage counts address remote _ port EPHEMERAL_COUNT rfl

private theorem bind_row_returns (storage : UdpStorageLaws mem) {host : Udp UM U P Rows Addr}
    (queues : SendsRead mem host.rows) {lists : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst host.addresses lists) (at_ : Usize)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ answer, Udp.bind_row mem host at_ req = ok answer := by
  unfold Udp.bind_row
  obtain ⟨found, _, read, place⟩ := storage.rows.1 host.rows at_
  rw [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut host.rows at_ = _ from place, Std.bind_ok,
    Std.uncurry_apply_pair]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    obtain ⟨_, _, _, view⟩ := queues at_ row read
    obtain ⟨outcome, bound, run, same⟩ : ∃ outcome bound, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst row req = ok (outcome, bound) ∧ bound.tx = row.tx := by
      unfold Socket.bind
      split <;> simp [UdpEffect.socket_receive_port_eq]
    obtain ⟨_, _, _, checked⟩ := UdpQueue.check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst (UdpLayerRfc.Lawful.of_chain storage.metas) bound (by rw [same]; exact view)
      host.source4 host.source6 host.addresses lists reads
    simp only [run, Std.bind_ok, uncurry_apply_pair, checked.call]
    exact ⟨_, rfl⟩

private theorem unbound_returns (storage : UdpStorageLaws mem) (row : Socket U P) :
    ∃ free, Socket.unbound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst row = ok free := by
  obtain ⟨_, _, met, -⟩ := storage.metas row.rx.meta
  obtain ⟨_, _, pay, -⟩ := storage.payload row.rx.payload
  unfold Socket.unbound
  split
  · simp only [UdpLayerSim.sizes_of_reads met pay, memory.QueueSizes.none, Std.bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- `bind_at` returns on any row, for any request. -/
theorem udp_bind_at_returns (storage : UdpStorageLaws mem) {host : Udp UM U P Rows Addr} {count : Usize}
    (counts : layer.Rows.count rowsIn host.rows = ok count) (queues : SendsRead mem host.rows) {c : Cfg}
    (config : SimConfig mem c host.source4 host.source6 host.size4_max host.size6_max host.addresses) (at_ : Usize) (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ answer, Udp.bind_at mem host at_ req = ok answer := by
  obtain ⟨invalid, run, _⟩ :=
    bind_invalid_spec mem config.cfg_ok (s := host) config.source4 config.source6 config.addresses req
  unfold Udp.bind_at
  rw [run, Std.bind_ok]
  cases invalid with
  | some _ => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨found, _, read, _⟩ := storage.rows.1 host.rows at_
    simp only [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row host.rows at_ = _ from read, Std.bind_ok]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some row =>
      dsimp only
      obtain ⟨free, asked⟩ := unbound_returns storage row
      rw [asked, Std.bind_ok]
      split
      case isFalse => exact ⟨_, rfl⟩
      split
      · simp only [ephemeral_draw_eq, Std.bind_ok, lift]
        obtain ⟨port, select⟩ := select_ephemeral_returns storage
          (host := { host with ephemeral_binds := core.num.U64.wrapping_add host.ephemeral_binds 1#u64 }) counts
          req.address req.remote (drawOf host.ephemeral_key host.ephemeral_binds)
        rw [select, Std.bind_ok]
        cases port with
        | none => exact ⟨_, rfl⟩
        | some port =>
          dsimp only
          exact bind_row_returns storage
            (host := { host with ephemeral_binds := core.num.U64.wrapping_add host.ephemeral_binds 1#u64 }) queues config.addresses at_ _
      · obtain ⟨taken, overlaps⟩ := port_overlaps_returns storage counts req
        rw [overlaps, Std.bind_ok]
        cases taken with
        | true => exact ⟨_, rfl⟩
        | false => exact bind_row_returns storage queues config.addresses at_ _

private theorem rows_ok (rows : RowsLawful rowsIn) : RowsOk rowsIn :=
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨rows.1, rows.2.1⟩, rows.2.2.1, rows.2.2.2⟩

theorem udp_permit_bootstrap_returns (storage : UdpStorageLaws mem) (rows : RowsOk rowsIn)
    {host : Udp UM U P Rows Addr} {count : Usize} (counts : layer.Rows.count rowsIn host.rows = ok count)
    (queues : SendsRead mem host.rows) {boot : Bootstrap} (mode : mem.BOOTSTRAP = ok boot) (at_ : Usize) :
    ∃ answer, Udp.permit_bootstrap mem host at_ = ok answer := by
  unfold Udp.permit_bootstrap
  obtain ⟨here, acquires⟩ : ∃ b, BootstrapMode.acquiring mem host.bootstrap = ok b := by
    unfold BootstrapMode.acquiring
    rw [mode]
    cases boot <;> cases host.bootstrap.mode <;> simp
  rw [acquires, Std.bind_ok]
  cases here with
  | false => exact ⟨_, rfl⟩
  | true =>
    obtain ⟨found, _, read, _⟩ := storage.rows.1 host.rows at_
    simp only [↓reduceIte, show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row host.rows at_ = _ from read,
      Std.bind_ok]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some row =>
      obtain ⟨shared, shares, _⟩ := UdpEffect.port_shared_spec mem rows.law host at_ row.port count counts
      obtain ⟨after, revokes, _⟩ := UdpEffect.revoke_ended_spec mem rows.law rows.none_back host row.port count counts
        (fun j s _ there => by
          obtain ⟨_, _, _, view⟩ := queues j s there
          obtain ⟨_, _, out⟩ := UdpQueue.revoke_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst
            (UdpLayerRfc.Lawful.of_chain storage.metas) view row.port
          exact ⟨_, out.call⟩)
      dsimp only
      cases held : row.bootstrap with
      | Off | Acquiring =>
        simp only [Std.bind_ok]
        split
        · exact ⟨_, rfl⟩
        split
        · exact ⟨_, rfl⟩
        rw [shares, Std.bind_ok]
        cases shared with
        | true => exact ⟨_, rfl⟩
        | false =>
          obtain ⟨one, _, _, placeOne⟩ := storage.rows.1 host.rows at_
          obtain ⟨two, _, _, placeTwo⟩ := storage.rows.1 after at_
          first
            | (simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, placeOne, uncurry_apply_pair]
               cases one <;> exact ⟨_, rfl⟩)
            | (simp only [Bool.false_eq_true, ↓reduceIte, revokes, Std.bind_ok, placeTwo, uncurry_apply_pair]
               cases two <;> exact ⟨_, rfl⟩)

theorem udp_end_bootstrap_returns (storage : UdpStorageLaws mem) (host : Udp UM U P Rows Addr) (at_ : Usize) :
    ∃ after, Udp.end_bootstrap mem host at_ = ok after := by
  unfold Udp.end_bootstrap
  obtain ⟨found, _, _, place⟩ := storage.rows.1 host.rows at_
  rw [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut host.rows at_ = _ from place, Std.bind_ok,
    Std.uncurry_apply_pair]
  cases found <;> exact ⟨_, rfl⟩

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

private theorem PublicReached.sendsRead (reached : PublicReached p before model) :
    SendsRead p.udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.udp.rows :=
  fun slot row read => (reached.udpQueuesRead slot row read).2

/-- A bind on UDP's table returns. -/
private theorem PublicReached.tableBind_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (endpoint : sockets.ListenEndpoint) :
    ∃ r, sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok r := by
  obtain ⟨_, _, _, state⟩ := reached.udp.carrier.rows
  unfold sockets.udp_calls.UdpSockets.bind
  rcases udp_row_of_returns before.sockets.udp handle with refused | ⟨slot, found⟩
  · simp [refused]
  obtain ⟨row, _, read, _⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows slot
  rw [found, Std.bind_ok]
  simp only [read, Std.bind_ok]
  cases row with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    obtain ⟨⟨outcome, after⟩, run⟩ := udp_bind_at_returns p.storage.udpLayer state.body.count reached.sendsRead
      state.body.config slot ⟨endpoint.address, endpoint.port, none⟩
    simp only [run, Std.bind_ok, uncurry_apply_pair]
    cases outcome with
    | Bound _ => exact ⟨_, rfl⟩
    | Refused why => cases why <;> exact ⟨_, rfl⟩

/-- A public bind is one on the table of the state that the copy of the settings leaves. -/
theorem PublicReached.bindUdp_returns (reached : PublicReached p before model) (set : AddressesSet p)
    (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint) :
    (PublicAsk.bindUdp handle minted endpoint : PublicAsk p).Returns before := by
  obtain ⟨sources, first⟩ := first_addresses_returns before.ifaceState.stack
  obtain ⟨addresses, all⟩ := all_addresses_returns before.ifaceState.stack
  have reread : StackEffect.AddressesReread before.ifaceState _ := ⟨sources, addresses, first, all, rfl⟩
  obtain ⟨_, copy, _⟩ := copy_to_udp_returns reached.pollTables.udp set _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _⟩ := PublicPollAt.copyToUdp reached reread copy
  obtain ⟨⟨answer, _⟩, bind⟩ := PublicReached.tableBind_returns there handle endpoint
  exact ⟨answer, _, StackEffect.bind_udp_iff.mpr ⟨_, _, _, reread, copy, bind, rfl⟩⟩

theorem PublicReached.permitBootstrap_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.permitBootstrap handle minted : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  obtain ⟨_, _, _, state⟩ := reached.udp.carrier.rows
  unfold sockets.SocketSet.permit_ipv4_bootstrap
  rcases udp_row_of_returns before.sockets.udp handle with refused | ⟨slot, found⟩
  · simp [refused]
  obtain ⟨⟨answer, after⟩, run⟩ := udp_permit_bootstrap_returns p.storage.udpLayer
    (rows_ok p.storage.udpLayer.rows) state.body.count reached.sendsRead state.body.boot.mode slot
  simp only [found, run, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | Err _ => exact ⟨_, rfl⟩
  | Ok _ =>
    obtain ⟨bit, high⟩ : ∃ bit, AUX_GEN_BIT = ok bit := by
      obtain ⟨_, shifts, _⟩ := Library.ok_of_spec
        (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
      exact ⟨_, by unfold AUX_GEN_BIT; exact shifts⟩
    unfold facade.aux_gen_set
    simp [high]

theorem PublicAsk.endBootstrap_returns (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) :
    (PublicAsk.endBootstrap handle minted : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  exact socketSet_end_ipv4_bootstrap_returns p.tcp before.sockets handle
    ((udp_row_of_returns before.sockets.udp handle).elim (⟨_, ·⟩) fun ⟨_, found⟩ => ⟨_, found⟩)
    fun slot => udp_end_bootstrap_returns p.storage.udpLayer before.sockets.udp.udp slot

#print axioms PublicReached.bindUdp_returns
#print axioms PublicReached.permitBootstrap_returns
#print axioms PublicAsk.endBootstrap_returns

end StackGlue.Poll
