import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev TcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)

/-- The echo example explicitly disables delayed ACKs after the handshake. -/
def loopbackEchoTcpOptions : sockets.tcp.TcpOptions where
  ack_delay := none
  timeout := none
  keep_alive := none
  timestamps := false
  nagle_enabled := true
  hop_limit := none
  tos := 0#u8
  congestion_control := .Reno

private theorem give_echo_ack_delay (before : TcpSockets) (row : LoopbackTcpRow)
    (slot : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (rowMut : tcpRows.row_mut before.host.rows slot = ok (some row, put))
    (live : row.incarnation.state ≠ .Closed) (owned : row.orphaned = false)
    (now : before.now = 0#u64) (clock : before.host.clock = 0#u64) (rowNow : row.now = 0#u64) :
    let row' := { row with settings.ack_delay_ms := 0#u64 }
    sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory before ⟨slot, row.generation⟩
      sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED =
      ok { before with
        host := { before.host with rows := put (some row') }
        due_at := 0#u64, input := true, touched := true } := by
  intro row'
  let named : fictionet_interface_streams.tcp.TcpName := ⟨slot, row.generation⟩
  have applied : conn.Conn.apply_setting bRef bMut eRef eMut
      { row with now := TcpLayerHostSet.stepNow row 0#u64 } (.AckDelayMs 0#u64) = ok row' := by
    have stepped : ({ row with now := TcpLayerHostSet.stepNow row 0#u64 } : LoopbackTcpRow) = row := by
      unfold TcpLayerHostSet.stepNow
      rw [ite_eq_right (by rw [rowNow]; decide)]
    rw [stepped]
    have effect := (conn.Conn.apply_setting_effect bRef bMut eRef eMut row
      (.AckDelayMs 0#u64) _).mpr (.ackDelay 0#u64)
    simpa only [show ¬ ((0#u64 : U64) > 200#u64) by decide, ↓reduceIte] using effect
  have stamp : TcpLayerHostSet.setStamp before.host.key row' (.AckDelayMs 0#u64) = ok row' :=
    TcpLayerHostSet.setStamp_of_not_takes before.host.key rfl
  have native : Tcp.host_set vecTcpMemory before.host 0#u64 named (.AckDelayMs 0#u64) =
      ok (.Taken, { before.host with rows := put (some row') }) :=
    TcpLayerHostSet.host_set_taken vecTcpMemory before.host 0#u64 named (.AckDelayMs 0#u64) rowMut
      live rfl owned applied stamp
  have give : sockets.tcp.TcpSockets.give vecTcpSocketsMemory before named (.AckDelayMs 0#u64) =
      ok { before with
        host := { before.host with rows := put (some row') }
        due_at := 0#u64, input := true, touched := true } := by
    unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input
    have mem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
    simp only [Std.bind_ok, now, mem, TcpEffect.Tcp.host_call_eq,
      loopback_step_clock_zero before.host clock, Std.uncurry_apply_pair, native]
  have notSame : sockets.tcp.same_settings sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED =
      ok false := by
    unfold sockets.tcp.same_settings sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    unfold sockets.tcp.same_hop_limit sockets.tcp.same_algorithm sockets.tcp.is_cubic
    simp only [Std.bind_ok]
    rfl
  have sameHop : sockets.tcp.same_hop_limit sockets.tcp.Settings.OPENED.hop_limit
      sockets.tcp.Settings.NEW.hop_limit = ok true := by
    unfold sockets.tcp.same_hop_limit sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    rfl
  have sameAlg : sockets.tcp.same_algorithm sockets.tcp.Settings.OPENED.algorithm
      sockets.tcp.Settings.NEW.algorithm = ok true := by
    unfold sockets.tcp.same_algorithm sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED sockets.tcp.is_cubic
    simp only [Std.bind_ok]
    rfl
  unfold sockets.tcp.TcpSockets.give_changed sockets.tcp.TcpSockets.give_each
  rw [notSame, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, sameHop, sameAlg, Std.bind_ok]
  have delay : sockets.tcp.Settings.OPENED.ack_delay_ms = 0#u64 := by unfold sockets.tcp.Settings.OPENED; rfl
  have delayChanged :
      (sockets.tcp.Settings.OPENED.ack_delay_ms != sockets.tcp.Settings.NEW.ack_delay_ms) = true := by
    unfold sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW
    decide
  rw [delayChanged, ite_eq_left rfl, delay, give, Std.bind_ok]
  simp [sockets.tcp.Settings.OPENED, sockets.tcp.Settings.NEW]

/-- Exact native writeback when setting a live echo socket's ACK delay to zero. -/
theorem loopback_echo_set_options_no_ack_delay
    (before : TcpSockets) (handle : sockets.TcpHandle) (slot : Usize)
    (entry : sockets.TcpEntry) (row : LoopbackTcpRow)
    (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (handleRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory before handle = ok (.Ok slot))
    (entryRead : before.entries.slice.val[slot.val]? = some entry)
    (entryOpened : entry.opened = some row.generation)
    (oldSettings : entry.settings = sockets.tcp.Settings.NEW)
    (rowMut : tcpRows.row_mut before.host.rows slot = ok (some row, put))
    (live : row.incarnation.state ≠ .Closed) (owned : row.orphaned = false)
    (now : before.now = 0#u64) (clock : before.host.clock = 0#u64) (rowNow : row.now = 0#u64) :
    let entry' := { entry with settings := sockets.tcp.Settings.OPENED }
    let row' := { row with settings.ack_delay_ms := 0#u64 }
    let entries' := alloc.vec.Vec.mk (before.entries.slice.set_opt slot (some entry'))
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before handle loopbackEchoTcpOptions =
      ok (.Ok (), { before with
        host := { before.host with rows := put (some row') }
        entries := entries', due_at := 0#u64, input := true, touched := true }) := by
  intro entry' row' entries'
  let named : fictionet_interface_streams.tcp.TcpName := ⟨slot, row.generation⟩
  let updated := { before with entries := entries' }
  have entryRead' : entries'.slice.val[slot.val]? = some entry' := by
    change (before.entries.slice.set_opt slot (some entry')).val[slot.val]? = some entry'
    have bound : slot.val < before.entries.slice.val.length := List.getElem?_eq_some_iff.mp entryRead |>.1
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    simp [bound]
  let publicSettings : sockets.tcp.Settings := {
    ack_delay_ms := 0#u64
    timestamps := false
    nagle := true
    hop_limit := none
    tos := 0#u8
    algorithm := .Reno
    user_timeout_us := sockets.tcp.FAR
    keep_alive_ms := sockets.tcp.FAR }
  have optionsNew : publicSettings = sockets.tcp.Settings.OPENED := by
    unfold sockets.tcp.Settings.OPENED
    rfl
  have newName : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory updated slot = ok (some named) := by
    unfold sockets.tcp.TcpSockets.name_at
    have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref updated.entries =
        ok entries'.slice := rfl
    rw [read, Std.bind_ok]
    change (do
      let ent ← ok entries'.slice.val[slot.val]?
      match ent with
      | none => ok none
      | some value => match value.opened with
        | none => ok none
        | some gen => ok (some (⟨slot, gen⟩ : fictionet_interface_streams.tcp.TcpName))) = _
    simp [entryRead', Bind.bind, Std.bind_ok, entry', entryOpened, named]
  have setting : sockets.tcp.TcpSockets.settings_at vecTcpSocketsMemory before slot =
      ok sockets.tcp.Settings.NEW := by
    unfold sockets.tcp.TcpSockets.settings_at
    have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries =
        ok before.entries.slice := rfl
    rw [read, Std.bind_ok]
    change (do
      let ent ← ok before.entries.slice.val[slot.val]?
      match ent with
      | none => ok sockets.tcp.Settings.NEW
      | some e => ok e.settings) = _
    simp [entryRead, Bind.bind, Std.bind_ok, oldSettings]
  have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      before.entries.slice slot = ok (some entry, fun x => before.entries.slice.set_opt slot x) := by
    change ok (before.entries.slice.val[slot.val]?, _) = _
    rw [entryRead]
  have write := show vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries =
      ok (before.entries.slice, alloc.vec.Vec.mk) from rfl
  have changeSettings := give_echo_ack_delay updated row slot put rowMut live owned now clock rowNow
  have noClamp : ¬ (0#u64 : U64) > sockets.tcp.MAX_ACK_DELAY_MS := by
    unfold sockets.tcp.MAX_ACK_DELAY_MS
    decide
  unfold sockets.tcp.TcpSockets.set_options
  simp only [handleRow, Std.bind_ok, loopbackEchoTcpOptions, Std.uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte, setting, sockets.tcp.ack_delay_ms, sockets.tcp.user_timeout_us,
    sockets.tcp.millis_or_far, write, entryMut, noClamp]
  have closedSettings : ({
      ack_delay_ms := 0#u64
      timestamps := false
      nagle := true
      hop_limit := none
      tos := 0#u8
      algorithm := .Reno
      user_timeout_us := sockets.tcp.FAR
      keep_alive_ms := sockets.tcp.FAR } : sockets.tcp.Settings) = sockets.tcp.Settings.OPENED :=
    optionsNew
  simp only [closedSettings]
  change (do
    let nextName ← sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory updated slot
    match nextName with
    | none => ok ((.Ok () : core.result.Result Unit sockets.tcp.OptionsError), updated)
    | some nextName =>
      let modified ← sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory updated nextName
        sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
      ok ((.Ok () : core.result.Result Unit sockets.tcp.OptionsError), modified)) = _
  simp only [newName, bind_tc_ok]
  rw [show sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory updated named
      sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED = ok _ from changeSettings, bind_tc_ok]

#print axioms loopback_echo_set_options_no_ack_delay

end StackGlue.Poll
