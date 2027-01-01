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

/-- A setting that takes no timestamp offset is written to its row, and TCP is due. -/
theorem loopback_give (before : TcpSockets) {row after : LoopbackTcpRow} {slot : Usize}
    {put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (rowMut : tcpRows.row_mut before.host.rows slot = ok (some row, put))
    (live : row.incarnation.state ≠ .Closed) (owned : row.orphaned = false)
    (now : before.now = 0#u64) (clock : before.host.clock = 0#u64) (rowNow : row.now = 0#u64)
    (applied : conn.Conn.apply_setting bRef bMut eRef eMut row setting = ok after)
    (noStamp : ∀ on, setting ≠ .Timestamps on) :
    sockets.tcp.TcpSockets.give vecTcpSocketsMemory before ⟨slot, row.generation⟩ setting =
      ok { before with host := { before.host with rows := put (some after) }, due_at := 0#u64, input := true, touched := true } := by
  have stamp : conn.Conn.takes_ts_offset bRef bMut eRef eMut after setting = ok false := by
    unfold conn.Conn.takes_ts_offset
    cases setting <;> first | exact (noStamp _ rfl).elim | (cases after.incarnation.state <;> simp)
  have same : ({ row with orphaned := false, now := 0#u64 } : LoopbackTcpRow) = row := by rw [← rowNow, ← owned]
  have run := (congrArg (conn.Conn.apply_setting bRef bMut eRef eMut · setting) same).trans applied
  unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input fictionet_layer_tcp.Tcp.host_call Tcp.host_set
    conn.Conn.matches_name
  cases state : row.incarnation.state <;> first | exact absurd state live | simp [now, show vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory from rfl,
    loopback_step_clock_zero before.host clock, rowMut, state, owned, rowNow, run, stamp]

private theorem give_echo_ack_delay (before : TcpSockets) (row : LoopbackTcpRow)
    (slot : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (rowMut : tcpRows.row_mut before.host.rows slot = ok (some row, put))
    (live : row.incarnation.state ≠ .Closed) (owned : row.orphaned = false)
    (now : before.now = 0#u64) (clock : before.host.clock = 0#u64) (rowNow : row.now = 0#u64) :
    sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory before ⟨slot, row.generation⟩
      sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED =
      ok { before with
        host := { before.host with rows := put (some { row with settings.ack_delay_ms := 0#u64 }) }
        due_at := 0#u64, input := true, touched := true } := by
  have applied : conn.Conn.apply_setting bRef bMut eRef eMut row (.AckDelayMs 0#u64) =
      ok { row with settings.ack_delay_ms := 0#u64 } := by
    unfold conn.Conn.apply_setting
    exact ite_eq_right (by decide)
  have give := loopback_give before rowMut live owned now clock rowNow applied nofun
  unfold sockets.tcp.TcpSockets.give_changed sockets.tcp.TcpSockets.give_each sockets.tcp.same_settings
    sockets.tcp.same_hop_limit sockets.tcp.same_algorithm sockets.tcp.is_cubic
  simp [sockets.tcp.Settings.OPENED, sockets.tcp.Settings.NEW, give]

/-- The settings that options ask for. -/
def settingsAsked (options : sockets.tcp.TcpOptions) : Result sockets.tcp.Settings := do
  let ack_delay_ms ← sockets.tcp.ack_delay_ms options.ack_delay
  let user_timeout_us ← sockets.tcp.user_timeout_us options.timeout
  let keep_alive_ms ← sockets.tcp.millis_or_far options.keep_alive
  ok { ack_delay_ms, timestamps := options.timestamps, nagle := options.nagle_enabled, hop_limit := none
       tos := options.tos, algorithm := options.congestion_control, user_timeout_us, keep_alive_ms }

/-- `set_options` on a socket with new settings writes its entry and gives its connection what changed. -/
theorem loopback_set_options (before : TcpSockets) {after : TcpSockets} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {generation : U64} {options : sockets.tcp.TcpOptions} {new : sockets.tcp.Settings}
    (handleRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory before handle = ok (.Ok slot))
    (entryRead : before.entries.slice.val[slot.val]? = some entry) (entryOpened : entry.opened = some generation)
    (oldSettings : entry.settings = sockets.tcp.Settings.NEW)
    (hop : options.hop_limit = none) (asked : settingsAsked options = ok new)
    (changed : sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory
      { before with entries := alloc.vec.Vec.mk (before.entries.slice.set_opt slot (some { entry with settings := new })) }
      ⟨slot, generation⟩ sockets.tcp.Settings.NEW new = ok after) :
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before handle options = ok (.Ok (), after) := by
  have entryRead' : (before.entries.slice.set_opt slot (some { entry with settings := new })).val[slot.val]? =
      some { entry with settings := new } := by
    have bound := (List.getElem?_eq_some_iff.mp entryRead).1
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    simp [bound]
  have read (entries : alloc.vec.Vec sockets.TcpEntry) :
      vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref entries = ok entries.slice := rfl
  have setting : sockets.tcp.TcpSockets.settings_at vecTcpSocketsMemory before slot = ok sockets.tcp.Settings.NEW := by
    unfold sockets.tcp.TcpSockets.settings_at
    rw [read, Std.bind_ok]
    change (do
      let ent ← ok before.entries.slice.val[slot.val]?
      match ent with
      | none => ok sockets.tcp.Settings.NEW
      | some e => ok e.settings) = _
    simp [entryRead, Bind.bind, Std.bind_ok, oldSettings]
  have named : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory
      { before with entries := alloc.vec.Vec.mk (before.entries.slice.set_opt slot (some { entry with settings := new })) } slot =
        ok (some ⟨slot, generation⟩) := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [read, Std.bind_ok]
    change (do
      let ent ← ok (before.entries.slice.set_opt slot (some { entry with settings := new })).val[slot.val]?
      match ent with
      | none => ok none
      | some value => match value.opened with
        | none => ok none
        | some gen => ok (some (⟨slot, gen⟩ : fictionet_interface_streams.tcp.TcpName))) = _
    rw [entryRead']
    simp [Bind.bind, Std.bind_ok, entryOpened]
  have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      before.entries.slice slot = ok (some entry, fun x => before.entries.slice.set_opt slot x) := by
    change ok (before.entries.slice.val[slot.val]?, _) = _
    rw [entryRead]
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries =
      ok (before.entries.slice, alloc.vec.Vec.mk) := rfl
  obtain ⟨_, delay, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, timeout, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, alive, asked⟩ := Library.bind_ok_inv asked
  obtain rfl := Library.ok_inj asked
  unfold sockets.tcp.TcpSockets.set_options
  simp only [handleRow, Std.bind_ok, hop, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, setting, delay, timeout,
    alive, write, entryMut, named, changed]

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
        entries := entries', due_at := 0#u64, input := true, touched := true }) :=
  loopback_set_options before handleRow entryRead entryOpened oldSettings rfl
    (by simp [settingsAsked, loopbackEchoTcpOptions, sockets.tcp.ack_delay_ms, sockets.tcp.user_timeout_us,
      sockets.tcp.millis_or_far, sockets.tcp.Settings.OPENED, sockets.tcp.MAX_ACK_DELAY_MS])
    (give_echo_ack_delay _ row slot put rowMut live owned now clock rowNow)

#print axioms loopback_echo_set_options_no_ack_delay

end StackGlue.Poll
