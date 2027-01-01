import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptions
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckQuiet

/-! # A program turns the keep-alives of the accepted connection on

The handshake is over and all is acknowledged, so the connection then has a time for its first keep-alive. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private abbrev TcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The settings a socket is made with, and a keep-alive each second. -/
def keepAliveOptions : sockets.tcp.TcpOptions where
  ack_delay := some ⟨0#u64, 10000000#u32, by decide⟩
  timeout := none
  keep_alive := some ⟨1#u64, 0#u32, by decide⟩
  timestamps := false
  nagle_enabled := true
  hop_limit := none
  tos := 0#u8
  congestion_control := .Reno

variable {row : LoopbackTcpRow}

private theorem finite : (1000#u64 : U64) ≠ core.num.U64.MAX := by decide

private theorem longest : ∃ most, alive.MAX_IDLE_MS = ok most ∧ 1000 ≤ most.val := by
  obtain ⟨most, run, value⟩ := Library.ok_of_spec (U64.div_spec (x := seq.FAR) (y := 4#u64) (by decide))
  refine ⟨most, by unfold alive.MAX_IDLE_MS; exact run, ?_⟩
  rw [value]; unfold seq.FAR; decide

/-- A live connection that missed no answer to a keep-alive works out when its user timeout is due. -/
private theorem user_timeout_runs (state : row.incarnation.state = .Established)
    (answered : row.incarnation.probes_unanswered = 0#u8) (window : row.incarnation.send.window ≠ 0#u64) :
    ∃ due, alive.Conn.user_timeout_deadline bRef bMut eRef eMut row = ok due := by
  have answer : ∃ b, alive.Conn.resend_answered bRef bMut eRef eMut row = ok b := by
    unfold alive.Conn.resend_answered; cases row.incarnation.probe_answered <;> exact ⟨_, Std.bind_ok _ _⟩
  have waits : ∃ b, alive.Conn.undelivered bRef bMut eRef eMut row = ok b := by
    unfold alive.Conn.undelivered; cases row.incarnation.retrans.first_handoff <;> exact ⟨_, Std.bind_ok _ _⟩
  have open_ : alive.Conn.half_open_passive bRef bMut eRef eMut row = ok false := by
    unfold alive.Conn.half_open_passive arrive.Conn.returns_to_listen
    cases opened : row.incarnation.opened <;> cases fin : row.incarnation.send.fin <;> simp [state, opened, fin]
  have sends : output.Conn.probing bRef bMut eRef eMut row = ok false := by
    unfold output.Conn.probing; simp [window]
  obtain ⟨_, answer⟩ := answer
  obtain ⟨_, waits⟩ := waits
  unfold alive.Conn.user_timeout_deadline alive.Conn.undelivered_since
  simp only [state, answer, waits, open_, sends, answered, window, Std.bind_ok, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, show ¬ (0#u8 : U8) ≥ 2#u8 by decide, Bool.and_false]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

private theorem min64_eq (a b : U64) : seq.min64 a b = ok (if a < b then a else b) := by
  unfold seq.min64; split <;> rfl

private theorem far : (1000#u64 : U64) ≠ seq.FAR := by unfold seq.FAR; exact finite

/-- A live connection with all it sent acknowledged, that keeps alive from time 0 on, has a time for its first one. -/
private theorem arm_idle_sets (state : row.incarnation.state = .Established)
    (acked : row.incarnation.send.max = row.incarnation.send.una) (window : row.incarnation.send.window ≠ 0#u64)
    (answered : row.incarnation.probes_unanswered = 0#u8) (none_ : row.incarnation.last_keep_alive = seq.FAR)
    (owed : row.incarnation.keep_alive_owed = .No) (since : row.incarnation.keep_alive_from = 0#u64)
    (each : row.settings.keep_alive_ms = 1000#u64) :
    ∃ kept, alive.Conn.arm_idle bRef bMut eRef eMut row = ok kept ∧ kept.incarnation.keep_alive_at ≠ seq.FAR := by
  have eligible : alive.Conn.keep_alive_eligible bRef bMut eRef eMut row = ok true := by
    unfold alive.Conn.keep_alive_eligible output.Conn.probing; simp [state, acked, window]
  obtain ⟨due, timeout⟩ := user_timeout_runs
    (row := { row with incarnation.keep_alive_at := core.num.U64.saturating_add 0#u64 (core.num.U64.saturating_add 1000#u64 1#u64) })
    state answered window
  simp only [answered, none_, owed, since] at timeout
  unfold alive.Conn.arm_idle seq.full_limit conn.Timers.settle
  simp only [eligible, answered, none_, owed, since, each, far, timeout, min64_eq, Std.bind_ok, lift, Std.uncurry_apply_pair,
    decide_false, Bool.false_or, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, show ¬ (0#u8 : U8) > 0#u8 by decide]
  refine ⟨_, rfl, fun same => ?_⟩
  have value := congrArg UScalar.val same
  simp [Library.u64_saturating_add_val, seq.FAR, U64.rMax, U64.max, U64.numBits] at value

/-- A connection that kept none and has all it sent acknowledged then has a time for its first keep-alive. -/
private theorem keep_alive_kept (state : row.incarnation.state = .Established) (off : row.incarnation.idle = .Off)
    (acked : row.incarnation.send.max = row.incarnation.send.una) (window : row.incarnation.send.window ≠ 0#u64)
    (noKeepAlive : row.incarnation.last_keep_alive = seq.FAR) (now : row.now = 0#u64) :
    ∃ kept, conn.Conn.apply_setting bRef bMut eRef eMut row (.KeepAliveMs 1000#u64) = ok kept ∧
      kept.incarnation.keep_alive_at ≠ seq.FAR := by
  obtain ⟨most, quarter, atMost⟩ := longest
  have clamp : alive.clamp_idle_ms 1000#u64 = ok 1000#u64 := by
    unfold alive.clamp_idle_ms
    rw [ite_eq_right far, ite_eq_right (by decide), quarter, Std.bind_ok, ite_eq_right (by scalar_tac)]
  unfold conn.Conn.apply_setting alive.Conn.set_keep_alive alive.Conn.start_keeping alive.Conn.idle_on alive.Conn.settle_idle
  simp only [off, clamp, state, now, far, lift, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ite_self]
  split <;> rw [Std.bind_ok] <;> refine arm_idle_sets ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | assumption

/-- The settings of a new socket with a keep-alive each second. -/
private abbrev keepAliveSettings : sockets.tcp.Settings := { sockets.tcp.Settings.NEW with keep_alive_ms := 1000#u64 }

private theorem keep_alive_asked : settingsAsked keepAliveOptions = ok keepAliveSettings := by
  obtain ⟨_, short, ten⟩ := StackEffect.millis_run ⟨0#u64, 10000000#u32, by decide⟩
  obtain ⟨_, long, thousand⟩ := StackEffect.millis_run ⟨1#u64, 0#u32, by decide⟩
  have few : StackEffect.millis ⟨0#u64, 10000000#u32, by decide⟩ = 10#u64 :=
    UScalar.eq_of_val_eq ((StackEffect.millis_val _).trans (by simp [ClockEnd.micros, U64.max, U64.numBits]))
  have many : StackEffect.millis ⟨1#u64, 0#u32, by decide⟩ = 1000#u64 :=
    UScalar.eq_of_val_eq ((StackEffect.millis_val _).trans (by simp [ClockEnd.micros, U64.max, U64.numBits]))
  simp [settingsAsked, keepAliveOptions, sockets.tcp.ack_delay_ms, sockets.tcp.user_timeout_us, sockets.tcp.millis_or_far,
    short, ten, long, thousand, few, many, sockets.tcp.MAX_ACK_DELAY_MS, sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED]

private theorem keep_alive_given {who : fictionet_interface_streams.tcp.TcpName} {before given after : TcpSockets}
    (interval : sockets.tcp.TcpSockets.give vecTcpSocketsMemory before who (.KeepAliveIntvlMs 1000#u64) = ok given)
    (keep : sockets.tcp.TcpSockets.give vecTcpSocketsMemory given who (.KeepAliveMs 1000#u64) = ok after) :
    sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory before who sockets.tcp.Settings.NEW keepAliveSettings = ok after := by
  unfold sockets.tcp.TcpSockets.give_changed sockets.tcp.TcpSockets.give_each sockets.tcp.same_settings
    sockets.tcp.same_hop_limit sockets.tcp.same_algorithm sockets.tcp.is_cubic
  simp [sockets.tcp.Settings.OPENED, sockets.tcp.Settings.NEW, sockets.tcp.FAR, finite.symm, U64.rMax, interval, keep]

/-- `set_options` with a keep-alive each second, on a connection as the handshake leaves it. -/
theorem loopback_set_keep_alive
    (before : TcpSockets)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (handleRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory before handle = ok (.Ok slot))
    (entryRead : before.entries.slice.val[slot.val]? = some entry) (entryOpened : entry.opened = some row.generation)
    (oldSettings : entry.settings = sockets.tcp.Settings.NEW)
    (rowRead : before.host.rows.slice.val[slot.val]? = some row) (owned : row.orphaned = false)
    (clock : before.now = 0#u64) (hostClock : before.host.clock = 0#u64) (now : row.now = 0#u64)
    (state : row.incarnation.state = .Established) (off : row.incarnation.idle = .Off)
    (acked : row.incarnation.send.max = row.incarnation.send.una) (window : row.incarnation.send.window ≠ 0#u64)
    (noKeepAlive : row.incarnation.last_keep_alive = seq.FAR) :
    ∃ after kept, sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before handle keepAliveOptions = ok (.Ok (), after) ∧
      after.host.deferred_mask = before.host.deferred_mask ∧ after.host.rows.slice.val[slot.val]? = some kept ∧
      kept.incarnation.keep_alive_at ≠ seq.FAR := by
  let paced : LoopbackTcpRow := { row with settings.keep_alive_intvl_ms := 1000#u64 }
  have set {rows : alloc.vec.Vec LoopbackTcpRow} {old : LoopbackTcpRow} (new : LoopbackTcpRow)
      (read : rows.slice.val[slot.val]? = some old) : (rows.slice.set_opt slot (some new)).val[slot.val]? = some new :=
    (slice_getElem?_eq_val _ _).symm.trans
      (slice_set_opt_some_getElem?_self rows.slice slot new (List.getElem?_eq_some_iff.mp read).1)
  have mutable {rows : alloc.vec.Vec LoopbackTcpRow} {old : LoopbackTcpRow} (read : rows.slice.val[slot.val]? = some old) :
      tcpRows.row_mut rows slot = ok (some old, fun next => alloc.vec.Vec.mk (rows.slice.set_opt slot next)) :=
    read ▸ loopback_vec_row_mut rows slot
  have pace : conn.Conn.apply_setting bRef bMut eRef eMut row (.KeepAliveIntvlMs 1000#u64) = ok paced := by
    obtain ⟨most, quarter, atMost⟩ := longest
    unfold conn.Conn.apply_setting alive.Conn.set_keep_alive_intvl alive.Conn.idle_on
    simp [off, quarter, show ¬ most.val < 1000 by omega, paced]
  obtain ⟨kept, keep, due⟩ := keep_alive_kept (row := paced) state off acked window noKeepAlive now
  have live : row.incarnation.state ≠ .Closed := by rw [state]; nofun
  let named := { before with
    entries := alloc.vec.Vec.mk (before.entries.slice.set_opt slot (some { entry with settings := keepAliveSettings })) }
  have first := loopback_give named (mutable rowRead) live owned clock hostClock now pace nofun
  have second := loopback_give { named with
      host := { named.host with rows := alloc.vec.Vec.mk (before.host.rows.slice.set_opt slot (some paced)) }
      due_at := 0#u64, input := true, touched := true } (mutable (set paced rowRead)) live owned clock hostClock now keep nofun
  exact ⟨_, kept, loopback_set_options before handleRow entryRead entryOpened oldSettings rfl keep_alive_asked (keep_alive_given first second),
    rfl, set kept (set paced rowRead), due⟩

end StackGlue.Poll
