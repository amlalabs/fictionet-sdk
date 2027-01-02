import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Effect.Sockets.TcpGive
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleCalls
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptions
import StackProofs.Top.Glue.PollReturnsTcpSettings
import TcpLayer.Top.Calls.KeepAliveSet

/-! # A program turns the keep-alives of the accepted connection on

The last thing the call does is the SET of TCP that turns them on, and STATUS tells of the connection what it told. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev TcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)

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
  simp [sockets.tcp.Settings.OPENED, sockets.tcp.Settings.NEW, sockets.tcp.FAR, show core.num.U64.MAX ≠ 1000#u64 by decide,
    U64.rMax, interval, keep]

/-- `set_options` with a keep-alive each second, on a socket with the settings it was made with. -/
theorem loopback_set_keep_alive {m : PublicModel TcpLoopback.Net} {before : TcpSockets}
    (live : TcpTableLive TcpLoopback.Net m before)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {generation : U64}
    (handleRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory before handle = ok (.Ok slot))
    (entryRead : before.entries.slice.val[slot.val]? = some entry) (entryOpened : entry.opened = some generation)
    (oldSettings : entry.settings = sockets.tcp.Settings.NEW) :
    ∃ (after given : TcpSockets) (answer : _),
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before handle keepAliveOptions = ok (.Ok (), after) ∧
      Tcp.host_call vecTcpMemory given.host given.now (.Set ⟨slot, generation⟩ (.KeepAliveMs 1000#u64)) =
        ok (answer, after.host) ∧
      (∀ who, stream.Tcp.status vecTcpMemory after.host who = stream.Tcp.status vecTcpMemory before.host who) ∧
      Tcp.waits_below vecTcpMemory after.host = Tcp.waits_below vecTcpMemory before.host := by
  let named : TcpSockets := { before with
    entries := alloc.vec.Vec.mk (before.entries.slice.set_opt slot (some { entry with settings := keepAliveSettings })) }
  have named_ : TcpTableLive TcpLoopback.Net m named := live.of_host rfl
  obtain ⟨given, first, live⟩ := named_.give ⟨slot, generation⟩ (.KeepAliveIntvlMs 1000#u64)
  obtain ⟨after, second, -⟩ := live.give ⟨slot, generation⟩ (.KeepAliveMs 1000#u64)
  obtain ⟨_, _, paced, rfl⟩ := StackEffect.tcpSockets_give_ran first
  obtain ⟨answer, _, kept, rfl⟩ := StackEffect.tcpSockets_give_ran second
  obtain ⟨told₁, waits₁⟩ := TcpTop.set_keeps TcpLoopback.Net.storage.tcpLayer paced
  obtain ⟨told₂, waits₂⟩ := TcpTop.set_keeps TcpLoopback.Net.storage.tcpLayer kept
  exact ⟨_, _, answer, loopback_set_options before handleRow entryRead entryOpened oldSettings rfl keep_alive_asked
    (keep_alive_given first second), kept, fun who => (told₂ who).trans (told₁ who), waits₂.trans waits₁⟩

end StackGlue.Poll
