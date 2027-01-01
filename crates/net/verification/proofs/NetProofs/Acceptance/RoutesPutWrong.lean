import NetProofs.Acceptance.NetworkCalls
import NetProofs.Acceptance.OpenCalls
import StackProofs.Lemmas.SampleRoom
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleHandshake
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptedIdentity
import StackProofs.Top.Glue.PollPublicTcpLoopbackKeepAlive
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec
import TcpLayer.Top.Calls.Unblocked

/-! # A `set_routes` that loses what a connection waits for does not meet the statement

* `lost_segment_refused`: a program dialled, and the SYN is still to go. After `set_routes` the connection owes nothing.
* `lost_keep_alive_refused`: a program turned keep-alives on. After `set_routes` the connection has no time for one.

Each stands on a network that public calls lead to, where the connection owes the segment or has the time, and holds for
every list of routes: nothing is asked of the interface that `set_routes` starts from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackGlue.Poll.TcpLoopback NetCalls

set_option autoImplicit false

namespace NetAccept.RoutesPutWrong

/-- The connection that `n` holds in row `slot`. -/
def rowOf (n : NetOf Net) (slot : Usize) : Result (Option (fictionet_layer_tcp.conn.Conn Net.B Net.G)) :=
  Net.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row n.sockets.tcp.host.rows slot

/-- While nothing waits for the layer below, the statement leaves each connection as it was. -/
private theorem same_row {n after : NetOf Net} (free : n.sockets.tcp.host.deferred_mask = 0#u8) (put : RoutesPut n after)
    (slot : Usize) : rowOf after slot = rowOf n slot := by
  cases changed : n.iface.core.changed with
  | false => rw [put.still changed]
  | true =>
    obtain ⟨_, sized, go⟩ := (put.sockets changed).tcp
    cases Library.ok_inj sized
    rw [rowOf, TcpTop.unblocked_same (by unfold fictionet_layer_tcp.Tcp.waits_below; rw [free]; rfl) go]
    rfl

private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

theorem lost_segment_refused : ∃ (n : NetOf Net) (slot : Usize) (row : _), Reached n ∧ rowOf n slot = ok (some row) ∧
    row.owes = true ∧ ∀ core after lost, rowOf after slot = ok (some lost) → lost.owes = false →
      ¬ RoutesPut (withInterface n core) after := by
  obtain ⟨fixture⟩ := bare_ip_loopback_tcp_pair_fixture StackEffect.sampleOwned_room StackEffect.sampleIp_room
    StackEffect.sampleIp_waiting ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ loopbackZeroInstant 1#u32 zeros zeros
  obtain ⟨opened⟩ := bare_ip_loopback_tcp_open_pair fixture 80#u16 1024#u16 (by decide) (by decide)
  obtain ⟨began⟩ := began_two opened
  have minted := tag_of_ne_zero fixture.tagEq (by decide)
  have read : rowOf { iface := { core := fixture.iface1 }, sockets := { began.added₂ with tcp := began.connecting } } 1#usize =
      ok (some opened.synSentRow) := by
    rw [rowOf, began.table]
    exact (SameVec.vec_row _ _).trans (by rw [opened.rowsEq]; rfl)
  refine ⟨_, _, _, ⟨_, _, ⟨began.start⟩, ⟨began.dial (by rw [fixture.serverEq]; exact minted)
    (by rw [fixture.clientEq]; exact minted) (.nil _)⟩⟩, read, opened.clientOwes, fun core after lost here none_ put => ?_⟩
  have same := (same_row (by show began.connecting.host.deferred_mask = _; rw [began.table]; exact opened.hostDeferredMask)
    put 1#usize).trans read
  cases Library.ok_inj (here.symm.trans same)
  exact Bool.noConfusion (none_.symm.trans opened.clientOwes)

theorem lost_keep_alive_refused : ∃ (n : NetOf Net) (slot : Usize) (row : _), Reached n ∧ rowOf n slot = ok (some row) ∧
    row.incarnation.keep_alive_at ≠ fictionet_layer_tcp.seq.FAR ∧ ∀ core after lost, rowOf after slot = ok (some lost) →
      lost.incarnation.keep_alive_at = fictionet_layer_tcp.seq.FAR → ¬ RoutesPut (withInterface n core) after := by
  obtain ⟨fixture⟩ := bare_ip_loopback_tcp_pair_fixture StackEffect.sampleOwned_room StackEffect.sampleIp_room
    StackEffect.sampleIp_waiting ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ loopbackZeroInstant 1#u32 zeros zeros
  obtain ⟨opened⟩ := bare_ip_loopback_tcp_open_pair fixture 80#u16 1024#u16 (by decide) (by decide)
  obtain ⟨first, second, third, ⟨established⟩⟩ := bare_ip_loopback_tcp_established opened (by decide)
  obtain ⟨began⟩ := began_two opened
  have minted := tag_of_ne_zero fixture.tagEq (by decide)
  have server : fixture.server.tag ≠ 0#u64 := by rw [fixture.serverEq]; exact minted
  have client : fixture.client.tag ≠ 0#u64 := by rw [fixture.clientEq]; exact minted
  have table := established.polled.tcpEntries.trans third.ss3TcpEntries
  obtain ⟨entry, other, entries, -, -, named, -⟩ := established.entry_identity
  obtain ⟨-, -, settings, -, -⟩ := opened.tcpEntrySettings entry other (table ▸ entries)
  have quiet := established.serverQuiet
  have timers := established.serverTimers
  obtain ⟨after, kept, set, free, now, due⟩ := loopback_set_keep_alive (row := established.server) established.polled.ss4.tcp
    (handle := fixture.server) (slot := 0#usize) (entry := entry) (row_of_of_same_entries table opened.rowOfServer) named.read
    (named.opened.trans (congrArg some quiet.generation.symm)) settings (by rw [established.rows]; rfl) quiet.owned
    established.polled.tcpNow (by rw [established.polled.tcpHost]; exact established.hostClock) quiet.now established.serverState
    timers.idle (established.serverSendMax.trans established.serverSendUna.symm) (by rw [timers.sendWindow.1]; decide)
    timers.lastKeepAliveFar
  have read : rowOf
    { iface := { core := { third.iface3 with local_turns := 0#u8 } }
      sockets := { established.polled.ss4 with tcp := after } } 0#usize = ok (some kept) :=
    (SameVec.vec_row _ _).trans (congrArg ok now)
  refine ⟨_, _, _, ⟨_, _, ⟨began.start⟩, ⟨began.handshake server client first.poll1 second.poll2 third.poll3 established.polled.poll4
    (.cons (.setTcpOptions fixture.server server keepAliveOptions (.Ok ()) after (StackEffect.tcp_view_set_options _ ▸ set)) (.nil _))⟩⟩,
    read, due, fun core after lost here far put => ?_⟩
  have same := (same_row (free.trans (by rw [established.polled.tcpHost]; exact established.hostDeferredMask)) put 0#usize).trans read
  cases Library.ok_inj (here.symm.trans same)
  exact due far

end NetAccept.RoutesPutWrong
