import NetProofs.Acceptance.NetworkCalls
import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.Stands
import StackProofs.Lemmas.SampleRoom
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleHandshake
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptedIdentity
import StackProofs.Top.Glue.PollPublicTcpLoopbackKeepAlive
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec
import StackProofs.Top.Accept.TcpReadable
import TcpLayer.Top.Calls.KeepAliveSet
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
private theorem same_row {n after : NetOf Net} (free : fictionet_layer_tcp.Tcp.waits_below
    Net.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok false) (put : RoutesPut n after) (slot : Usize) :
    rowOf after slot = rowOf n slot := by
  cases changed : n.iface.core.changed with
  | false => rw [put.still changed]
  | true =>
    obtain ⟨_, sized, go⟩ := (put.sockets changed).tcp
    cases Library.ok_inj sized
    rw [rowOf, TcpTop.unblocked_same (by exact free) go]
    rfl

private theorem nothing_waits {host : Net.TcpTable} (free : host.host.deferred_mask = 0#u8) :
    fictionet_layer_tcp.Tcp.waits_below Net.tcp.fictionet_layer_tcpmemoryMemoryInst host.host = ok false := by
  unfold fictionet_layer_tcp.Tcp.waits_below; rw [free]; rfl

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
  have same := (same_row (nothing_waits (host := began.connecting) (by rw [began.table]; exact opened.hostDeferredMask)) put
    1#usize).trans read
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
  obtain ⟨_, _, _, _, _, _, polled⟩ := Reached.standing
    (n := (⟨⟨{ third.iface3 with local_turns := 0#u8 }⟩, established.polled.ss4⟩ : NetOf Net))
    ⟨_, _, ⟨began.start⟩, ⟨began.handshake server client first.poll1 second.poll2 third.poll3 established.polled.poll4 (.nil _)⟩⟩
  obtain ⟨after, _, _, set, kept, told, waits⟩ := loopback_set_keep_alive polled.with_.reached.tcpLive
    (handle := fixture.server) (slot := 0#usize) (entry := entry) (row_of_of_same_entries table opened.rowOfServer) named.read
    named.opened settings
  have reached : Reached (⟨⟨{ third.iface3 with local_turns := 0#u8 }⟩,
      { established.polled.ss4 with tcp := after }⟩ : NetOf Net) :=
    ⟨_, _, ⟨began.start⟩, ⟨began.handshake server client first.poll1 second.poll2 third.poll3 established.polled.poll4
      (.cons (.setTcpOptions fixture.server server keepAliveOptions (.Ok ()) after
        (StackEffect.tcp_view_set_options _ ▸ set)) (.nil _))⟩⟩
  obtain ⟨status, is, tells, -⟩ := TcpTop.status_live (mem := Net.tcp.fictionet_layer_tcpmemoryMemoryInst)
    (s := established.polled.ss4.tcp.host) (nm := ⟨0#usize, 1#u64⟩) (row := established.server)
    ((SameVec.vec_row _ _).trans (by rw [established.rows]; rfl)) ⟨quiet.generation, quiet.owned⟩
    (by rw [established.serverState]; nofun) quiet.sendRing.sized.2.1
  obtain ⟨_, _, _, _, _, _, stood⟩ := reached.standing
  obtain ⟨row, read, due⟩ := TcpTop.keep_alive_timed
    (StackAccept.tcpRel_of_reached stood.with_.reached stood.with_.records stood.with_.holds)
    (any_mtu_ran (TcpTop.host_call_any_mtu _ (.Set _ _) nofun) kept _) (by decide) ((told _).trans is)
    (Option.some.inj (Library.ok_inj (tells.state.symm.trans (congrArg _ established.serverState))))
    (tells.queued.trans quiet.ordinary.sendEmpty)
    (stood.tcp_clock.trans_lt (by have := stood.clock_early; rw [U64.max_eq] at this ⊢; omega))
  refine ⟨_, _, _, reached, read, due, fun core after lost here far put => ?_⟩
  have same := (same_row (by exact waits.trans (nothing_waits
    (by rw [established.polled.tcpHost]; exact established.hostDeferredMask))) put
    0#usize).trans read
  cases Library.ok_inj (here.symm.trans same)
  exact due far

end NetAccept.RoutesPutWrong
