import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.DatagramsWaitStand
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollPublicUdpSplitSendSlice
import StackProofs.Top.Glue.PollReturnsTrace

/-! # A real network with a datagram queued

The constructors make it, over a bare-IP loopback, and one of its sockets has sent a datagram to the other. The wrong calls
that lose a datagram or a socket, or sleep on one, run on it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept.Queued

abbrev Lo := OwnedLoopbackNet

def octet : Slice U8 := Slice.from [7#u8] (by scalar_tac)
def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

abbrev Exchange (iface0 : Lo.Iface) (ss : Lo.Sockets) :=
  OwnedLoopbackExchange 1000#u16 2000#u16 octet octet iface0 ss

/-- The network with a datagram in a socket, and what waits at its device: nothing. -/
def queuedNet {iface0 : Lo.Iface} {ss : Lo.Sockets} (e : Exchange iface0 ss) : NetOf Lo :=
  { iface := { core := e.iface1 }, sockets := { e.told with udp := e.queued } }

theorem some_exchange : ∃ (iface0 : Lo.Iface) (ss : Lo.Sockets)
    (_ : PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)), Nonempty (Exchange iface0 ss) := by
  obtain ⟨iface0, ss, start, e, _⟩ := owned_loopback_exchange_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ ⟨0#u64⟩ 0#u32 zeros zeros
    1000#u16 2000#u16 (by decide) (by decide) (by decide) octet octet (by simp [octet]) (Nat.le_refl _)
  exact ⟨iface0, ss, start, ⟨e⟩⟩

section

variable {iface0 : Lo.Iface} {ss : Lo.Sockets}

/-- Its send. -/
def sending (e : Exchange iface0 ss) : PublicCall Lo
    ⟨e.iface1, ⟨[], none⟩, e.told⟩ (stateOf (queuedNet e) ⟨[], none⟩) :=
  .udpSendSlice e.handleA e.mintedA octet ⟨⟨.V4 bareIpLoopbackOctets, 2000#u16⟩, none⟩ (.Ok ()) e.queued
    (StackEffect.udp_view_send_slice _ ▸ e.send)

/-- The send leaves the socket its handle. -/
theorem still_named (e : Exchange iface0 ss) {slot : Usize}
    (at_ : sockets.udp.UdpSockets.row_of Lo.udp e.told.udp e.handleA = ok (.Ok slot)) :
    sockets.udp.UdpSockets.row_of Lo.udp e.queued e.handleA = ok (.Ok slot) := by
  cases udpSockets_send_slice_gives_up Lo.storage.udpLayer Lo.storage.udpEntries e.send with
  | invalidHandle refused => cases Library.ok_inj (refused.symm.trans at_)
  | named selected _ entries _ =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans at_))
    exact (entries.selects selected rfl).selected

/-- A taken send leaves a datagram that may go in the row of its handle. -/
theorem a_row_may_go (start : PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) (e : Exchange iface0 ss) :
    ∃ i sock, sockets.udp.UdpSockets.row_of Lo.udp e.queued e.handleA = ok (.Ok i) ∧
      Lo.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row e.queued.udp.rows i =
      ok (some sock) ∧ sock.waiting.val < sock.tx.len.val := by
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨m, reached, _⟩ := (e.setUp (.nil _)).tablesKept first (start.tablesKept first)
  have storage := Lo.storage.udpLayer
  obtain ⟨slot, row, entry, loc, sc, tx', input, _, _, _, push, wrote⟩ :=
    udpSockets_send_slice_pushed storage Lo.storage.udpEntries e.send
  have inside := udp_row_inside storage.rows reached.udp.carrier.table.rowCount input.rowAt
  obtain ⟨_, _, _, held⟩ := reached.udp.carrier.rows
  obtain ⟨es, met, pay, queue⟩ := (held.body.fifo slot row inside input.rowAt).tx
  obtain ⟨_, _, _, _, pushed, _⟩ := udpSendOut_pushed queue.view (push queue.view)
  have waits := (StackAccept.DatagramsWait.trace (e.setUp (.nil _)) first (StackAccept.DatagramsWait.start start)).waits 0#u64
  exact ⟨slot, _, still_named e input.rowOf, wrote.written, (waits.within input.rowAt).trans_lt pushed.longer⟩

end

#print axioms still_named
#print axioms a_row_may_go

end NetAccept.Queued
