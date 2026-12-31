import NetProofs.Acceptance.ConnectionsGrow
import NetProofs.Acceptance.RowsRead
import NetProofs.Acceptance.Sample
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.UdpBeside
import NetProofs.Lemmas.Calls.UdpRowHeld
import StackProofs.Acceptance.NewOptions
import StackProofs.Top.Accept.ProgramOfStart
import StackProofs.Top.Accept.TcpRowsFilled
import StackProofs.Top.Accept.UdpPlaceTaken
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth
import TcpLayer.Top.Calls.NamesLeftNew
import UdpLayer.Top.NewFacts

/-! # A new network on a heap, to try a call on -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (TcpEntryAt UdpEntryAt)
open StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

variable {G : Type} {later : fictionet_net.iface.heap.Heap G Unit} {grows : Grows later}

/-- No call was made on it: it has a name left for a connection, a row for each socket it was made for, and all are free. -/
structure Unused (places : NetCapacity Unit) (n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) grows)) : Prop where
  reached : Reached n
  names : ¬ NoNames n
  tcp : n.sockets.tcp.entries.written.len.val = (eachOf (limitsOf places).tcp).length
  udp : n.sockets.udp.entries.written.len.val = (eachOf (limitsOf places).udp).length
  tcpFree : ∀ row e, TcpEntryAt n.sockets row e → e = .EMPTY
  udpFree : ∀ row e, UdpEntryAt n.sockets row e → e = .EMPTY
  /-- Each has its memory, where none comes later. -/
  tcpFilled : StackAccept.TcpRowsFilled _ n.sockets.tcp

/-- No octet. -/
def noTcpBytes : TcpBuffers := ⟨0#usize, 0#usize, 0#usize⟩
def noUdpBytes : UdpBuffers := ⟨0#usize, 0#usize⟩

/-- A listener on port 80 for one client, which lacks its socket. -/
def lacksOne (buffers : TcpBuffers) : TcpListener :=
  { listening := ⟨none, none, 0#usize, 1#usize, { address := none, port := 80#u16 }, buffers, StackAccept.newTcpOptions⟩ }

end NetAccept
