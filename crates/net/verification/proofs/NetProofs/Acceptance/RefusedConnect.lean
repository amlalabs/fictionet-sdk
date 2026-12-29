import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState

/-! # What a refused `connect` leaves of the network

`connect` takes a free row, is refused, and gives the row back: `RowTried`.

It ends no socket, drops no datagram and no octet that waits to be sent, takes no frame and moves no clock. Each
equation below writes the state after as the one before with the fields that may differ named, so all else is the same.
The network holds no device: a call without one sends and receives nothing.

Not said here, of the row tried: the octets that other connections received, their timers, and the host's own list of
resets and reports, of which `RefusalsMeet` says that no reset is new. That the program still reads the octets, and what a
timer may do, is `ProgramMeetsRfc`, which holds of the stack's calls that `RunsMeet` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

section

variable {p : PublicProfile}

/-- A row that was in use has the handle it had, and the same connection behind it: the ends, the state, the octets to
send, what is acknowledged and the reset it owes (`TcpConnSendKept`). -/
def InUseKept (before after : p.TcpTable) : Prop :=
  ∀ {entries : Slice sockets.TcpEntry} {i : Usize} {e : sockets.TcpEntry},
    p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok entries →
    entries[i]? = some e → e.state ≠ .Free →
      (∃ (entries' : Slice sockets.TcpEntry) (e' : sockets.TcpEntry),
        p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok entries' ∧
          entries'[i]? = some e' ∧ e'.tag = e.tag ∧ e'.opened = e.opened) ∧
      ∀ old, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          before.host.rows i = ok (some old) →
        ∃ new, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          after.host.rows i = ok (some new) ∧ TcpConnSendKept old new

/-- A free row was taken and given back. UDP, IP and the link are the same, and the interface may have drawn a port. -/
structure RowTried (before after : NetOf p) : Prop where
  iface : after.iface.core =
    { before.iface.core with cx := { before.iface.core.cx with ports := after.iface.core.cx.ports } }
  sockets : after.sockets = { before.sockets with tcp := after.sockets.tcp }
  clock : after.sockets.tcp.now = before.sockets.tcp.now
  tcpRows : InUseKept before.sockets.tcp after.sockets.tcp

end

end NetAccept
