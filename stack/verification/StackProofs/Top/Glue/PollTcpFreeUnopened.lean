import StackProofs.Top.Glue.PollReturnsTrace
import TcpLayer.Top.Join.Unopened

/-! # The TCP row of a free entry holds nothing

At every state the public calls reach from a socket set on a fresh TCP layer, the row of a free entry is
CLOSED with generation 0, owes no reset and has no report to pull. A refused `listen` or `connect` can so
give its entry back at once.

A socket set that `SocketSet::new` made on a TCP layer used before is not covered, and the fact fails there:
after `OpenPassive` and `Abort` on the layer, the new set has a free entry over a row with a generation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {initial state : p.State} {m : PublicModel p} {es : Slice sockets.TcpEntry} {i : Usize}
  {e : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn p.B p.G}

theorem PublicReached.free_unopened (reached : PublicReached p state m) (kept : PublicTcpTableKept p state.sockets.tcp)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok es)
    (here : es[i]? = some e) (isFree : e.state = .Free)
    (slot : SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host i row) :
    TcpEffect.Unopened row :=
  reached.tcp.1.unopened i row slot (kept.free es read i e row here isFree slot)

/-- After any finite sequence of public calls, from the network the constructors made. -/
theorem public_net_free_unopened (start : PublicNetStart p initial) (calls : PublicTrace p initial state)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok es)
    (here : es[i]? = some e) (isFree : e.state = .Free)
    (slot : SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host i row) :
    TcpEffect.Unopened row := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, kept⟩ := calls.tablesKept reached (start.tablesKept reached)
  exact reached.free_unopened kept.tcp read here isFree slot

end StackGlue.Poll
