import FictionetStack.Groups.sockets_tcp_TcpSockets_syn_acknowledged
import Library
import TcpLayer.Top.Calls.PlaceReads

/-! `TcpSockets::syn_acknowledged`: what TCP says of the row the socket names. No other proof unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {slot : Usize}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

theorem tcpSockets_syn_acknowledged_at (named : sockets.tcp.TcpSockets.row_of tcp s h = ok (.Ok slot)) :
    sockets.tcp.TcpSockets.syn_acknowledged tcp s h =
      fictionet_layer_tcp.stream.Tcp.row_syn_acknowledged TcpMem s.host slot := by
  unfold sockets.tcp.TcpSockets.syn_acknowledged
  simp only [named, Std.bind_ok]

/-- It answers for every socket the table holds. -/
theorem tcpSockets_syn_acknowledged_returns (laws : TcpStorageLaws TcpMem)
    (named : sockets.tcp.TcpSockets.row_of tcp s h = ok (.Ok slot)) :
    ∃ said, sockets.tcp.TcpSockets.syn_acknowledged tcp s h = ok said := by
  rw [tcpSockets_syn_acknowledged_at named]
  exact TcpTop.row_syn_acknowledged_returns laws s.host slot

#print axioms tcpSockets_syn_acknowledged_at
#print axioms tcpSockets_syn_acknowledged_returns

end StackEffect
