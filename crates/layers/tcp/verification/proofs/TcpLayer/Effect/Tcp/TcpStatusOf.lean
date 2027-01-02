import FictionetLayerTcp.Groups.tcp_state_of
import FictionetLayerTcp.Groups.tcp_status_of
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.ListeningNetwork
import TcpLayer.Effect.Tcp.TcpStateOf

/-! # `tcp_status_of`, the one place proofs read it

STATUS of `row` (RFC 9293 section 3.10.6), or `None` in CLOSED. It is the only
file that unfolds `fictionet_layer_tcp.tcp_status_of`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type _} (refB : core.convert.AsRef B (Slice U8)) (mutB : core.convert.AsMut B (Slice U8))

/-- The addresses STATUS gives: in LISTEN those of the listener, else the connection's. -/
def statusNetwork (row : conn.Conn B E) : fictionet_proto_tcp.segment.Network :=
  match row.incarnation.state with
  | .Listen => listeningNetwork row.bound
  | _ => row.incarnation.ends.network

/-- The remote port STATUS gives: 0 in LISTEN, else the connection's. -/
def statusRemotePort (row : conn.Conn B E) : U16 :=
  match row.incarnation.state with
  | .Listen => 0#u16
  | _ => row.incarnation.ends.remote_port

/-- What STATUS by name reads of a row. -/
def statusReads (row : conn.Conn B E) :=
  (row.generation, row.orphaned, row.incarnation.state, row.recv_buffer.len, row.send_buffer, row.incarnation.send.fin,
    row.incarnation.recv.fin, row.incarnation.ends, row.bound)

theorem tcp_status_of_same {row next : conn.Conn B E} (same : statusReads next = statusReads row) :
    tcp_status_of refB mutB next = tcp_status_of refB mutB row := by
  simp only [statusReads, Prod.mk.injEq] at same
  simp only [tcp_status_of, same]

theorem addresses_of_returns (network : fictionet_proto_tcp.segment.Network) :
    ∃ here there, addresses_of network = ok (here, there) := by
  cases network
  · exact ⟨_, _, addresses_of_v4 _ _⟩
  · exact ⟨_, _, addresses_of_v6 _ _⟩

/-- A CLOSED row has no STATUS. -/
theorem tcp_status_of_closed (row : conn.Conn B E) (gone : row.incarnation.state = .Closed) :
    tcp_status_of refB mutB row = ok none := by
  unfold tcp_status_of
  simp [gone, tcp_state_of_eq]

/-- STATUS of a live row whose send ring has a free length. -/
theorem tcp_status_of_live (row : conn.Conn B E) {state : fictionet_interface_streams.tcp.TcpState}
    {room : Usize} {here there : fictionet_core.addresses.Address}
    (live : tcp_state_of row.incarnation.state = ok (some state))
    (ends : addresses_of (statusNetwork row) = ok (here, there))
    (free : ring.Ring.room refB mutB row.send_buffer = ok room) :
    tcp_status_of refB mutB row = ok (some
      { state, ready := row.recv_buffer.len, queued := row.send_buffer.len, room
        closed_here := match row.incarnation.send.fin with | .None => false | _ => true
        closed_there := row.incarnation.recv.fin
        local_address := here, local_port := row.incarnation.ends.local_port
        remote_address := there, remote_port := statusRemotePort row }) := by
  unfold tcp_status_of
  unfold statusNetwork at ends
  unfold statusRemotePort
  cases at_ : row.incarnation.state <;> rw [at_, tcp_state_of_eq] at live <;> cases Result.ok_injective live <;>
    cases fin : row.incarnation.send.fin <;> rw [at_] at ends <;>
    simp [tcp_state_of_eq, listening_network_run, ends, free]

end TcpEffect
