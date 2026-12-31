import Library
import FictionetStack.Groups.sockets_listener_SocketSet_accept

/-! # `accept` on a listener that keeps one socket ready

Its socket is handed over once its handshake is done, and a fresh one takes its place where there is room
(crates/stack/src/sockets/listener.rs). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A listener with a backlog of one. It has `socket`, or none where there was no room. -/
def listenerOfOne (socket : Option sockets.TcpHandle) (at_ : sockets.ListenEndpoint) (buffers : sockets.layout.TcpBuffers)
    (options : sockets.tcp.TcpOptions) : sockets.listener.Listening :=
  ⟨socket, socket, socket.elim 0#usize fun _ => 1#usize, 1#usize, at_, buffers, options⟩

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {socket : Option sockets.TcpHandle} {h : sockets.TcpHandle} {at_ : sockets.ListenEndpoint}
  {buffers : sockets.layout.TcpBuffers} {options : sockets.tcp.TcpOptions}

private theorem fill_one (fresh : sockets.listener.SocketSet.listen_fresh tcp udp ss (listenerOfOne none at_ buffers options) =
      ok (socket, after)) :
    sockets.listener.SocketSet.fill tcp udp ss (listenerOfOne none at_ buffers options) =
      ok (after, listenerOfOne socket at_ buffers options) := by
  have more : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
    obtain ⟨n, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rwa [show n = 1#usize from UScalar.eq_of_val_eq value] at run
  unfold sockets.listener.SocketSet.fill
  rw [sockets.listener.SocketSet.fill_loop.eq_def, fresh]
  have short : (0#usize : Usize) < 1#usize := by decide
  cases socket with
  | none => simp only [listenerOfOne, Option.elim, short, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  | some h =>
    simp only [listenerOfOne, Option.elim, short, more, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
    rw [sockets.listener.SocketSet.fill_loop.eq_def]
    simp only [lt_irrefl, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]

/-- The socket of an established connection, which no other follows in the list, is handed over. -/
theorem accept_one {row : Usize} (found : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok row))
    (established : sockets.tcp.TcpSockets.state_at tcp ss.tcp row = ok .Established)
    (acknowledged : sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h = ok true)
    (alone : sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok none)
    (unlinked : sockets.tcp_calls.TcpSockets.set_next tcp ss.tcp h none = ok ss.tcp)
    (fresh : sockets.listener.SocketSet.listen_fresh tcp udp ss (listenerOfOne none at_ buffers options) =
      ok (socket, after)) :
    sockets.listener.SocketSet.accept tcp udp ss (listenerOfOne (some h) at_ buffers options) =
      ok (.Ok (some h), after, listenerOfOne socket at_ buffers options) := by
  have made : sockets.listener.SocketSet.made tcp udp ss (listenerOfOne (some h) at_ buffers options) =
      ok (.Ok (some (none, h)), ss) := by
    unfold sockets.listener.SocketSet.made
    rw [sockets.listener.SocketSet.made_loop.eq_def]
    simp only [listenerOfOne, Option.elim, found, established, acknowledged, Std.bind_ok, ↓reduceIte]
    rfl
  have less : (1#usize - 1#usize : Result Usize) = ok 0#usize := by
    obtain ⟨n, run, value, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    rwa [show n = 0#usize from UScalar.eq_of_val_eq value] at run
  have left : sockets.listener.SocketSet.unlink tcp udp ss (listenerOfOne (some h) at_ buffers options) none h =
      ok (ss, listenerOfOne none at_ buffers options) := by
    simp only [sockets.listener.SocketSet.unlink, alone, unlinked, core.option.Option.is_none, listenerOfOne,
      Option.elim, Option.isNone_none, less, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  simp only [sockets.listener.SocketSet.accept, made, left, fill_one fresh, core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_ok, uncurry_apply_pair]

end StackGlue.Poll
