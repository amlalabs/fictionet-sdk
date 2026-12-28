import NetProofs.Lemmas.Calls.DataAnswers
import NetProofs.Lemmas.Calls.Views
import StackProofs.Effect.SocketViewCalls

/-! # The calls that write a stream are the stack's

`reserve` is the stack's `send_room`, `commit` its `send_written`, and `send`
its `send_slice`.

Each theorem is about a view call composed by hand over `mutRef`
(`NetProofs/Lemmas/Calls/References.lean`), which is written by hand and
assumed, not proved, to match core's `Deref` and `DerefMut` for `&mut T`.

Each theorem about the stack's trace starts from a net call that returned, on a
handle whose tag is not 0 (`minted`), as every handle the stack gives has. That a
call returns is not proved. The `_eq` theorems have neither premise: the net
call returns exactly when the stack's does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-! ## `reserve` -/

/-- `net.tcp_mut(stream).reserve()`: the answer, and the network once the user has
left `written` in the room and the borrow has ended. Composed by hand, as the
user's line composes the two calls. `mutRef` stands for the `&mut TcpSockets` that
`Net::tcp_mut` puts in `Tcp::table`, written through in `Tcp::reserve`
(`self.table.send_room(..)`, `crates/net/src/net/view.rs`). -/
def tcpReserve {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    Result (core.result.Result (Slice U8) fictionet_net.net.error.Error × (Slice U8 → NetOf p)) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, room_back) ← fictionet_net.net.view.TcpTcpCalls.reserve p.tcp (mutRef _) view
  ok (answer, fun written => back (room_back (loanReturned answer written)))

/-- It runs the stack's `send_room` on the stream's row and nothing else; what the
user leaves in the room is what the stack gets back. -/
theorem tcp_reserve_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    tcpReserve n stream = (do
      let r ← sockets.tcp_data.TcpSockets.send_room p.tcp n.sockets.tcp stream.h
      ok (answerOf sendError r.1,
        fun written => { n with sockets := { n.sockets with tcp := r.2 (loanReturned r.1 written) } })) := by
  simp only [tcpReserve, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.reserve,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_send_room, mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [answerOf, loanReturned, core.convert.IntoFrom.into, from_send_error_eq]

/-- So it is one public `send_room`: the user gets the room it lends, and it gets
back the octets the user left there, as many as it lent. -/
theorem tcp_reserve {p : PublicProfile} {n : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {answer} {after : Slice U8 → NetOf p} (minted : stream.h.tag ≠ 0#u64)
    (ran : tcpReserve n stream = ok (answer, after)) :
    ∃ given back, ∃ below : sockets.tcp_data.TcpSockets.send_room p.tcp n.sockets.tcp stream.h = ok (given, back),
      answer = answerOf sendError given ∧
      ∀ (written : Slice U8) (length : ∀ lent, given = .Ok lent → written.length = lent.length),
        Leaves (before := stateOf n dev) (one (.tcpSendRoom stream.h minted given back written
          (StackEffect.tcp_view_send_room _ ▸ below) length))
          (stateOf (after written) dev) := by
  rw [tcp_reserve_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, fun _ _ => rfl⟩

/-! ## `commit` -/

/-- `net.tcp_mut(stream).commit(count)`, the borrow given back, composed as
`tcpReserve` is; `mutRef` stands for the same reference, written through in
`Tcp::commit` (`self.table.send_written(..)`). -/
def tcpCommit {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (count : Usize) :
    Result (core.result.Result Unit fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, view) ← fictionet_net.net.view.TcpTcpCalls.commit p.tcp (mutRef _) view count
  ok (answer, back view)

/-- It runs the stack's `send_written` on the stream's row and nothing else. -/
theorem tcp_commit_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream)
    (count : Usize) :
    tcpCommit n stream count = (do
      let r ← sockets.tcp_data.TcpSockets.send_written p.tcp n.sockets.tcp stream.h count
      ok (answerOf sendError r.1, { n with sockets := { n.sockets with tcp := r.2 } })) := by
  simp only [tcpCommit, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.commit,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_send_written, mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_send_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleSendErrorError.call_once]

/-- So it is one public `send_written`, whose answer the user gets. -/
theorem tcp_commit {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {count : Usize} {answer} (minted : stream.h.tag ≠ 0#u64) (ran : tcpCommit n stream count = ok (answer, n')) :
    ∃ given next below, answer = answerOf sendError given ∧
      Leaves (before := stateOf n dev) (one (.tcpSendWritten stream.h minted count given next below))
        (stateOf n' dev) := by
  rw [tcp_commit_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, (StackEffect.tcp_view_send_written _ ▸ run), rfl, rfl⟩

/-! ## `send` -/

/-- `net.tcp_mut(stream).send(data)`, the borrow given back, composed as
`tcpReserve` is; `mutRef` stands for the same reference, written through in
`Tcp::send` (`self.table.send_slice(..)`, `crates/net/src/net/view.rs`). -/
def tcpSend {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (data : Slice U8) :
    Result (core.result.Result Usize fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, view) ← fictionet_net.net.view.TcpTcpCalls.send p.tcp (mutRef _) view data
  ok (answer, back view)

/-- It runs the stack's `send_slice` on the stream's row and nothing else. -/
theorem tcp_send_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream)
    (data : Slice U8) :
    tcpSend n stream data = (do
      let r ← sockets.tcp_data.TcpSockets.send_slice p.tcp n.sockets.tcp stream.h data
      ok (answerOf sendError r.1, { n with sockets := { n.sockets with tcp := r.2 } })) := by
  simp only [tcpSend, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.send,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_send_slice, mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_send_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleSendErrorError.call_once]

/-- So it is one public `send_slice`, whose answer the user gets. -/
theorem tcp_send {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {data : Slice U8} {answer} (minted : stream.h.tag ≠ 0#u64) (ran : tcpSend n stream data = ok (answer, n')) :
    ∃ given next below, answer = answerOf sendError given ∧
      Leaves (before := stateOf n dev) (one (.tcpSendSlice stream.h minted data given next below))
        (stateOf n' dev) := by
  rw [tcp_send_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, (StackEffect.tcp_view_send_slice _ ▸ run), rfl, rfl⟩

end NetCalls
