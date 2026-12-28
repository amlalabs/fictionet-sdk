import NetProofs.Lemmas.Calls.DataAnswers
import NetProofs.Lemmas.Calls.Views
import StackProofs.Effect.SocketViewCalls

/-! # The calls that read a stream are the stack's

`fill_buf` is the stack's `readable`, `peek` its `peek`, `peek_slice` its
`peek_slice`, `consume` its `consume`, `recv` its `recv_slice`, and `recv_with`
a `readable` and, when the count `read` gave fits the run, a `consume`
(otherwise `InvalidCount`). The octets the user sees or receives in `out` are
the ones the stack lends or copies.

Each theorem is about a view call composed by hand over `sharedRef` or `mutRef`
(`NetProofs/Lemmas/Calls/References.lean`), which are written by hand and
assumed, not proved, to match core's `Deref` and `DerefMut` for references.

Each theorem about the stack's trace starts from a net call that returned, on a
handle whose tag is not 0 (`minted`), as every handle the stack gives has. That a
call returns is not proved. The `_eq` theorems have neither premise: the net
call returns exactly when the stack's does, and for `recv_with` the user's
closure too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-! ## `fill_buf` -/

/-- `net.tcp(stream).fill_buf()`. Composed by hand, as the user's line composes
the two calls. `sharedRef` stands for the `&TcpSockets` that `Net::tcp` puts in
`Tcp::table`, read through in `Tcp::fill_buf` (`self.table.readable(..)`,
`crates/net/src/net/view.rs`). -/
def tcpFillBuf {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    Result (core.result.Result (Slice U8) fictionet_net.net.error.Error) := do
  let view ← fictionet_net.net.Net.tcp p.tcp p.udp n stream
  fictionet_net.net.view.Tcp.fill_buf p.tcp (sharedRef _) view

/-- It runs the stack's `readable` on the stream's row and nothing else. -/
theorem tcp_fill_buf_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    tcpFillBuf n stream = (do
      let given ← sockets.tcp_data.TcpSockets.readable p.tcp n.sockets.tcp stream.h
      ok (answerOf recvError given)) := by
  simp only [tcpFillBuf, net_tcp_eq, fictionet_net.net.view.Tcp.fill_buf, sharedRef, Std.bind_ok]
  congr 1
  funext given
  cases given <;> simp [answerOf, core.convert.IntoFrom.into, from_recv_error_eq]

/-- So it is one public `readable`, and the user gets the octets it lends. -/
theorem tcp_fill_buf {p : PublicProfile} {n : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {answer} (minted : stream.h.tag ≠ 0#u64) (ran : tcpFillBuf n stream = ok answer) :
    ∃ given below, answer = answerOf recvError given ∧
      Leaves (before := stateOf n dev) (one (.tcpReadable stream.h minted given below)) (stateOf n dev) := by
  rw [tcp_fill_buf_eq] at ran
  obtain ⟨given, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq] at rest
  exact ⟨given, run, rest.symm, rfl⟩

/-- `net.tcp_mut(stream).fill_buf()` reads the same: the view it lends gives what
`net.tcp(stream).fill_buf()` gives, and, given back, leaves the network as it was.
`mutRef` stands for the `&mut TcpSockets` that `Net::tcp_mut` puts in `Tcp::table`. -/
theorem tcp_mut_fill_buf {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    ∃ view back, fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream = ok (view, back) ∧ back view = n ∧
      fictionet_net.net.view.Tcp.fill_buf p.tcp (mutRef _).derefInst view = tcpFillBuf n stream := by
  refine ⟨_, _, net_tcp_mut_eq n stream, rfl, ?_⟩
  simp only [tcpFillBuf, net_tcp_eq, mutRef, Std.bind_ok]

/-! ## `peek` -/

/-- `net.tcp(stream).peek(max)`, composed as `tcpFillBuf` is; `sharedRef` stands
for the same reference, read through in `Tcp::peek` (`self.table.peek(..)`). -/
def tcpPeek {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (max : Usize) :
    Result (core.result.Result (Slice U8) fictionet_net.net.error.Error) := do
  let view ← fictionet_net.net.Net.tcp p.tcp p.udp n stream
  fictionet_net.net.view.Tcp.peek p.tcp (sharedRef _) view max

/-- It runs the stack's `peek` on the stream's row and nothing else. -/
theorem tcp_peek_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (max : Usize) :
    tcpPeek n stream max = (do
      let given ← sockets.tcp_data.TcpSockets.peek p.tcp n.sockets.tcp stream.h max
      ok (answerOf recvError given)) := by
  simp only [tcpPeek, net_tcp_eq, fictionet_net.net.view.Tcp.peek, sharedRef, Std.bind_ok]
  congr 1
  funext given
  cases given <;> simp [answerOf, core.convert.IntoFrom.into, from_recv_error_eq]

/-- So it is one public `peek`, and the user gets the octets it lends. -/
theorem tcp_peek {p : PublicProfile} {n : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {max : Usize} {answer} (minted : stream.h.tag ≠ 0#u64) (ran : tcpPeek n stream max = ok answer) :
    ∃ given below, answer = answerOf recvError given ∧
      Leaves (before := stateOf n dev) (one (.tcpPeek stream.h minted max given below)) (stateOf n dev) := by
  rw [tcp_peek_eq] at ran
  obtain ⟨given, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq] at rest
  exact ⟨given, run, rest.symm, rfl⟩

/-- `net.tcp_mut(stream).peek(max)` reads the same: the view it lends gives what
`net.tcp(stream).peek(max)` gives, and, given back, leaves the network as it was.
`mutRef` stands for the `&mut TcpSockets` that `Net::tcp_mut` puts in `Tcp::table`. -/
theorem tcp_mut_peek {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (max : Usize) :
    ∃ view back, fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream = ok (view, back) ∧ back view = n ∧
      fictionet_net.net.view.Tcp.peek p.tcp (mutRef _).derefInst view max = tcpPeek n stream max := by
  refine ⟨_, _, net_tcp_mut_eq n stream, rfl, ?_⟩
  simp only [tcpPeek, net_tcp_eq, mutRef, Std.bind_ok]

/-! ## `consume` -/

/-- `net.tcp_mut(stream).consume(count)`, the borrow given back. Composed by hand,
as the user's line composes the two calls. `mutRef` stands for the
`&mut TcpSockets` that `Net::tcp_mut` puts in `Tcp::table`, written through in
`Tcp::consume` (`self.table.consume(..)`, `crates/net/src/net/view.rs`). -/
def tcpConsume {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (count : Usize) :
    Result (core.result.Result Unit fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, view) ← fictionet_net.net.view.TcpTcpCalls.consume p.tcp (mutRef _) view count
  ok (answer, back view)

/-- It runs the stack's `consume` on the stream's row and nothing else. -/
theorem tcp_consume_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream)
    (count : Usize) :
    tcpConsume n stream count = (do
      let r ← sockets.tcp_data.TcpSockets.consume p.tcp n.sockets.tcp stream.h count
      ok (answerOf recvError r.1, { n with sockets := { n.sockets with tcp := r.2 } })) := by
  simp only [tcpConsume, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.consume,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_consume,
    mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_recv_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleRecvErrorError.call_once]

/-- So it is one public `consume`, whose answer the user gets. -/
theorem tcp_consume {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {count : Usize} {answer} (minted : stream.h.tag ≠ 0#u64) (ran : tcpConsume n stream count = ok (answer, n')) :
    ∃ given next below, answer = answerOf recvError given ∧
      Leaves (before := stateOf n dev) (one (.tcpConsume stream.h minted count given next below)) (stateOf n' dev) := by
  rw [tcp_consume_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, (StackEffect.tcp_view_consume _ ▸ run), rfl, rfl⟩

/-! ## `recv_with`

The user's closure is any `F` with core's `FnOnce`. Aeneas gives its result and
not what it writes through what it captured, so nothing here speaks of that. -/

/-- What the user reads once `read` gave `result`: that, or the error of the
`consume` the stack refused. -/
def tookAnswer {R : Type} (result : R) :
    core.result.Result Unit sockets.tcp.RecvError → core.result.Result R fictionet_net.net.error.Error
  | .Ok _ => .Ok result
  | .Err e => .Err (recvError e)

/-- `net.tcp_mut(stream).recv_with(read)`, the borrow given back, composed as
`tcpConsume` is; `mutRef` stands for the same reference, read through and then
written through in `Tcp::recv_with`. -/
def tcpRecvWith {p : PublicProfile} {F R : Type} (call : core.ops.function.FnOnce F (Slice U8) (Usize × R))
    (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (read : F) :
    Result (core.result.Result R fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, view) ← fictionet_net.net.view.TcpTcpCalls.recv_with p.tcp (mutRef _) call view read
  ok (answer, back view)

/-- It runs the stack's `readable`; when that lends octets, `read` on them; when
the count `read` gave is past the run, `InvalidCount` without calling `consume`,
otherwise the stack's `consume` of that count. Nothing else. -/
theorem tcp_recv_with_eq {p : PublicProfile} {F R : Type}
    (call : core.ops.function.FnOnce F (Slice U8) (Usize × R)) (n : NetOf p)
    (stream : fictionet_net.net.handles.TcpStream) (read : F) :
    tcpRecvWith call n stream read = (do
      let ready ← sockets.tcp_data.TcpSockets.readable p.tcp n.sockets.tcp stream.h
      match ready with
      | .Err e => ok (.Err (recvError e), n)
      | .Ok octets => do
        let took ← call.call_once read octets
        if took.1.val > octets.length then
          ok (.Err .InvalidCount, n)
        else do
          let r ← sockets.tcp_data.TcpSockets.consume p.tcp n.sockets.tcp stream.h took.1
          ok (tookAnswer took.2 r.1, { n with sockets := { n.sockets with tcp := r.2 } })) := by
  simp only [tcpRecvWith, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.recv_with,
    sockets.calls.TcpCalls.Insts.CoreOpsDerefDeref.deref, StackEffect.tcp_view_by_ref, StackEffect.tcp_view_consume,
    mutRef, sharedRef, Std.bind_ok,
    Std.bind_assoc, Std.uncurry, id]
  congr 1
  funext ready
  cases ready with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, from_recv_error_eq,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok octets =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨count, result⟩
    simp only [Std.uncurry]
    have cmp : count.val > octets.length ↔ count > Slice.len octets := by
      simp [gt_iff_lt, UScalar.lt_equiv]
    by_cases over : count.val > octets.length
    · rw [ite_eq_left over, ite_eq_left (cmp.mp over)]
      simp only [Std.bind_ok]
      rfl
    · rw [ite_eq_right over, ite_eq_right (mt cmp.mpr over)]
      simp only [Std.bind_assoc]
      congr 1
      funext ⟨given, _⟩
      cases given <;> simp [tookAnswer, core.result.Result.map_err, from_recv_error_eq,
        fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleRecvErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- So it is a public `readable`, and, when that lends octets, `read` on them: if
the count `read` gave is past the run, `InvalidCount` with no `consume` and the
network unchanged; otherwise a public `consume` of that count, giving `read`'s
result or the error of the call that was refused. -/
theorem tcp_recv_with {p : PublicProfile} {F R : Type} {call : core.ops.function.FnOnce F (Slice U8) (Usize × R)}
    {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream} {read : F} {answer}
    (minted : stream.h.tag ≠ 0#u64) (ran : tcpRecvWith call n stream read = ok (answer, n')) :
    ∃ ready, ∃ lent : sockets.tcp_data.TcpSockets.readable p.tcp n.sockets.tcp stream.h = ok ready, match ready with
      | .Err e => answer = .Err (recvError e) ∧
        Leaves (before := stateOf n dev) (one (.tcpReadable stream.h minted (.Err e) lent)) (stateOf n' dev)
      | .Ok octets => ∃ count result, call.call_once read octets = ok (count, result) ∧
        if count.val > octets.length then
          answer = .Err .InvalidCount ∧
          Leaves (before := stateOf n dev) (one (.tcpReadable stream.h minted (.Ok octets) lent)) (stateOf n' dev)
        else
          ∃ given next below, answer = tookAnswer result given ∧
            Leaves (before := stateOf n dev)
              (.cons (.tcpReadable stream.h minted (.Ok octets) lent)
                (one (.tcpConsume stream.h minted count given next below))) (stateOf n' dev) := by
  rw [tcp_recv_with_eq] at ran
  obtain ⟨ready, lent, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨ready, lent, ?_⟩
  cases ready with
  | Err e =>
    simp only [ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨rfl, rfl⟩
  | Ok octets =>
    obtain ⟨⟨count, result⟩, called, ran⟩ := Counted.bind_ok_inv ran
    refine ⟨count, result, called, ?_⟩
    by_cases over : count.val > octets.length
    · rw [ite_eq_left over] at ran ⊢
      simp only [ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right over] at ran ⊢
      obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
      simp only [ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      exact ⟨r.1, r.2, (StackEffect.tcp_view_consume _ ▸ run), rfl, rfl⟩

/-! ## `peek_slice` -/

/-- `net.tcp_mut(stream).peek_slice(out)`, the borrow given back and the filled
buffer returned, composed as `tcpConsume` is; `mutRef` stands for the same
reference, written through in `Tcp::peek_slice` (`self.table.peek_slice(..)`,
`crates/net/src/net/view.rs`). -/
def tcpPeekSlice {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (out : Slice U8) :
    Result (core.result.Result Usize fictionet_net.net.error.Error × NetOf p × Slice U8) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, view, filled) ← fictionet_net.net.view.TcpTcpCalls.peek_slice p.tcp (mutRef _) view out
  ok (answer, back view, filled)

/-- It runs the stack's `peek_slice` on the stream's row and nothing else; the
caller gets the buffer the stack filled. -/
theorem tcp_peek_slice_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream)
    (out : Slice U8) :
    tcpPeekSlice n stream out = (do
      let r ← sockets.tcp_data.TcpSockets.peek_slice p.tcp n.sockets.tcp stream.h out
      ok (answerOf recvError r.1, { n with sockets := { n.sockets with tcp := r.2.1 } }, r.2.2)) := by
  simp only [tcpPeekSlice, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.peek_slice,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_peek_slice, mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_recv_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleRecvErrorError.call_once]

/-- So it is one public `peek_slice`, whose answer and filled buffer the user gets. -/
theorem tcp_peek_slice {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {out filled : Slice U8} {answer} (minted : stream.h.tag ≠ 0#u64)
    (ran : tcpPeekSlice n stream out = ok (answer, n', filled)) :
    ∃ given next below, answer = answerOf recvError given ∧
      Leaves (before := stateOf n dev) (one (.tcpPeekSlice stream.h minted out given next filled below))
        (stateOf n' dev) := by
  rw [tcp_peek_slice_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨r.1, r.2.1, (StackEffect.tcp_view_peek_slice _ ▸ run), rfl, rfl⟩

/-! ## `recv` -/

/-- `net.tcp_mut(stream).recv(out)`, the borrow given back and the filled buffer
returned, composed as `tcpConsume` is; `mutRef` stands for the same reference,
written through in `Tcp::recv` (`self.table.recv_slice(..)`, `crates/net/src/net/view.rs`). -/
def tcpRecv {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) (out : Slice U8) :
    Result (core.result.Result Usize fictionet_net.net.error.Error × NetOf p × Slice U8) := do
  let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
  let (answer, view, filled) ← fictionet_net.net.view.TcpTcpCalls.recv p.tcp (mutRef _) view out
  ok (answer, back view, filled)

/-- It runs the stack's `recv_slice` on the stream's row and nothing else; the
caller gets the buffer the stack filled. -/
theorem tcp_recv_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream)
    (out : Slice U8) :
    tcpRecv n stream out = (do
      let r ← sockets.tcp_data.TcpSockets.recv_slice p.tcp n.sockets.tcp stream.h out
      ok (answerOf recvError r.1, { n with sockets := { n.sockets with tcp := r.2.1 } }, r.2.2)) := by
  simp only [tcpRecv, net_tcp_mut_eq, fictionet_net.net.view.TcpTcpCalls.recv,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_recv_slice, mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_recv_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleRecvErrorError.call_once]

/-- So it is one public `recv_slice`, whose answer and filled buffer the user gets. -/
theorem tcp_recv {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {out filled : Slice U8} {answer} (minted : stream.h.tag ≠ 0#u64)
    (ran : tcpRecv n stream out = ok (answer, n', filled)) :
    ∃ given next below, answer = answerOf recvError given ∧
      Leaves (before := stateOf n dev) (one (.tcpRecvSlice stream.h minted out given next filled below))
        (stateOf n' dev) := by
  rw [tcp_recv_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨r.1, r.2.1, (StackEffect.tcp_view_recv_slice _ ▸ run), rfl, rfl⟩

end NetCalls
