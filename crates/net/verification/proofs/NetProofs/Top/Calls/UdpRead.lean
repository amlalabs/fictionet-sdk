import NetProofs.Lemmas.Calls.DataAnswers
import NetProofs.Lemmas.Calls.SocketsOn
import NetProofs.Lemmas.Calls.Views
import StackProofs.Effect.SocketViewCalls

/-! # The calls that read a datagram are the stack's

`peek` is the stack's `peek`, `peek_options` its `peek_options`, `peek_slice` its
`peek_slice`, `recv_from` its `recv_slice`, and `recv_from_with` its `recv`. The octets and the addresses the
user sees or receives in `out` are the ones the stack lends or copies. The
socket is of either kind, a `UdpSocket` or a `BootstrapSocket`: `h` is the
handle it holds (`udp_socket_handle`, `bootstrap_socket_handle`).

Each theorem is about a view call composed by hand over `sharedRef` or `mutRef`
(`NetProofs/Lemmas/Calls/References.lean`), which are written by hand and
assumed, not proved, to match core's `Deref` and `DerefMut` for references.

Each theorem about the stack's trace starts from a net call that returned, on a
handle whose tag is not 0 (`minted`), as every handle the stack gives has. That a
call returns is not proved. The `_eq` theorems ask only which handle the socket
holds: the net call returns exactly when the stack's does,
and for `recv_from_with` the user's closure too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-! ## `peek` -/

/-- `net.udp(socket).peek()`. Composed by hand, as the user's line composes the two
calls. `sharedRef` stands for the `&UdpSockets` that `Net::udp` puts in
`Udp::table`, read through in `Udp::peek` (`self.table.peek(..)`,
`crates/net/src/net/view.rs`). -/
def udpPeek {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p) (socket : S) :
    Result (core.result.Result (Slice U8 × fictionet_net.net.view.UdpMetadata) fictionet_net.net.error.Error) := do
  let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
  fictionet_net.net.view.Udp.peek p.udp (sharedRef _) view

/-- It runs the stack's `peek` on the socket's row and nothing else. -/
theorem udp_peek_eq {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    udpPeek bound n socket = (do
      let given ← sockets.udp_calls.UdpSockets.peek p.udp n.sockets.udp h
      ok (answerOf udpRecvError given)) := by
  simp only [udpPeek, net_udp_eq bound n names, fictionet_net.net.view.Udp.peek, sharedRef, Std.bind_ok]
  congr 1
  funext given
  rcases given with ⟨_, _⟩ | _ <;> simp [answerOf, core.convert.IntoFrom.into, from_udp_recv_error_eq]

/-- So it is one public `peek`, and the user gets the octets and the addresses it
lends. -/
theorem udp_peek {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} {n : NetOf p}
    {dev : p.D} {socket : S} {h : sockets.UdpHandle} {answer} (names : bound.privateUdpInst.handle socket () = ok h)
    (minted : h.tag ≠ 0#u64) (ran : udpPeek bound n socket = ok answer) :
    ∃ given below, answer = answerOf udpRecvError given ∧
      Leaves (before := stateOf n dev) (one (.udpPeek h minted given below)) (stateOf n dev) := by
  rw [udp_peek_eq n names] at ran
  obtain ⟨given, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq] at rest
  exact ⟨given, run, rest.symm, rfl⟩

/-- `net.udp_mut(socket).peek()` reads the same: the view it lends gives what
`net.udp(socket).peek()` gives, and, given back, leaves the network as it was.
`mutRef` stands for the `&mut UdpSockets` that `Net::udp_mut` puts in
`SocketsOn::sockets`, read through by the translated `Deref` of `SocketsOn`. -/
theorem udp_mut_peek {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    ∃ view back, fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket = ok (view, back) ∧ back view = n ∧
      fictionet_net.net.view.Udp.peek p.udp
          (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref _ (mutRef _).derefInst) view =
        udpPeek bound n socket := by
  refine ⟨_, _, net_udp_mut_eq bound n names, rfl, ?_⟩
  simp only [udpPeek, net_udp_eq bound n names, fictionet_net.net.view.Udp.peek,
    sockets_on_deref_eq, mutRef, sharedRef, Std.bind_ok]

/-! ## `peek_options` -/

/-- `net.udp(socket).peek_options()`, composed as `udpPeek` is. -/
def udpPeekOptions {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p)
    (socket : S) : Result (core.result.Result (Slice U8) fictionet_net.net.error.Error) := do
  let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
  fictionet_net.net.view.Udp.peek_options p.udp (sharedRef _) view

/-- It runs the stack's `peek_options` on the socket's row and nothing else. -/
theorem udp_peek_options_eq {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    udpPeekOptions bound n socket = (do
      let given ← sockets.udp_calls.UdpSockets.peek_options p.udp n.sockets.udp h
      ok (answerOf udpRecvError given)) := by
  simp only [udpPeekOptions, net_udp_eq bound n names, fictionet_net.net.view.Udp.peek_options, sharedRef, Std.bind_ok]
  congr 1
  funext given
  cases given <;> simp [answerOf, core.convert.IntoFrom.into, from_udp_recv_error_eq]

/-- So it is one public `peek_options`, and the user gets the octets it lends. -/
theorem udp_peek_options {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} {n : NetOf p}
    {dev : p.D} {socket : S} {h : sockets.UdpHandle} {answer} (names : bound.privateUdpInst.handle socket () = ok h)
    (minted : h.tag ≠ 0#u64) (ran : udpPeekOptions bound n socket = ok answer) :
    ∃ given below, answer = answerOf udpRecvError given ∧
      Leaves (before := stateOf n dev) (one (.udpPeekOptions h minted given below)) (stateOf n dev) := by
  rw [udp_peek_options_eq n names] at ran
  obtain ⟨given, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq] at rest
  exact ⟨given, run, rest.symm, rfl⟩

/-- `net.udp_mut(socket).peek_options()` reads the same, as `udp_mut_peek` says of `peek`. -/
theorem udp_mut_peek_options {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    (n : NetOf p) {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    ∃ view back, fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket = ok (view, back) ∧ back view = n ∧
      fictionet_net.net.view.Udp.peek_options p.udp
          (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref _ (mutRef _).derefInst) view =
        udpPeekOptions bound n socket := by
  refine ⟨_, _, net_udp_mut_eq bound n names, rfl, ?_⟩
  simp only [udpPeekOptions, net_udp_eq bound n names, fictionet_net.net.view.Udp.peek_options,
    sockets_on_deref_eq, mutRef, sharedRef, Std.bind_ok]

/-! ## `recv_from_with`

The user's closure is any `F` with core's `FnOnce`. Aeneas gives its result and
not what it writes through what it captured, so nothing here speaks of that. -/

/-- `net.udp_mut(socket).recv_from_with(read)`, the borrow given back. Composed by
hand, as the user's line composes the two calls. `mutRef` stands for the
`&mut UdpSockets` that `Net::udp_mut` puts in `SocketsOn::sockets`, written
through in `Udp::recv_from_with` (`crates/net/src/net/view.rs`). -/
def udpRecvFromWith {p : PublicProfile} {S F R : Type} (bound : fictionet_net.net.handles.BoundUdp S)
    (call : core.ops.function.FnOnce F (Slice U8 × fictionet_net.net.view.UdpMetadata) R) (n : NetOf p) (socket : S)
    (read : F) : Result (core.result.Result R fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
  let (answer, view) ← fictionet_net.net.view.UdpSocketsOnUdpCallsK.recv_from_with p.udp (mutRef _) call view read
  ok (answer, back view)

/-- It runs the stack's `recv` on the socket's row, `read` on the datagram that
gives, if it gives one, and nothing else. -/
theorem udp_recv_from_with_eq {p : PublicProfile} {S F R : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    (call : core.ops.function.FnOnce F (Slice U8 × fictionet_net.net.view.UdpMetadata) R) (n : NetOf p) {socket : S}
    {h : sockets.UdpHandle} (read : F) (names : bound.privateUdpInst.handle socket () = ok h) :
    udpRecvFromWith bound call n socket read = (do
      let r ← sockets.udp_calls.UdpSockets.recv p.udp n.sockets.udp h
      match r.1 with
      | .Err e => ok (.Err (udpRecvError e), { n with sockets := { n.sockets with udp := r.2 } })
      | .Ok datagram => do
        let result ← call.call_once read datagram
        ok (.Ok result, { n with sockets := { n.sockets with udp := r.2 } })) := by
  simp only [udpRecvFromWith, net_udp_mut_eq bound n names, fictionet_net.net.view.UdpSocketsOnUdpCallsK.recv_from_with,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_recv,
    mutRef, Std.bind_ok, Std.bind_assoc,
    Std.uncurry, id]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.convert.IntoFrom.into, from_udp_recv_error_eq]

/-- So it is one public `recv`. The user gets `read`'s result for the octets and
the addresses it lends, or its error. -/
theorem udp_recv_from_with {p : PublicProfile} {S F R : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    {call : core.ops.function.FnOnce F (Slice U8 × fictionet_net.net.view.UdpMetadata) R} {n n' : NetOf p} {dev : p.D}
    {socket : S} {h : sockets.UdpHandle} {read : F} {answer} (names : bound.privateUdpInst.handle socket () = ok h)
    (minted : h.tag ≠ 0#u64) (ran : udpRecvFromWith bound call n socket read = ok (answer, n')) :
    ∃ given next, (match given with
        | .Err e => answer = .Err (udpRecvError e)
        | .Ok datagram => ∃ result, call.call_once read datagram = ok result ∧ answer = .Ok result) ∧
      ∃ below, Leaves (before := stateOf n dev) (one (.udpRecv h minted given next below)) (stateOf n' dev) := by
  rw [udp_recv_from_with_eq call n read names] at ran
  obtain ⟨⟨given, next⟩, run, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨given, next, ?_⟩
  cases given with
  | Err e =>
    simp only [ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨rfl, (StackEffect.udp_view_recv _ ▸ run), rfl⟩
  | Ok datagram =>
    obtain ⟨result, called, rest⟩ := Counted.bind_ok_inv ran
    simp only [ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨⟨result, called, rfl⟩, (StackEffect.udp_view_recv _ ▸ run), rfl⟩

/-! ## `peek_slice` -/

/-- `net.udp(socket).peek_slice(out)`. Composed by hand, as the user's line
composes the two calls. `sharedRef` stands for the `&UdpSockets` that `Net::udp`
puts in `Udp::table`, read through in `Udp::peek_slice`
(`self.table.peek_slice(..)`, `crates/net/src/net/view.rs`). -/
def udpPeekSlice {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p)
    (socket : S) (out : Slice U8) :
    Result (core.result.Result (Usize × fictionet_net.net.view.UdpMetadata) fictionet_net.net.error.Error ×
      Slice U8) := do
  let view ← fictionet_net.net.Net.udp p.tcp p.udp bound n socket
  fictionet_net.net.view.Udp.peek_slice p.udp (sharedRef _) view out

/-- It runs the stack's `peek_slice` on the socket's row and nothing else; the
caller gets the buffer the stack filled. -/
theorem udp_peek_slice_eq {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (out : Slice U8) (names : bound.privateUdpInst.handle socket () = ok h) :
    udpPeekSlice bound n socket out = (do
      let r ← sockets.udp_calls.UdpSockets.peek_slice p.udp n.sockets.udp h out
      ok (answerOf udpRecvError r.1, r.2)) := by
  simp only [udpPeekSlice, net_udp_eq bound n names, fictionet_net.net.view.Udp.peek_slice, sharedRef,
    Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  rcases given with ⟨_, _⟩ | _ <;> simp [answerOf, core.convert.IntoFrom.into, from_udp_recv_error_eq]

/-- So it is one public `peek_slice`, and the user gets the length, the addresses
and the filled buffer it produces. -/
theorem udp_peek_slice {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} {n : NetOf p}
    {dev : p.D} {socket : S} {h : sockets.UdpHandle} {out filled : Slice U8} {answer}
    (names : bound.privateUdpInst.handle socket () = ok h) (minted : h.tag ≠ 0#u64)
    (ran : udpPeekSlice bound n socket out = ok (answer, filled)) :
    ∃ given below, answer = answerOf udpRecvError given ∧
      Leaves (before := stateOf n dev) (one (.udpPeekSlice h minted out given filled below)) (stateOf n dev) := by
  rw [udp_peek_slice_eq n out names] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, run, rfl, rfl⟩

/-- `net.udp_mut(socket).peek_slice(out)` reads the same: the view it lends gives
what `net.udp(socket).peek_slice(out)` gives, and, given back, leaves the network
as it was. `mutRef` stands for the `&mut UdpSockets` that `Net::udp_mut` puts in
`SocketsOn::sockets`, read through by the translated `Deref` of `SocketsOn`. -/
theorem udp_mut_peek_slice {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (out : Slice U8) (names : bound.privateUdpInst.handle socket () = ok h) :
    ∃ view back, fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket = ok (view, back) ∧ back view = n ∧
      fictionet_net.net.view.Udp.peek_slice p.udp
          (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref _ (mutRef _).derefInst) view out =
        udpPeekSlice bound n socket out := by
  refine ⟨_, _, net_udp_mut_eq bound n names, rfl, ?_⟩
  simp only [udpPeekSlice, net_udp_eq bound n names, fictionet_net.net.view.Udp.peek_slice,
    sockets_on_deref_eq, mutRef, sharedRef, Std.bind_ok]

/-! ## `recv_from` -/

/-- `net.udp_mut(socket).recv_from(out)`, the borrow given back and the filled
buffer returned. Composed by hand, as the user's line composes the two calls.
`mutRef` stands for the `&mut UdpSockets` that `Net::udp_mut` puts in
`SocketsOn::sockets`, written through in `Udp::recv_from`
(`crates/net/src/net/view.rs`). -/
def udpRecvFrom {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p)
    (socket : S) (out : Slice U8) :
    Result (core.result.Result (Usize × fictionet_net.net.view.UdpMetadata) fictionet_net.net.error.Error ×
      NetOf p × Slice U8) := do
  let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
  let (answer, view, filled) ← fictionet_net.net.view.UdpSocketsOnUdpCallsK.recv_from p.udp (mutRef _) view out
  ok (answer, back view, filled)

/-- It runs the stack's `recv_slice` on the socket's row and nothing else; the
caller gets the buffer the stack filled. -/
theorem udp_recv_from_eq {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (out : Slice U8) (names : bound.privateUdpInst.handle socket () = ok h) :
    udpRecvFrom bound n socket out = (do
      let r ← sockets.udp_calls.UdpSockets.recv_slice p.udp n.sockets.udp h out
      ok (answerOf udpRecvError r.1, { n with sockets := { n.sockets with udp := r.2.1 } }, r.2.2)) := by
  simp only [udpRecvFrom, net_udp_mut_eq bound n names, fictionet_net.net.view.UdpSocketsOnUdpCallsK.recv_from,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_recv_slice,
    mutRef, Std.bind_ok, Std.bind_assoc, Std.uncurry, id]
  congr 1
  funext ⟨given, _, _⟩
  rcases given with ⟨_, _⟩ | _ <;> simp [answerOf, core.convert.IntoFrom.into, from_udp_recv_error_eq]

/-- So it is one public `recv_slice`, whose answer and filled buffer the user gets. -/
theorem udp_recv_from {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} {n n' : NetOf p}
    {dev : p.D} {socket : S} {h : sockets.UdpHandle} {out filled : Slice U8} {answer}
    (names : bound.privateUdpInst.handle socket () = ok h) (minted : h.tag ≠ 0#u64)
    (ran : udpRecvFrom bound n socket out = ok (answer, n', filled)) :
    ∃ given next below, answer = answerOf udpRecvError given ∧
      Leaves (before := stateOf n dev) (one (.udpRecvSlice h minted out given next filled below))
        (stateOf n' dev) := by
  rw [udp_recv_from_eq n out names] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨r.1, r.2.1, (StackEffect.udp_view_recv_slice _ ▸ run), rfl, rfl⟩

end NetCalls
