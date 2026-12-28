import NetProofs.Lemmas.Calls.DataAnswers
import NetProofs.Lemmas.Calls.SocketsOn
import NetProofs.Lemmas.Calls.Views
import StackProofs.Effect.SocketViewCalls

/-! # The calls that write a datagram are the stack's

`reserve` is the stack's `send_room`, `commit` its `send_written`, and `send_to`
its `send_slice`. The socket is of either kind, a `UdpSocket` or a
`BootstrapSocket`: `h` is the handle it holds (`udp_socket_handle`,
`bootstrap_socket_handle`).

Each theorem is about a view call composed by hand over `mutRef`
(`NetProofs/Lemmas/Calls/References.lean`), which is written by hand and
assumed, not proved, to match core's `Deref` and `DerefMut` for `&mut T`.

Each theorem about the stack's trace starts from a net call that returned, on a
handle whose tag is not 0 (`minted`), as every handle the stack gives has. That a
call returns is not proved. The `_eq` theorems ask only which handle the socket
holds: the net call returns exactly when the stack's does,
and for `reserve` and `send_to` the conversion of the user's address too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-! ## `reserve` -/

/-- `net.udp_mut(socket).reserve(len, to)`: the answer, and the network once the
user has left `written` in the room and the borrow has ended. `to` is of any type
`T` with a conversion `into` to `UdpMetadata`. Composed by hand, as the user's line
composes the two calls. `mutRef` stands for the `&mut UdpSockets` that
`Net::udp_mut` puts in `SocketsOn::sockets`, written through in `Udp::reserve`
(`.send_room(..)`, `crates/net/src/net/view.rs`). -/
def udpReserve {p : PublicProfile} {S T : Type} (bound : fictionet_net.net.handles.BoundUdp S)
    (into : core.convert.Into T fictionet_net.net.view.UdpMetadata) (n : NetOf p) (socket : S) (len : Usize)
    (to_ : T) : Result (core.result.Result (Slice U8) fictionet_net.net.error.Error × (Slice U8 → NetOf p)) := do
  let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
  let (answer, room_back) ← fictionet_net.net.view.UdpSocketsOnUdpCallsShared0InterfaceOf.reserve p.udp (mutRef _) into view len to_
  ok (answer, fun written => back (room_back (loanReturned answer written)))

/-- It converts `to`, runs the stack's `send_room` on the socket's row with what that
gave, and nothing else; what the user leaves in the room is what the stack gets
back. -/
theorem udp_reserve_eq {p : PublicProfile} {S T : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    (into : core.convert.Into T fictionet_net.net.view.UdpMetadata) (n : NetOf p) {socket : S} {h : sockets.UdpHandle}
    (len : Usize) (to_ : T) (names : bound.privateUdpInst.handle socket () = ok h) :
    udpReserve bound into n socket len to_ = (do
      let addresses ← into.into to_
      let r ← sockets.udp_calls.UdpSockets.send_room p.udp n.sockets.udp n.iface.core h len addresses
      ok (answerOf udpSendError r.1,
        fun written => { n with sockets := { n.sockets with udp := r.2 (loanReturned r.1 written) } })) := by
  simp only [udpReserve, net_udp_mut_eq bound n names, fictionet_net.net.view.UdpSocketsOnUdpCallsShared0InterfaceOf.reserve,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_send_room, mutRef,
    Std.bind_ok, Std.bind_assoc, Std.uncurry, id]
  congr 1
  funext addresses
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [answerOf, loanReturned, core.convert.IntoFrom.into, from_udp_send_error_eq]

/-- So it is one public `send_room` to the addresses `to` converts to: the user gets
the room it lends, and it gets back the octets the user left there, as many as it
lent. -/
theorem udp_reserve {p : PublicProfile} {S T : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    {into : core.convert.Into T fictionet_net.net.view.UdpMetadata} {n : NetOf p} {dev : p.D} {socket : S}
    {h : sockets.UdpHandle} {len : Usize} {to_ : T} {answer} {after : Slice U8 → NetOf p}
    (names : bound.privateUdpInst.handle socket () = ok h) (minted : h.tag ≠ 0#u64)
    (ran : udpReserve bound into n socket len to_ = ok (answer, after)) :
    ∃ addresses given back, ∃ below : sockets.udp_calls.UdpSockets.send_room p.udp n.sockets.udp n.iface.core h
        len addresses = ok (given, back),
      into.into to_ = ok addresses ∧ answer = answerOf udpSendError given ∧
      ∀ (written : Slice U8) (length : ∀ lent, given = .Ok lent → written.length = lent.length),
        Leaves (before := stateOf n dev) (one (.udpSendRoom h minted len addresses given back written
          (StackEffect.udp_view_send_room _ ▸ below) length))
          (stateOf (after written) dev) := by
  rw [udp_reserve_eq into n len to_ names] at ran
  obtain ⟨addresses, converted, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨addresses, r.1, r.2, run, converted, rfl, fun _ _ => rfl⟩

/-! ## `commit` -/

/-- `net.udp_mut(socket).commit()`, the borrow given back, composed as `udpReserve`
is; `mutRef` stands for the same reference, written through in `Udp::commit`
(`self.table.send_written(..)`). -/
def udpCommit {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p)
    (socket : S) : Result (core.result.Result Unit fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
  let (answer, view) ← fictionet_net.net.view.UdpSocketsOnUdpCallsShared0InterfaceOf.commit p.udp (mutRef _) view
  ok (answer, back view)

/-- It runs the stack's `send_written` on the socket's row and nothing else. -/
theorem udp_commit_eq {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    udpCommit bound n socket = (do
      let r ← sockets.udp_calls.UdpSockets.send_written p.udp n.sockets.udp n.iface.core h
      ok (answerOf udpSendError r.1, { n with sockets := { n.sockets with udp := r.2 } })) := by
  simp only [udpCommit, net_udp_mut_eq bound n names, fictionet_net.net.view.UdpSocketsOnUdpCallsShared0InterfaceOf.commit,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_send_written,
    mutRef, Std.bind_ok, Std.bind_assoc, Std.uncurry, id]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_udp_send_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleUdpSendErrorError.call_once]

/-- So it is one public `send_written`, whose answer the user gets. -/
theorem udp_commit {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} {n n' : NetOf p}
    {dev : p.D} {socket : S} {h : sockets.UdpHandle} {answer} (names : bound.privateUdpInst.handle socket () = ok h)
    (minted : h.tag ≠ 0#u64) (ran : udpCommit bound n socket = ok (answer, n')) :
    ∃ given next below, answer = answerOf udpSendError given ∧
      Leaves (before := stateOf n dev) (one (.udpSendWritten h minted given next below)) (stateOf n' dev) := by
  rw [udp_commit_eq n names] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, (StackEffect.udp_view_send_written _ ▸ run), rfl, rfl⟩

/-! ## `send_to` -/

/-- `net.udp_mut(socket).send_to(data, to)`, the borrow given back. `to` is of any
type `T` with a conversion `into` to `UdpMetadata`. Composed by hand, as the
user's line composes the two calls. `mutRef` stands for the `&mut UdpSockets`
that `Net::udp_mut` puts in `SocketsOn::sockets`, written through in
`Udp::send_to` (`.send_slice(..)`, `crates/net/src/net/view.rs`). -/
def udpSendTo {p : PublicProfile} {S T : Type} (bound : fictionet_net.net.handles.BoundUdp S)
    (into : core.convert.Into T fictionet_net.net.view.UdpMetadata) (n : NetOf p) (socket : S) (data : Slice U8)
    (to_ : T) : Result (core.result.Result Unit fictionet_net.net.error.Error × NetOf p) := do
  let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
  let (answer, view) ← fictionet_net.net.view.UdpSocketsOnUdpCallsShared0InterfaceOf.send_to p.udp (mutRef _) into view data to_
  ok (answer, back view)

/-- It converts `to`, runs the stack's `send_slice` on the socket's row with what
that gave, and nothing else. -/
theorem udp_send_to_eq {p : PublicProfile} {S T : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    (into : core.convert.Into T fictionet_net.net.view.UdpMetadata) (n : NetOf p) {socket : S} {h : sockets.UdpHandle}
    (data : Slice U8) (to_ : T) (names : bound.privateUdpInst.handle socket () = ok h) :
    udpSendTo bound into n socket data to_ = (do
      let addresses ← into.into to_
      let r ← sockets.udp_calls.UdpSockets.send_slice p.udp n.sockets.udp n.iface.core h data addresses
      ok (answerOf udpSendError r.1, { n with sockets := { n.sockets with udp := r.2 } })) := by
  simp only [udpSendTo, net_udp_mut_eq bound n names, fictionet_net.net.view.UdpSocketsOnUdpCallsShared0InterfaceOf.send_to,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_send_slice,
    mutRef, Std.bind_ok, Std.bind_assoc, Std.uncurry, id]
  congr 1
  funext addresses
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, answerOf, from_udp_send_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleUdpSendErrorError.call_once]

/-- So it is one public `send_slice` to the addresses `to` converts to, whose
answer the user gets. -/
theorem udp_send_to {p : PublicProfile} {S T : Type} {bound : fictionet_net.net.handles.BoundUdp S}
    {into : core.convert.Into T fictionet_net.net.view.UdpMetadata} {n n' : NetOf p} {dev : p.D} {socket : S}
    {h : sockets.UdpHandle} {data : Slice U8} {to_ : T} {answer}
    (names : bound.privateUdpInst.handle socket () = ok h) (minted : h.tag ≠ 0#u64)
    (ran : udpSendTo bound into n socket data to_ = ok (answer, n')) :
    ∃ addresses given next below, into.into to_ = ok addresses ∧ answer = answerOf udpSendError given ∧
      Leaves (before := stateOf n dev) (one (.udpSendSlice h minted data addresses given next below))
        (stateOf n' dev) := by
  rw [udp_send_to_eq into n data to_ names] at ran
  obtain ⟨addresses, converted, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨addresses, r.1, r.2, (StackEffect.udp_view_send_slice _ ▸ run), converted, rfl, rfl⟩

end NetCalls
