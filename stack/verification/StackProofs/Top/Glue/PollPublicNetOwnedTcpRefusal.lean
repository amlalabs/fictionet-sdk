import StackProofs.Top.Glue.PollPublicNetListenerAccept

/-! The invalid-handle paths of the Rust `Net::close` and `Net::abort` wrappers
over the actual translated stack operations. The refusal returns the original
application-owned socket. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- A failed native removal is exactly an invalid row lookup. The lookup makes
no change to the socket set. -/
theorem socketSet_remove_tcp_invalid_handle_iff {before after : Socks} {h : sockets.TcpHandle} :
    sockets.SocketSet.remove_tcp tcp udp before h = ok (.Err (), after) ↔
      sockets.tcp.TcpSockets.row_of tcp before.tcp h = ok (.Err ()) ∧ after = before := by
  constructor
  · intro refused
    unfold sockets.SocketSet.remove_tcp at refused
    obtain ⟨row, lookup, refused⟩ := Library.bind_ok_inv refused
    cases row with
    | Err invalid =>
      cases invalid
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact ⟨lookup, refused.symm⟩
    | Ok slot =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at refused
      obtain ⟨_, _, impossible⟩ := Library.bind_ok_inv refused
      cases Library.ok_inj impossible
  · rintro ⟨lookup, rfl⟩
    unfold sockets.SocketSet.remove_tcp
    rw [lookup, Std.bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-- The readback of an invalid native release. The forward construction from
the row lookup is the native application lane's release lemma. -/
theorem socketSet_release_tcp_invalid_handle_readback {before after : Socks}
    {h : sockets.TcpHandle}
    (refused : sockets.SocketSet.release_tcp tcp udp before h = ok (.Err (), after)) :
    sockets.tcp.TcpSockets.row_of tcp before.tcp h = ok (.Err ()) ∧ after = before := by
  unfold sockets.SocketSet.release_tcp at refused
  obtain ⟨row, lookup, refused⟩ := Library.bind_ok_inv refused
  cases row with
  | Err invalid =>
    cases invalid
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at refused
    exact ⟨lookup, refused.symm⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at refused
    obtain ⟨_, _, impossible⟩ := Library.bind_ok_inv refused
    cases Library.ok_inj impossible

/-- TCP socket values returned to the caller by `SocketError`. -/
inductive NetOwnedTcpSocket where
  | listener (state : NetListenerState)
  | stream (handle : sockets.TcpHandle)

inductive NetOwnedTcpControl where
  | close (socket : NetOwnedTcpSocket)
  | abort (handle : sockets.TcpHandle)

def NetOwnedTcpControl.socket : NetOwnedTcpControl → NetOwnedTcpSocket
  | .close socket => socket
  | .abort handle => .stream handle

/-- The wrapper's `SocketError` with `Error::InvalidHandle`. -/
inductive NetOwnedTcpRefusalResult where
  | invalidHandle (returned : NetOwnedTcpSocket)

/-- Refusal paths of `Net::close` and `Net::abort`. Armed listeners and streams
retain their exact translated call. The unarmed listener compares the explicit
network identifier and returns without a stack call. -/
inductive NetOwnedTcpRefusal
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (netId : U32) : NetOwnedTcpControl → State → State → NetOwnedTcpRefusalResult → Prop where
  | armedListener {listener : NetListenerState} {before after : State} {h : sockets.TcpHandle}
      (armed : listener.row = some h)
      (refused : sockets.SocketSet.remove_tcp tcp udp before.sockets h =
        ok (.Err (), after.sockets))
      (frame : after = { before with sockets := after.sockets }) :
      NetOwnedTcpRefusal tcp udp netId (.close (.listener listener)) before after
        (.invalidHandle (.listener listener))
  | foreignUnarmedListener {listener : NetListenerState} {before : State}
      (unarmed : listener.row = none)
      (foreignNet : netId ≠ listener.net) :
      NetOwnedTcpRefusal tcp udp netId (.close (.listener listener)) before before
        (.invalidHandle (.listener listener))
  | streamRelease {before after : State} (h : sockets.TcpHandle)
      (refused : sockets.SocketSet.release_tcp tcp udp before.sockets h =
        ok (.Err (), after.sockets))
      (frame : after = { before with sockets := after.sockets }) :
      NetOwnedTcpRefusal tcp udp netId (.close (.stream h)) before after (.invalidHandle (.stream h))
  | streamAbort {before after : State} (h : sockets.TcpHandle)
      (refused : sockets.SocketSet.remove_tcp tcp udp before.sockets h =
        ok (.Err (), after.sockets))
      (frame : after = { before with sockets := after.sockets }) :
      NetOwnedTcpRefusal tcp udp netId (.abort h) before after (.invalidHandle (.stream h))

/-- The full reached state stays unchanged, and the error returns the original
input socket including the listener's network, endpoint, options and row. -/
theorem NetOwnedTcpRefusal.readback {netId : U32} {op : NetOwnedTcpControl}
    {before after : State} {result : NetOwnedTcpRefusalResult}
    (step : NetOwnedTcpRefusal tcp udp netId op before after result) :
    after = before ∧ result = .invalidHandle op.socket := by
  cases step with
  | armedListener _ refused frame =>
    refine ⟨?_, rfl⟩
    rw [frame, (socketSet_remove_tcp_invalid_handle_iff.mp refused).2]
  | foreignUnarmedListener _ _ => exact ⟨rfl, rfl⟩
  | streamRelease _ refused frame =>
    refine ⟨?_, rfl⟩
    rw [frame, (socketSet_release_tcp_invalid_handle_readback refused).2]
  | streamAbort _ refused frame =>
    refine ⟨?_, rfl⟩
    rw [frame, (socketSet_remove_tcp_invalid_handle_iff.mp refused).2]

#print axioms socketSet_remove_tcp_invalid_handle_iff
#print axioms socketSet_release_tcp_invalid_handle_readback
#print axioms NetOwnedTcpRefusal.readback

end StackGlue.Poll
