import StackProofs.Acceptance.PublicProfile
import LinkLayer.Top.Form.Broadcasts

/-! The invalid-handle paths of the Rust `Net::close` and `Net::abort` wrappers
over the actual translated stack operations. The refusal returns the original
application-owned socket. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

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
the row lookup is the native release lemma. -/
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
  | listener (state : sockets.listener.Listening)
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

#print axioms socketSet_remove_tcp_invalid_handle_iff
#print axioms socketSet_release_tcp_invalid_handle_readback
end StackGlue.Poll
