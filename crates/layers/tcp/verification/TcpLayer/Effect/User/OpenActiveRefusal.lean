import FictionetLayerTcp
import TcpLayer.Effect.User.InvalidRemote
import TcpLayer.Effect.User.UnspecifiedRemote

/-! An active open checks the connection state and the remote socket. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

def openActiveRefusal {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    Option user.CallError :=
  match row.incarnation.state with
  | .Closed | .Listen =>
    if (ends.remote_port = 0#u16) || unspecifiedRemote ends.network then
      some .RemoteSocketUnspecified
    else if invalidRemote ends.network then some .InvalidRemote
    else none
  | _ => some .ConnectionAlreadyExists

theorem open_active_refusal_eq {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    user.Conn.open_active_refusal row ends = ok (openActiveRefusal row ends) := by
  unfold user.Conn.open_active_refusal openActiveRefusal
  cases row.incarnation.state <;>
    simp only [unspecified_remote_eq, invalid_remote_eq, bind_ok, ↓reduceIte, Bool.false_eq_true]
  all_goals split <;> (first | rfl | split <;> rfl)

end TcpEffect
