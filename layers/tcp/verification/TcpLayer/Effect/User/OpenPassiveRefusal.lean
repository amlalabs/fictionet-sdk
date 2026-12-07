import FictionetLayerTcp

/-! A closed connection can listen. A listener or a live connection returns its refusal. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

def openPassiveRefusal {B E : Type} (row : conn.Conn B E) : Option user.CallError :=
  match row.incarnation.state with
  | .Closed => none
  | .Listen => some .RemoteSocketUnspecified
  | _ => some .ConnectionAlreadyExists

theorem open_passive_refusal_eq {B E : Type} (row : conn.Conn B E) :
    user.Conn.open_passive_refusal row = ok (openPassiveRefusal row) := by
  unfold user.Conn.open_passive_refusal openPassiveRefusal
  cases row.incarnation.state <;> rfl

end TcpEffect
