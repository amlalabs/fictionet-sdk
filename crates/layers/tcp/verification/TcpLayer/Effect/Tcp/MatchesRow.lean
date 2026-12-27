import FictionetLayerTcp.Groups.bound_to
import FictionetLayerTcp.Groups.matches_row

/-! # `matches_row`, the one place proofs read it

How `row` stands to a segment with `ends`.

`matches_row_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.matches_row`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `matches_row` as the translation writes it. -/
theorem matches_row_eq
    {B : Type _} {E : Type _} (row : conn.Conn B E) (ends : conn.Ends) :
    fictionet_layer_tcp.matches_row row ends =
      ((do
      let (state, b) ←
        match row.incarnation.state with
        | conn.State.Closed => ok (conn.State.Closed, false)
        | conn.State.Listen => ok (conn.State.Listen, true)
        | conn.State.SynSent => ok (conn.State.SynSent, false)
        | conn.State.SynReceived => ok (conn.State.SynReceived, false)
        | conn.State.Established => ok (conn.State.Established, false)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)
      if b
      then
        let b1 ← bound_to row.bound ends.network
        if (row.incarnation.ends.local_port = ends.local_port) && b1
        then ok Match.Listener
        else ok Match.No
      else
        let b1 ←
          match state with
          | conn.State.Closed => ok true
          | conn.State.Listen => ok false
          | conn.State.SynSent => ok false
          | conn.State.SynReceived => ok false
          | conn.State.Established => ok false
          | conn.State.FinWait1 => ok false
          | conn.State.FinWait2 => ok false
          | conn.State.CloseWait => ok false
          | conn.State.Closing => ok false
          | conn.State.LastAck => ok false
          | conn.State.TimeWait => ok false
        if b1
        then ok Match.No
        else
          let b2 ← same_ends row.incarnation.ends ends
          if b2
          then ok Match.Connection
          else ok Match.No
      ) : Result Match) := rfl

end TcpEffect
