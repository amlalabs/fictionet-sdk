import FictionetLayerTcp.Groups.Match
import FictionetLayerTcp.Groups.matches_peer

/-! # `matches_peer_early`, the one place proofs read it

Cold path of [`matches_peer`] for `Closed`, `Listen`, and `SynSent` rows.

`matches_peer_early_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.matches_peer_early`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `matches_peer_early` as the translation writes it. -/
theorem matches_peer_early_eq
    {B : Type _} {E : Type _} (row : conn.Conn B E) (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16) (destination_port : Std.U16) (state : conn.State) :
    fictionet_layer_tcp.matches_peer_early row network source_port destination_port state =
      ((do
      let b ←
        match state with
        | conn.State.Closed => ok false
        | conn.State.Listen => ok true
        | conn.State.SynSent => ok false
        | conn.State.SynReceived => ok false
        | conn.State.Established => ok false
        | conn.State.FinWait1 => ok false
        | conn.State.FinWait2 => ok false
        | conn.State.CloseWait => ok false
        | conn.State.Closing => ok false
        | conn.State.LastAck => ok false
        | conn.State.TimeWait => ok false
      if b
      then
        let b1 ← bound_to_peer row.bound network
        if (row.incarnation.ends.local_port = destination_port) && b1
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
          if (row.incarnation.ends.local_port != destination_port) ||
            (row.incarnation.ends.remote_port != source_port)
          then ok Match.No
          else
            match row.incarnation.ends.network with
            | fictionet_proto_tcp.segment.Network.V4 «local» remote =>
              match network with
              | fictionet_proto_tcp.segment.Network.V4 peer us =>
                if («local» = us) && (remote = peer)
                then ok Match.Connection
                else ok Match.No
              | fictionet_proto_tcp.segment.Network.V6 _ _ => ok Match.No
            | fictionet_proto_tcp.segment.Network.V6 «local» remote =>
              match network with
              | fictionet_proto_tcp.segment.Network.V4 _ _ => ok Match.No
              | fictionet_proto_tcp.segment.Network.V6 peer us =>
                if («local» = us) && (remote = peer)
                then ok Match.Connection
                else ok Match.No
      ) : Result Match) := rfl

end TcpEffect
