import FictionetLayerTcp.Groups.Match
import FictionetLayerTcp.Groups.matches_peer

/-! # `matches_peer`, the one place proofs read it

How `row` stands to an arriving segment over `network` (peer as source) with
`source_port` and `destination_port`.

`matches_peer_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.matches_peer`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `matches_peer` as the translation writes it. -/
theorem matches_peer_eq
    {B : Type _} {E : Type _} (row : conn.Conn B E) (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16) (destination_port : Std.U16) :
    fictionet_layer_tcp.matches_peer row network source_port destination_port =
      ((do
      let (state, b) ←
        match row.incarnation.state with
        | conn.State.Closed => ok (conn.State.Closed, true)
        | conn.State.Listen => ok (conn.State.Listen, true)
        | conn.State.SynSent => ok (conn.State.SynSent, true)
        | conn.State.SynReceived => ok (conn.State.SynReceived, false)
        | conn.State.Established => ok (conn.State.Established, false)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)
      if b
      then matches_peer_early row network source_port destination_port state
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
