import FictionetLayerTcp.Groups.tcp_state_of

/-! # `tcp_state_of`, the one place proofs read it

Converts a live internal [`State`] into the shared boundary [`TcpState`], or
`None` for `State::Closed`.

`tcp_state_of_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.tcp_state_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tcp_state_of` as the translation writes it. -/
theorem tcp_state_of_eq
    (state : conn.State) :
    fictionet_layer_tcp.tcp_state_of state =
      ((do
      match state with
      | conn.State.Closed => ok none
      | conn.State.Listen =>
        ok (some fictionet_interface_streams.tcp.TcpState.Listen)
      | conn.State.SynSent =>
        ok (some fictionet_interface_streams.tcp.TcpState.SynSent)
      | conn.State.SynReceived =>
        ok (some fictionet_interface_streams.tcp.TcpState.SynReceived)
      | conn.State.Established =>
        ok (some fictionet_interface_streams.tcp.TcpState.Established)
      | conn.State.FinWait1 =>
        ok (some fictionet_interface_streams.tcp.TcpState.FinWait1)
      | conn.State.FinWait2 =>
        ok (some fictionet_interface_streams.tcp.TcpState.FinWait2)
      | conn.State.CloseWait =>
        ok (some fictionet_interface_streams.tcp.TcpState.CloseWait)
      | conn.State.Closing =>
        ok (some fictionet_interface_streams.tcp.TcpState.Closing)
      | conn.State.LastAck =>
        ok (some fictionet_interface_streams.tcp.TcpState.LastAck)
      | conn.State.TimeWait =>
        ok (some fictionet_interface_streams.tcp.TcpState.TimeWait)
      ) : Result (Option fictionet_interface_streams.tcp.TcpState)) := rfl

end TcpEffect
