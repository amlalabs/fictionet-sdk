import FictionetLayerTcp.Groups.tcp_error_of

/-! # `tcp_error_of`, the one place proofs read it

Converts an internal [`CallError`] into the shared boundary [`TcpError`].

`tcp_error_of_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.tcp_error_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tcp_error_of` as the translation writes it. -/
theorem tcp_error_of_eq
    (e : user.CallError) :
    fictionet_layer_tcp.tcp_error_of e =
      ((do
      match e with
      | user.CallError.ConnectionDoesNotExist =>
        ok fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist
      | user.CallError.ConnectionClosing =>
        ok fictionet_interface_streams.tcp.TcpError.ConnectionClosing
      | user.CallError.ConnectionAlreadyExists =>
        ok fictionet_interface_streams.tcp.TcpError.ConnectionAlreadyExists
      | user.CallError.RemoteSocketUnspecified =>
        ok fictionet_interface_streams.tcp.TcpError.RemoteSocketUnspecified
      | user.CallError.InvalidRemote =>
        ok fictionet_interface_streams.tcp.TcpError.InvalidRemote
      | user.CallError.InsufficientResources =>
        ok fictionet_interface_streams.tcp.TcpError.InsufficientResources
      | user.CallError.ConnectionReset =>
        ok fictionet_interface_streams.tcp.TcpError.ConnectionReset
      | user.CallError.ConnectionRefused =>
        ok fictionet_interface_streams.tcp.TcpError.ConnectionRefused
      | user.CallError.ConnectionTimedOut =>
        ok fictionet_interface_streams.tcp.TcpError.ConnectionTimedOut
      | user.CallError.PortInUse =>
        ok fictionet_interface_streams.tcp.TcpError.PortInUse
      ) : Result fictionet_interface_streams.tcp.TcpError) := rfl

end TcpEffect
