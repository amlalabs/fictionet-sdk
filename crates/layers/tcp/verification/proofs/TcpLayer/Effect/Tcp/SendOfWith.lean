import FictionetLayerTcp.Groups.PROTOCOL

/-! # `send_of_with`, the one place proofs read it

The SEND of a segment over `network` with per-connection `tos` (Diffserv /
ECN, RFC 9293 MUST-48, RFC 3168) and `hop_limit` (TTL, RFC 9293 MUST-49).

`send_of_with_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.send_of_with`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `send_of_with` as the translation writes it. -/
theorem send_of_with_eq
    (network : fictionet_proto_tcp.segment.Network) (len : Std.Usize) (tos : Std.U8) (hop_limit : Option Std.U8) :
    fictionet_layer_tcp.send_of_with network len tos hop_limit =
      ((do
      let (source, destination) ← addresses_of network
      let i ← fictionet_interface_datagrams.length len
      ok
        {
          source,
          destination,
          protocol := PROTOCOL,
          tos,
          hop_limit,
          df_mode := .Want,
          options := fictionet_interface_datagrams.Leading.NONE,
          payload := i,
          receiver_limit := none,
          initializing := false
        }
      ) : Result (fictionet_interface_datagrams.IpSend Std.U32 fictionet_interface_datagrams.Leading)) := rfl

end TcpEffect
