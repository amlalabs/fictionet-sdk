import FictionetLayerTcp.Groups.syn_source_unspecified

/-! # `syn_ignored`, the one place proofs read it

Whether a segment with control bits `flags` over `network` is a SYN TCP
ignores (RFC 9293 section 3.9.2.3, MUST-57 and MUST-63). It is when IP's
verdicts `syns` say so, when either address is a multicast or limited
broadcast address (a group source is invalid as a source), or when the
source is unspecified: IPv4 `{0, 0}` or `{0, <Host-number>}`, a source only
"as part of an initialization procedure by which the host learns its own IP
address" (RFC 1122 section 3.2.1.3 (a), (b)), which IP lets through for that
procedure and which no connection is; the IPv6 unspecified address, "the
absence of an address" (RFC 4291 section 2.5.2).

`syn_ignored_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.syn_ignored`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `syn_ignored` as the translation writes it. -/
theorem syn_ignored_eq
    (flags : Std.U8) (syns : Syns) (network : fictionet_proto_tcp.segment.Network) :
    fictionet_layer_tcp.syn_ignored flags syns network =
      ((do
      let b ← arrive.has flags arrive.SYN
      if b
      then syn_ignored_at syns network
      else ok false
      ) : Result Bool) := rfl

end TcpEffect
