import FictionetLayerTcp

/-! # `Conn::icmp_error`, the one place proofs read it

`icmp_error` is `icmp_error_with_quote` with no quoted IPv4 header (Total
Length and header length 0).

`icmp_error_eq` states it. It is the only proof that unfolds
`icmp.Conn.icmp_error`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `icmp_error` is `icmp_error_with_quote` with the quote's lengths 0. -/
theorem icmp_error_eq (self : conn.Conn B E) (message : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quotedSeq : U32) :
    icmp.Conn.icmp_error iR iM eR eM self message v6 quotedSeq =
      icmp.Conn.icmp_error_with_quote iR iM eR eM self message v6 quotedSeq 0#u16 0#u16 := by
  unfold icmp.Conn.icmp_error
  rfl

end TcpEffect
