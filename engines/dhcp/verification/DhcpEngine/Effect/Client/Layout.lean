import FictionetEngineDhcp.Groups.Layout
import DhcpEngine.Record.Build

/-! # `layout`, the one place proofs read it

`layout` sizes a client's scratch arena: one `dhcp::MAX_MESSAGE` datagram.
`layout_eq` is the only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The effect lemma of `layout`. -/
theorem layout_eq (config : ClientConfig) :
    layout config = ok (DhcpBuild.layout fictionet_proto_dhcp.dhcp.MAX_MESSAGE) := by
  unfold layout
  rfl

end DhcpEffect
