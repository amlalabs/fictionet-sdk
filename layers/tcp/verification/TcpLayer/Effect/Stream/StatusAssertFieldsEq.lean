import FictionetLayerTcp.Groups.stream_Status

/-! The derived assertion returns unit.
`status_assert_fields_eq` is the only proof that unfolds the assertion. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem status_assert_fields_eq (s : stream.Status) :
    stream.Status.Insts.CoreCmpEq.assert_fields_are_eq s = ok () := by
  unfold stream.Status.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end TcpEffect
