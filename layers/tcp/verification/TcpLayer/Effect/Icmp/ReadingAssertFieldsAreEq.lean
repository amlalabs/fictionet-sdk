import FictionetLayerTcp.Groups.icmp_Reading

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

/-- The derived equality assertion has no state to change. -/
theorem reading_assert_fields_are_eq_eq (reading : icmp.Reading) :
    icmp.Reading.Insts.CoreCmpEq.assert_fields_are_eq reading = ok () := by
  unfold icmp.Reading.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end TcpEffect
