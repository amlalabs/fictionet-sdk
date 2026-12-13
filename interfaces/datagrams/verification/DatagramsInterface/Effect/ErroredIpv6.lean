import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_ipv6

/-! # The family of a carrier error -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Whether the error's control endpoints use IPv6. -/
def erroredIsIpv6 (self : Errored (Slice U8)) : Bool :=
  match self.control_endpoints with
  | .V4 _ _ => false
  | .V6 _ _ => true

/-- The generated projection reads the recorded control address family. -/
theorem errored_ipv6_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.ipv6 self = ok (erroredIsIpv6 self) := by
  cases h : self.control_endpoints <;> simp [ErroredSharedASliceU8.ipv6, erroredIsIpv6, h]

end DatagramsEffect
