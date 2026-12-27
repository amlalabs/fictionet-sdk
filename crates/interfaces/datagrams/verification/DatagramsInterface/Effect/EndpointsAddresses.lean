import FictionetInterfaceDatagrams.Groups.DatagramEndpoints_addresses
import CoreProofs.Effect.Addresses.V4
import CoreProofs.Effect.Addresses.V6

/-! # `DatagramEndpoints::addresses`, the one place proofs read it

`endpoints_addresses_eq` states the source and destination it answers. It is
the only proof that unfolds `DatagramEndpoints.addresses`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `DatagramEndpoints::addresses` answers the source and the destination, each
as an address of the endpoints' family. -/
theorem endpoints_addresses_eq (self : DatagramEndpoints) :
    DatagramEndpoints.addresses self = ok (match self with
      | .V4 source destination =>
        (.V4 (core.num.U32.to_be_bytes source), .V4 (core.num.U32.to_be_bytes destination))
      | .V6 source destination =>
        (.V6 (core.num.U128.to_be_bytes source), .V6 (core.num.U128.to_be_bytes destination))) := by
  unfold DatagramEndpoints.addresses
  cases self <;>
    simp only [CoreEffect.Addresses.v4_eq, CoreEffect.Addresses.v6_eq, bind_ok]

end DatagramsEffect
