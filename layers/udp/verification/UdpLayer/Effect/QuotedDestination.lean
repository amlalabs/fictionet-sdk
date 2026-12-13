import UdpLayer.Effect.QuotedSource

/-! # The destination endpoint of the quoted datagram

UDP consumes the quote endpoint pair the carrier supplies. The recorded
numeric destination is represented as network-order octets for socket matching. -/

open Aeneas Aeneas.Std Result fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpEffect

/-- The destination endpoint supplied by the carrier for the quoted datagram. -/
def quotedDestination (endpoints : DatagramEndpoints) : fictionet_core.addresses.Address :=
  match endpoints with
  | .V4 _ destination => .V4 (core.num.U32.to_be_bytes destination)
  | .V6 _ destination => .V6 (core.num.U128.to_be_bytes destination)

/-- The destination projection of the pair read by UDP's error report. -/
abbrev quotedDestinationCall (endpoints : DatagramEndpoints) :
    Result fictionet_core.addresses.Address := do
  let (_, destination) ← DatagramEndpoints.addresses endpoints
  ok destination

/-- The two projected addresses are returned together by the generated call. -/
theorem quoted_addresses_eq (endpoints : DatagramEndpoints) :
    DatagramEndpoints.addresses endpoints = ok (quotedSource endpoints, quotedDestination endpoints) := by
  cases endpoints <;>
    simp only [quotedSource, quotedDestination, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, fictionet_core.addresses.Address.v6, lift, bind_ok]

/-- The destination projection always returns the recorded address. -/
theorem quoted_destination_eq (endpoints : DatagramEndpoints) :
    quotedDestinationCall endpoints = ok (quotedDestination endpoints) := by
  rw [quotedDestinationCall, quoted_addresses_eq, bind_ok]
  rfl

/-- The destination returned by the carrier call agrees with its metadata. -/
theorem quoted_destination_to_run {endpoints : DatagramEndpoints}
    {destination : fictionet_core.addresses.Address}
    (read : quotedDestinationCall endpoints = ok destination) :
    destination = quotedDestination endpoints := by
  rw [quoted_destination_eq, Result.ok.injEq] at read
  exact read.symm

/-- A destination agreeing with the metadata is exactly the one the call returns. -/
theorem quoted_destination_of_run {endpoints : DatagramEndpoints}
    {destination : fictionet_core.addresses.Address}
    (destination_eq : destination = quotedDestination endpoints) :
    quotedDestinationCall endpoints = ok destination := by
  rw [destination_eq, quoted_destination_eq]

/-- The destination projection does not read the quoted packet again. -/
theorem quoted_destination_effect (endpoints : DatagramEndpoints)
    (destination : fictionet_core.addresses.Address) :
    quotedDestinationCall endpoints = ok destination ↔ destination = quotedDestination endpoints :=
  ⟨quoted_destination_to_run, quoted_destination_of_run⟩

end UdpEffect
