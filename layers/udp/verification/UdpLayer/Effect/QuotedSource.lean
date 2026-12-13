import FictionetInterfaceDatagrams.Groups.DatagramEndpoints_addresses

/-! # The source endpoint of the quoted datagram

UDP consumes the quote endpoint pair the carrier supplies. The recorded
numeric source is represented as network-order octets for socket matching. -/

open Aeneas Aeneas.Std Result fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpEffect

/-- The source endpoint supplied by the carrier for the quoted datagram. -/
def quotedSource (endpoints : DatagramEndpoints) : fictionet_core.addresses.Address :=
  match endpoints with
  | .V4 source _ => .V4 (core.num.U32.to_be_bytes source)
  | .V6 source _ => .V6 (core.num.U128.to_be_bytes source)

/-- The source projection of the pair read by UDP's error report. -/
abbrev quotedSourceCall (endpoints : DatagramEndpoints) :
    Result fictionet_core.addresses.Address := do
  let (source, _) ← DatagramEndpoints.addresses endpoints
  ok source

/-- The source projection always returns the recorded address. -/
theorem quoted_source_eq (endpoints : DatagramEndpoints) :
    quotedSourceCall endpoints = ok (quotedSource endpoints) := by
  cases endpoints <;>
    simp only [quotedSourceCall, quotedSource, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, fictionet_core.addresses.Address.v6,
      lift, bind_ok, uncurry_apply_pair]

/-- The source returned by the carrier call agrees with its metadata. -/
theorem quoted_source_to_run {endpoints : DatagramEndpoints}
    {source : fictionet_core.addresses.Address} (read : quotedSourceCall endpoints = ok source) :
    source = quotedSource endpoints := by
  rw [quoted_source_eq, Result.ok.injEq] at read
  exact read.symm

/-- A source agreeing with the metadata is exactly the one the call returns. -/
theorem quoted_source_of_run {endpoints : DatagramEndpoints}
    {source : fictionet_core.addresses.Address} (source_eq : source = quotedSource endpoints) :
    quotedSourceCall endpoints = ok source := by
  rw [source_eq, quoted_source_eq]

/-- The source projection does not read the quoted packet again. -/
theorem quoted_source_effect (endpoints : DatagramEndpoints)
    (source : fictionet_core.addresses.Address) :
    quotedSourceCall endpoints = ok source ↔ source = quotedSource endpoints :=
  ⟨quoted_source_to_run, quoted_source_of_run⟩

end UdpEffect
