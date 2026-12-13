import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_destination
import Library

/-! # The control destination address of a carrier error -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The error's recorded control destination converted to network-order bytes. -/
inductive ErroredDestinationRun (self : Errored (Slice U8)) :
    fictionet_core.addresses.Address → Prop
  | v6 {src dst : U128} (endpoints : self.control_endpoints = .V6 src dst) :
      ErroredDestinationRun self (.V6 (core.num.U128.to_be_bytes dst))
  | v4 {src dst : U32} (endpoints : self.control_endpoints = .V4 src dst) :
      ErroredDestinationRun self (.V4 (core.num.U32.to_be_bytes dst))

theorem errored_destination_to_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.destination self = ok out) :
    ErroredDestinationRun self out := by
  cases hends : self.control_endpoints with
  | V4 src dst =>
    simp only [ErroredSharedASliceU8.destination, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, lift, bind_ok, uncurry_apply_pair] at h
    cases Library.ok_inj h
    exact .v4 hends
  | V6 src dst =>
    simp only [ErroredSharedASliceU8.destination, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v6, lift, bind_ok, uncurry_apply_pair] at h
    cases Library.ok_inj h
    exact .v6 hends

theorem errored_destination_of_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (run : ErroredDestinationRun self out) :
    ErroredSharedASliceU8.destination self = ok out := by
  cases run with
  | v4 hends =>
    simp only [ErroredSharedASliceU8.destination, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, lift, bind_ok, uncurry_apply_pair]
  | v6 hends =>
    simp only [ErroredSharedASliceU8.destination, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v6, lift, bind_ok, uncurry_apply_pair]

/-- `Errored.destination` returns `out` if and only if an `ErroredDestinationRun` yields `out`. -/
theorem errored_destination_effect (self : Errored (Slice U8))
    (out : fictionet_core.addresses.Address) :
    ErroredSharedASliceU8.destination self = ok out ↔
      ErroredDestinationRun self out :=
  ⟨errored_destination_to_run, errored_destination_of_run⟩

end DatagramsEffect
