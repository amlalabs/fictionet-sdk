import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_source
import Library

/-! # The control source address of a carrier error -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The error's recorded control source converted to network-order bytes. -/
inductive ErroredSourceRun (self : Errored (Slice U8)) :
    fictionet_core.addresses.Address → Prop
  | v6 {src dst : U128} (endpoints : self.control_endpoints = .V6 src dst) :
      ErroredSourceRun self (.V6 (core.num.U128.to_be_bytes src))
  | v4 {src dst : U32} (endpoints : self.control_endpoints = .V4 src dst) :
      ErroredSourceRun self (.V4 (core.num.U32.to_be_bytes src))

theorem errored_source_to_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.source self = ok out) :
    ErroredSourceRun self out := by
  cases hends : self.control_endpoints with
  | V4 src dst =>
    simp only [ErroredSharedASliceU8.source, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, lift, bind_ok, uncurry_apply_pair] at h
    cases Library.ok_inj h
    exact .v4 hends
  | V6 src dst =>
    simp only [ErroredSharedASliceU8.source, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v6, lift, bind_ok, uncurry_apply_pair] at h
    cases Library.ok_inj h
    exact .v6 hends

theorem errored_source_of_run {self : Errored (Slice U8)}
    {out : fictionet_core.addresses.Address}
    (run : ErroredSourceRun self out) :
    ErroredSharedASliceU8.source self = ok out := by
  cases run with
  | v4 hends =>
    simp only [ErroredSharedASliceU8.source, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v4, lift, bind_ok, uncurry_apply_pair]
  | v6 hends =>
    simp only [ErroredSharedASliceU8.source, hends, DatagramEndpoints.addresses,
      fictionet_core.addresses.Address.v6, lift, bind_ok, uncurry_apply_pair]

/-- `Errored.source` returns `out` if and only if an `ErroredSourceRun` yields `out`. -/
theorem errored_source_effect (self : Errored (Slice U8))
    (out : fictionet_core.addresses.Address) :
    ErroredSharedASliceU8.source self = ok out ↔
      ErroredSourceRun self out :=
  ⟨errored_source_to_run, errored_source_of_run⟩

end DatagramsEffect
