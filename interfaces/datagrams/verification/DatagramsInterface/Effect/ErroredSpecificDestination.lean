import DatagramsInterface.Effect.ErroredDestination
import Library
import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_specific_destination

/-! # `Errored.specific_destination`, the one place proofs read it

`ErroredSharedASliceU8.specific_destination self` matches `self.specific`:
- `Specific.Destination`: runs `Errored.destination self` and wraps in `some`;
- `Specific.Own4 a`: returns `some (Address.V4 a)`;
- `Specific.Unknown` / `Specific.Acquiring`: returns `none`.

`errored_specific_destination_effect` states its run as
`ErroredSpecificDestinationRun`. This is the only file that unfolds
`ErroredSharedASliceU8.specific_destination`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Errored.specific_destination` answers. -/
inductive ErroredSpecificDestinationRun (self : Errored (Slice U8)) :
    Option fictionet_core.addresses.Address → Prop
  /-- `Specific.Destination`: delegates to `Errored.destination`. -/
  | destination {a : fictionet_core.addresses.Address}
      (spec : self.specific = .Destination)
      (dst_run : ErroredDestinationRun self a) :
      ErroredSpecificDestinationRun self (some a)
  /-- `Specific.Own4 a`: returns `some (.V4 a)`. -/
  | own4 {a : Std.Array U8 4#usize}
      (spec : self.specific = .Own4 a) :
      ErroredSpecificDestinationRun self (some (.V4 a))
  /-- `Specific.Unknown`: returns `none`. -/
  | unknown
      (spec : self.specific = .Unknown) :
      ErroredSpecificDestinationRun self none
  /-- `Specific.Acquiring`: returns `none`. -/
  | acquiring
      (spec : self.specific = .Acquiring) :
      ErroredSpecificDestinationRun self none

theorem errored_specific_destination_to_run {self : Errored (Slice U8)}
    {out : Option fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.specific_destination self = ok out) :
    ErroredSpecificDestinationRun self out := by
  unfold ErroredSharedASliceU8.specific_destination at h
  cases hs : self.specific with
  | Destination =>
    rw [hs] at h
    obtain ⟨a, hdst, hret⟩ := Library.bind_ok_inv h
    cases Library.ok_inj hret
    exact .destination hs (errored_destination_to_run hdst)
  | Own4 a =>
    rw [hs] at h
    cases Library.ok_inj h
    exact .own4 hs
  | Unknown =>
    rw [hs] at h
    cases Library.ok_inj h
    exact .unknown hs
  | Acquiring =>
    rw [hs] at h
    cases Library.ok_inj h
    exact .acquiring hs

theorem errored_specific_destination_of_run {self : Errored (Slice U8)}
    {out : Option fictionet_core.addresses.Address}
    (run : ErroredSpecificDestinationRun self out) :
    ErroredSharedASliceU8.specific_destination self = ok out := by
  unfold ErroredSharedASliceU8.specific_destination
  match run with
  | .destination (spec := hs) (dst_run := hdst) =>
    rw [hs, errored_destination_of_run hdst, bind_ok]
  | .own4 (spec := hs) =>
    rw [hs]
  | .unknown (spec := hs) =>
    rw [hs]
  | .acquiring (spec := hs) =>
    rw [hs]

/-- `Errored.specific_destination` returns `out` if and only if an
`ErroredSpecificDestinationRun` yields `out`. -/
theorem errored_specific_destination_effect (self : Errored (Slice U8))
    (out : Option fictionet_core.addresses.Address) :
    ErroredSharedASliceU8.specific_destination self = ok out ↔
      ErroredSpecificDestinationRun self out :=
  ⟨errored_specific_destination_to_run, errored_specific_destination_of_run⟩

end DatagramsEffect
