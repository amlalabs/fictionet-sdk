import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header_at
import DatagramsInterface.Effect.ErroredDestination
import Library

/-! # `Errored.specific_destination`, the one place proofs read it

`ErroredSharedASliceU8.specific_destination self` matches `self.specific`:
- `Specific.Destination`: runs `Errored.destination self` and wraps in `some`;
- `Specific.Own4 a`: returns `some (Address.V4 a)`;
- `Specific.Unknown` / `Specific.Acquiring`: returns `none`.

`errored_specific_destination_effect` states its run as
`ErroredSpecificDestinationRun`, summing the call step with `destination` when
taken. This is the only file that unfolds
`ErroredSharedASliceU8.specific_destination`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- What a run of `Errored.specific_destination` answers and the steps it takes. -/
inductive ErroredSpecificDestinationRun (self : Errored (Slice U8)) :
    Option fictionet_core.addresses.Address → Nat → Prop
  /-- `Specific.Destination`: delegates to `Errored.destination`. -/
  | destination {a : fictionet_core.addresses.Address} {w_dst : Nat}
      (spec : self.specific = .Destination)
      (dst_run : ErroredDestinationRun self a w_dst) :
      ErroredSpecificDestinationRun self (some a) (1 + w_dst)
  /-- `Specific.Own4 a`: returns `some (.V4 a)`. -/
  | own4 {a : Std.Array U8 4#usize}
      (spec : self.specific = .Own4 a) :
      ErroredSpecificDestinationRun self (some (.V4 a)) 1
  /-- `Specific.Unknown`: returns `none`. -/
  | unknown
      (spec : self.specific = .Unknown) :
      ErroredSpecificDestinationRun self none 1
  /-- `Specific.Acquiring`: returns `none`. -/
  | acquiring
      (spec : self.specific = .Acquiring) :
      ErroredSpecificDestinationRun self none 1

/-- Every run of `Errored.specific_destination` produces the same result and step count. -/
theorem ErroredSpecificDestinationRun.det {self : Errored (Slice U8)}
    {o1 o2 : Option fictionet_core.addresses.Address} {s1 s2 : Nat}
    (r1 : ErroredSpecificDestinationRun self o1 s1)
    (r2 : ErroredSpecificDestinationRun self o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .destination (dst_run := hd1) .., .destination (dst_run := hd2) .. =>
    obtain ⟨rfl, rfl⟩ := ErroredDestinationRun.det hd1 hd2
    exact ⟨rfl, rfl⟩
  | .destination (spec := hs1) .., .own4 (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .destination (spec := hs1) .., .unknown (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .destination (spec := hs1) .., .acquiring (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .own4 (spec := hs1), .own4 (spec := hs2) => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl⟩
  | .own4 (spec := hs1), .destination (spec := hs2) .. => rw [hs1] at hs2; cases hs2
  | .own4 (spec := hs1), .unknown (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .own4 (spec := hs1), .acquiring (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .unknown .., .unknown .. => exact ⟨rfl, rfl⟩
  | .unknown (spec := hs1), .destination (spec := hs2) .. => rw [hs1] at hs2; cases hs2
  | .unknown (spec := hs1), .own4 (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .unknown (spec := hs1), .acquiring (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .acquiring .., .acquiring .. => exact ⟨rfl, rfl⟩
  | .acquiring (spec := hs1), .destination (spec := hs2) .. => rw [hs1] at hs2; cases hs2
  | .acquiring (spec := hs1), .own4 (spec := hs2) => rw [hs1] at hs2; cases hs2
  | .acquiring (spec := hs1), .unknown (spec := hs2) => rw [hs1] at hs2; cases hs2

/-- Exact step count of `Errored.specific_destination` from its input. -/
noncomputable def erroredSpecificDestinationSteps (self : Errored (Slice U8)) : Nat :=
  match self.specific with
  | .Destination => 1 + erroredDestinationSteps self
  | .Own4 _ => 1
  | .Unknown => 1
  | .Acquiring => 1

theorem errored_specific_destination_to_run {self : Errored (Slice U8)}
    {out : Option fictionet_core.addresses.Address}
    (h : ErroredSharedASliceU8.specific_destination self = ok out) :
    ErroredSpecificDestinationRun self out (erroredSpecificDestinationSteps self) := by
  unfold ErroredSharedASliceU8.specific_destination at h
  unfold erroredSpecificDestinationSteps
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
    {out : Option fictionet_core.addresses.Address} {steps : Nat}
    (run : ErroredSpecificDestinationRun self out steps) :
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
      ErroredSpecificDestinationRun self out (erroredSpecificDestinationSteps self) :=
  ⟨errored_specific_destination_to_run, errored_specific_destination_of_run⟩

end DatagramsEffect
