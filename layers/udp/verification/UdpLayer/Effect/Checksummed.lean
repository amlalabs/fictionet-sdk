import FictionetLayerUdp.Groups.checksummed
import Library

/-! # `checksummed`, the one place proofs read it

`checksummed octets` reads the two checksum octets at indices 6 and 7,
returning `Checksummed.Absent` when both are zero and `Checksummed.Checked`
otherwise.

`checksummed_effect` states its run as `ChecksummedRun`. This is the only file that unfolds `checksummed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `checksummed` answers. -/
inductive ChecksummedRun (octets : Slice U8) : Checksummed → Prop
  /-- Both checksum octets are zero. -/
  | absent {hi lo : U8}
      (hi_byte : Slice.index_usize octets 6#usize = ok hi)
      (lo_byte : Slice.index_usize octets 7#usize = ok lo)
      (both_zero : ((hi = 0#u8) && (lo = 0#u8)) = true) :
      ChecksummedRun octets .Absent
  /-- At least one checksum octet is nonzero. -/
  | checked {hi lo : U8}
      (hi_byte : Slice.index_usize octets 6#usize = ok hi)
      (lo_byte : Slice.index_usize octets 7#usize = ok lo)
      (nonzero : ((hi = 0#u8) && (lo = 0#u8)) = false) :
      ChecksummedRun octets .Checked

theorem checksummed_to_run {octets : Slice U8} {out : Checksummed}
    (h : checksummed octets = ok out) :
    ChecksummedRun octets out := by
  unfold checksummed at h
  obtain ⟨hi, hhi, h1⟩ := Library.bind_ok_inv h
  obtain ⟨lo, hlo, h2⟩ := Library.bind_ok_inv h1
  cases hz : ((hi = 0#u8) && (lo = 0#u8)) with
  | true =>
    simp only [hz, ↓reduceIte, Result.ok.injEq] at h2
    subst h2
    exact .absent hhi hlo hz
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
    subst h2
    exact .checked hhi hlo hz

theorem checksummed_of_run {octets : Slice U8} {out : Checksummed}
    (run : ChecksummedRun octets out) :
    checksummed octets = ok out := by
  unfold checksummed
  match run with
  | .absent (hi_byte := hhi) (lo_byte := hlo) (both_zero := hz) =>
    rw [hhi, bind_ok, hlo, bind_ok]
    simp only [hz, ↓reduceIte]
  | .checked (hi_byte := hhi) (lo_byte := hlo) (nonzero := hnz) =>
    rw [hhi, bind_ok, hlo, bind_ok]
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]

/-- `checksummed` returns `out` if and only if a `ChecksummedRun` yields `out`. -/
theorem checksummed_effect (octets : Slice U8) (out : Checksummed) :
    checksummed octets = ok out ↔ ChecksummedRun octets out :=
  ⟨checksummed_to_run, checksummed_of_run⟩

end UdpEffect
