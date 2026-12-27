import FictionetLayerUdp.Groups.zero_checksum
import Library

/-! # `zero_checksum`, the one place proofs read it

`zero_checksum quoted` returns `false` when `quoted` has fewer than 8 octets,
and otherwise returns whether octets 6 and 7 are both zero.

`zero_checksum_effect` states its run as `ZeroChecksumRun`. This is the only file that unfolds `zero_checksum`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `zero_checksum` answers. -/
inductive ZeroChecksumRun (quoted : Slice U8) : Bool → Prop
  /-- Fewer than 8 octets: returns `false`. -/
  | short (lt : Slice.len quoted < 8#usize) :
      ZeroChecksumRun quoted false
  /-- At least 8 octets: checks whether octets 6 and 7 are both zero. -/
  | read {hi lo : U8}
      (ge : ¬ Slice.len quoted < 8#usize)
      (hi_byte : Slice.index_usize quoted 6#usize = ok hi)
      (lo_byte : Slice.index_usize quoted 7#usize = ok lo) :
      ZeroChecksumRun quoted ((hi = 0#u8) && (lo = 0#u8))

theorem zero_checksum_to_run {quoted : Slice U8} {out : Bool}
    (h : zero_checksum quoted = ok out) :
    ZeroChecksumRun quoted out := by
  unfold zero_checksum at h
  by_cases hlt : Slice.len quoted < 8#usize
  · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .short hlt
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨hi, hhi, h1⟩ := Library.bind_ok_inv h
    obtain ⟨lo, hlo, hret⟩ := Library.bind_ok_inv h1
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .read hlt hhi hlo

theorem zero_checksum_of_run {quoted : Slice U8} {out : Bool}
    (run : ZeroChecksumRun quoted out) :
    zero_checksum quoted = ok out := by
  unfold zero_checksum
  match run with
  | .short (lt := hlt) =>
    simp only [hlt, ↓reduceIte]
  | .read (ge := hge) (hi_byte := hhi) (lo_byte := hlo) =>
    simp only [hge, ↓reduceIte]
    rw [hhi, bind_ok, hlo, bind_ok]

/-- `zero_checksum` returns `out` if and only if a `ZeroChecksumRun` yields `out`. -/
theorem zero_checksum_effect (quoted : Slice U8) (out : Bool) :
    zero_checksum quoted = ok out ↔ ZeroChecksumRun quoted out :=
  ⟨zero_checksum_to_run, zero_checksum_of_run⟩

end UdpEffect
