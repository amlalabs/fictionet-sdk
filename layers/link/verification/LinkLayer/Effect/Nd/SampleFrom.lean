import LinkLayer.Effect.Nd.DrawFrom
import Link.Spec.NdHost
import Library

/-! # `nd::sample_from` and `Nd::sample_reachable`, the one place proofs read them

A random `ReachableTime` for `base`: `least = ⌈base / 2⌉` plus a draw
between zero and `most - least`, where `most = ⌊base / 2⌋ + base`. When the
stream cannot draw, the draw is `base - least`, so the sample is `base`.
For a `base` that fits in 32 bits the sample is in RFC 4861's range (section
6.3.2), and the stream stays well formed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect.Nd

/-- What a run of `sample_from random base` gave: `sample` and the stream
`random'`. -/
structure SampleFromRun (random : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (base sample : U64)
    (random' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) : Prop where
  /-- The stream after the sample is well formed. -/
  ok : StreamOk random'
  /-- The sample is between 0.5 and 1.5 times `base`. -/
  inRange : _root_.Link.Nd.Host.ReachableTimeOk base.val sample.val
  /-- With a word left, the stream is eight octets on. -/
  drawn : CanDraw random →
    EntropyProofs.view random' = (EntropyProofs.view random).skip 8
  /-- At the keystream's end: `base`, and the stream as it was. -/
  ended : ¬ CanDraw random → sample = base ∧ random' = random

/-- `sample_from` on a well-formed stream and a 32-bit `base` returns, and
its result is the run `SampleFromRun`. -/
theorem sample_from_spec (random : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (base : U64) (hb : base.val ≤ U32.max) (h : StreamOk random) :
    ∃ sample random', nd.sample_from random base = ok (sample, random') ∧
      SampleFromRun random base sample random' := by
  unfold nd.sample_from
  have hu32 : U32.max = 4294967295 := by
    simp [U32.max, U32.numBits, UScalarTy.numBits]
  obtain ⟨least, hleast, hlb1, hlb2⟩ := ok_of_spec
    (core.num.U64.div_ceil.spec_bounds base 2#u64 (by decide))
  have h2 : (2#u64).val = 2 := rfl
  rw [h2] at hlb1 hlb2
  simp only [hleast, Std.bind_ok]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.div_spec base (y := 2#u64) (by decide))
  rw [h2] at hiv
  simp only [hi, Std.bind_ok, lift]
  have hsat := UScalar.saturating_add_val_eq i base
  have hmax : (UScalar.max .U64 : Nat) = 2 ^ 64 - 1 := by
    simp [UScalarTy.numBits, U64.max, U64.numBits]
  have hmost : (core.num.U64.saturating_add i base).val = i.val + base.val := by
    change (core.num.U64.saturating_add i base).val = min (UScalar.max .U64) (i.val + base.val) at hsat
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.sub_spec (x := core.num.U64.saturating_add i base)
    (y := least) (by omega))
  simp only [hi1, Std.bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.sub_spec (x := base) (y := least) (by omega))
  simp only [hi2, Std.bind_ok]
  obtain ⟨r, random', hdraw, hrun⟩ := draw_from_spec random i1 i2 h
  have hle := hrun.le (by omega)
  simp only [hdraw, Std.bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U64.add_spec (x := least) (y := r) (by
    simp [U64.max, U64.numBits]; omega))
  refine ⟨i4, random', ?_, hrun.ok, ?_, fun hc => (hrun.drawn hc).choose_spec.2.2, fun hc => ?_⟩
  · show (do let i4 ← least + r; ok (i4, random')) = ok (i4, random')
    rw [hi4, Std.bind_ok]
  · unfold _root_.Link.Nd.Host.ReachableTimeOk
    omega
  · obtain ⟨hr, hs⟩ := hrun.ended hc
    refine ⟨UScalar.eq_of_val_eq ?_, hs⟩
    rw [hi4v, hr, hi2v.1]
    omega

/-- `Nd::sample_reachable` is `sample_from` on the ND state's stream: it
returns, and keeps every other field. -/
theorem sample_reachable_spec {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)
    (self : nd.Nd M A N O N6 R6 D6 W OU) (base : U64) (hb : base.val ≤ U32.max)
    (h : StreamOk self.random) :
    ∃ sample random', nd.Nd.sample_reachable mi self base = ok (sample, { self with random := random' }) ∧
      SampleFromRun self.random base sample random' := by
  obtain ⟨sample, random', hs, hrun⟩ := sample_from_spec self.random base hb h
  exact ⟨sample, random', by unfold nd.Nd.sample_reachable; rw [hs, Std.bind_ok]; rfl, hrun⟩

/-- `Nd::sample_reachable` changes only the stream. -/
theorem sample_reachable_keeps {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)
    {self n : nd.Nd M A N O N6 R6 D6 W OU} {base sample : U64}
    (h : nd.Nd.sample_reachable mi self base = ok (sample, n)) :
    n = { self with random := n.random } := by
  unfold nd.Nd.sample_reachable at h
  obtain ⟨⟨drawn, random'⟩, -, h⟩ := Library.bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rfl

/-- A sample leaves a well-formed stream, whatever `base` is. -/
theorem sample_reachable_ok {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)
    {n n' : nd.Nd M A N O N6 R6 D6 W OU} {base sample : U64} (stream : StreamOk n.random)
    (h : nd.Nd.sample_reachable mi n base = ok (sample, n')) : StreamOk n'.random := by
  unfold nd.Nd.sample_reachable at h
  obtain ⟨⟨_, random⟩, drawn, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  unfold nd.sample_from at drawn
  obtain ⟨_, -, drawn⟩ := Library.bind_ok_inv drawn
  obtain ⟨_, -, drawn⟩ := Library.bind_ok_inv drawn
  obtain ⟨_, -, drawn⟩ := Library.bind_ok_inv drawn
  obtain ⟨most, -, drawn⟩ := Library.bind_ok_inv drawn
  obtain ⟨otherwise, -, drawn⟩ := Library.bind_ok_inv drawn
  obtain ⟨⟨_, _⟩, one, drawn⟩ := Library.bind_ok_inv drawn
  simp only [uncurry_apply_pair] at drawn
  obtain ⟨_, -, drawn⟩ := Library.bind_ok_inv drawn
  obtain ⟨_, _, ran, run⟩ := draw_from_spec n.random most otherwise stream
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (one.symm.trans ran)
  rw [ok.injEq, Prod.mk.injEq] at drawn; rw [← drawn.2]
  exact run.ok

end LinkEffect.Nd
