import Entropy
import FictionetLayerLink
import Library
import LinkLayer.Effect.Constants

/-! # `nd::draw_from` and `Nd::draw`, the one place proofs read them

A draw between zero and `most` from Neighbor Discovery's ChaCha20 stream.
When the stream can give one 64-bit word, the draw is the high half of
`word * (most + 1)` and the stream moves past the word; when it cannot (its
keystream has ended), the draw is `otherwise` and the stream is unchanged.

`StreamOk` is core's stream invariant for ChaCha20: the state the draws
read. Every draw keeps it, so the draw always returns. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open EntropySpec (Generator keystreamLength)

set_option autoImplicit false

namespace LinkEffect.Nd

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Neighbor Discovery's stream is a well-formed ChaCha20 stream state. -/
def StreamOk (random : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) : Prop :=
  EntropyProofs.Inv Generator.chacha20 () random

/-- The stream can give one more 64-bit word. -/
def CanDraw (random : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) : Prop :=
  (EntropyProofs.view random).pos + 8 ≤ keystreamLength

/-- What a run of `draw_from random most otherwise` gave: `r` and the
stream `random'`. -/
structure DrawFromRun (random : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (most otherwise r : U64)
    (random' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) : Prop where
  /-- The stream after the draw is well formed. -/
  ok : StreamOk random'
  /-- With a word left: the word's multiply-high into `most + 1` values,
  and the stream eight octets on. -/
  drawn : CanDraw random → ∃ word : U64,
    word.val = Wire.leNat (Generator.chacha20.window (EntropyProofs.view random).seed
        (EntropyProofs.view random).pos 8) ∧
      r.val = word.val * (most.val + 1) / 2 ^ 64 ∧
      EntropyProofs.view random' = (EntropyProofs.view random).skip 8
  /-- At the keystream's end: `otherwise`, and the stream as it was. -/
  ended : ¬ CanDraw random → r = otherwise ∧ random' = random

/-- The draw is at most `most`. -/
theorem DrawFromRun.le {random random' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20}
    {most otherwise r : U64} (h : DrawFromRun random most otherwise r random')
    (ho : otherwise.val ≤ most.val) : r.val ≤ most.val := by
  by_cases hc : CanDraw random
  · obtain ⟨word, -, hr, -⟩ := h.drawn hc
    have hw : word.val < 2 ^ 64 := by scalar_tac
    rw [hr, Nat.div_le_iff_le_mul_add_pred (by positivity), Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hw.le) (by omega)
  · rw [(h.ended hc).1]; exact ho

/-- `draw_from` on a well-formed stream returns, and its result is the run
`DrawFromRun`. -/
theorem draw_from_spec (random : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (most otherwise : U64) (h : StreamOk random) :
    ∃ r random', nd.draw_from random most otherwise = ok (r, random') ∧
      DrawFromRun random most otherwise r random' := by
  unfold nd.draw_from
  rw [EntropyProofs.can_draw_spec]
  simp only [Std.bind_ok]
  by_cases hc : CanDraw random
  · have hd : (EntropyProofs.view random).pos + nd.DRAW_OCTETS.val ≤ keystreamLength := by
      rw [LinkEffect.draw_octets_eq]; exact hc
    simp only [hd, decide_true, ↓reduceIte]
    have hu := EntropyProofs.random_u64_spec _ _ _ EntropyProofs.chacha20_computes random h
    rw [EntropyProofs.Advances.iff_of_le hc] at hu
    obtain ⟨word, random', hw, hval, hinv, hview⟩ := hu
    simp only [hw, Std.bind_ok, lift]
    have hwv : word.val < 2 ^ 64 := by scalar_tac
    have hmv : most.val < 2 ^ 64 := by scalar_tac
    have fw := core.convert.num.FromU128U64.from_val_eq word
    have fm := core.convert.num.FromU128U64.from_val_eq most
    obtain ⟨i2, e2, v2⟩ := LinkEffect.Nd.ok_of_spec (U128.add_spec
      (x := core.convert.num.FromU128U64.from most) (y := 1#u128)
      (by rw [fm]; simp [U128.max, U128.numBits]; omega))
    have v2' : i2.val = most.val + 1 := by rw [v2, fm]; rfl
    have hprod : word.val * (most.val + 1) < 2 ^ 128 := by
      calc word.val * (most.val + 1) < 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_lt_mul_of_lt_of_le hwv (by omega) (by positivity)
        _ = 2 ^ 128 := by norm_num
    obtain ⟨i3, e3, v3⟩ := LinkEffect.Nd.ok_of_spec (U128.mul_spec
      (x := core.convert.num.FromU128U64.from word) (y := i2)
      (by rw [fw, v2']; simp [U128.max, U128.numBits]; omega))
    have v3' : i3.val = word.val * (most.val + 1) := by rw [v3, fw, v2']
    obtain ⟨i4, e4, v4, -⟩ := LinkEffect.Nd.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec i3 (64#i32) (by decide) (by decide))
    have v4' : i4.val = word.val * (most.val + 1) / 2 ^ 64 := by
      rw [v4, v3', Nat.shiftRight_eq_div_pow]; rfl
    have hlt : i4.val < 2 ^ 64 := by
      rw [v4', Nat.div_lt_iff_lt_mul (by positivity)]
      calc word.val * (most.val + 1) < 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_lt_mul_of_lt_of_le hwv (by omega) (by positivity)
        _ = 2 ^ 64 * 2 ^ 64 := rfl
    simp only [e2, Std.bind_ok]
    show ∃ r random'_1, (do
        let i3 ← core.convert.num.FromU128U64.from word * i2
        let i4 ← i3 >>> 64#i32
        ok (UScalar.cast UScalarTy.U64 i4, random')) = ok (r, random'_1) ∧
      DrawFromRun random most otherwise r random'_1
    simp only [e3, e4, Std.bind_ok]
    refine ⟨_, random', rfl, hinv, fun _ => ⟨word, hval, ?_, hview⟩, fun h' => absurd hc h'⟩
    rw [UScalar.cast_val_eq, v4']
    exact Nat.mod_eq_of_lt (by rw [← v4']; simpa using hlt)
  · have hd : ¬ (EntropyProofs.view random).pos + nd.DRAW_OCTETS.val ≤ keystreamLength := by
      rw [LinkEffect.draw_octets_eq]; exact hc
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨otherwise, random, rfl, h, fun h' => absurd h' hc, fun _ => ⟨rfl, rfl⟩⟩

/-- `Nd::draw` is `draw_from` on the ND state's stream, with zero when the
stream cannot draw: it returns, and keeps every other field. -/
theorem draw_spec {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)
    (self : nd.Nd M A N O N6 R6 D6 W OU) (most : U64) (h : StreamOk self.random) :
    ∃ r random', nd.Nd.draw mi self most = ok (r, { self with random := random' }) ∧
      DrawFromRun self.random most 0#u64 r random' := by
  obtain ⟨r, random', hd, hrun⟩ := draw_from_spec self.random most 0#u64 h
  exact ⟨r, random', by unfold nd.Nd.draw; rw [hd, Std.bind_ok]; rfl, hrun⟩

/-- `Nd::draw` leaves the link's own addresses as they are, whatever the state of the stream. -/
theorem draw_own {M A N O N6 R6 D6 W OU : Type} {mi : memory.Memory M A N O N6 R6 D6 W OU}
    {n n' : nd.Nd M A N O N6 R6 D6 W OU} {most drawn : U64} (run : nd.Nd.draw mi n most = ok (drawn, n')) :
    n'.own = n.own ∧ n'.own_len = n.own_len := by
  unfold nd.Nd.draw at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact ⟨rfl, rfl⟩

/-- `Nd::draw` leaves the Neighbor Cache as it is. -/
theorem draw_cache {M A N O N6 R6 D6 W OU : Type} {mi : memory.Memory M A N O N6 R6 D6 W OU}
    {n n' : nd.Nd M A N O N6 R6 D6 W OU} {most drawn : U64} (run : nd.Nd.draw mi n most = ok (drawn, n')) :
    n'.cache = n.cache := by
  unfold nd.Nd.draw at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  rfl

end LinkEffect.Nd
