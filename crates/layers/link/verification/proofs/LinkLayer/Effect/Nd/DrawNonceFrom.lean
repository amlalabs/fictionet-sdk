import LinkLayer.Effect.Nd.DrawFrom
import LinkLayer.Effect.Constants

/-! # `nd::draw_nonce_from` and `Nd::draw_nonce`, the one place proofs read them

One bounded six-octet nonce draw from the separate DAD ChaCha20 stream. When
the stream can give one 64-bit word, the low 48 bits are taken; if all 48 bits
are zero, the nonce is `1` (RFC 7527 section 4.1 requires a nonzero nonce).
When the stream cannot give a word (exhausted), the draw returns `0` (absent)
and leaves the stream unchanged, so the caller runs conservative DAD without
nonce-based loopback suppression. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open EntropySpec (Generator keystreamLength)

set_option autoImplicit false

namespace LinkEffect.Nd

/-- What a run of `draw_nonce_from nonces` gave: `r` and the stream `nonces'`. -/
structure DrawNonceRun
    (nonces : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (r : U64)
    (nonces' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) : Prop where
  /-- The stream after the draw is well formed. -/
  ok : StreamOk nonces'
  /-- The returned value always fits in 48 bits (`0` means absent). -/
  lt_pow : r.val < 2 ^ 48
  /-- With a word left: the low 48 bits of the next keystream word, mapping an
  all-zero 48-bit word to `1`, and the stream eight octets on. -/
  drawn : CanDraw nonces → ∃ word : U64,
    word.val = Wire.leNat (Generator.chacha20.window (EntropyProofs.view nonces).seed
        (EntropyProofs.view nonces).pos 8) ∧
      r.val = (if word.val % 2 ^ 48 = 0 then 1 else word.val % 2 ^ 48) ∧
      EntropyProofs.view nonces' = (EntropyProofs.view nonces).skip 8
  /-- At the keystream's end: `0` (absent), and the stream unchanged. -/
  ended : ¬ CanDraw nonces → r = 0#u64 ∧ nonces' = nonces

/-- Normal draw: when the stream has a word left and its low 48 bits are
nonzero, the draw returns that exact 48-bit nonzero value. -/
theorem DrawNonceRun.normal
    {nonces nonces' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20} {r : U64}
    (h : DrawNonceRun nonces r nonces') (hc : CanDraw nonces)
    (hnz : Wire.leNat (Generator.chacha20.window (EntropyProofs.view nonces).seed
        (EntropyProofs.view nonces).pos 8) % 2 ^ 48 ≠ 0) :
    0 < r.val ∧ r.val < 2 ^ 48 ∧
      r.val = Wire.leNat (Generator.chacha20.window (EntropyProofs.view nonces).seed
        (EntropyProofs.view nonces).pos 8) % 2 ^ 48 := by
  obtain ⟨word, hval, hr, -⟩ := h.drawn hc
  rw [← hval] at hnz
  refine ⟨?_, h.lt_pow, ?_⟩
  · rw [hr, ite_eq_right hnz]; omega
  · rw [hr, ite_eq_right hnz, hval]

/-- Zero-word draw: when the stream has a word left whose low 48 bits are zero,
the draw maps it to `1`. -/
theorem DrawNonceRun.zeroWord
    {nonces nonces' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20} {r : U64}
    (h : DrawNonceRun nonces r nonces') (hc : CanDraw nonces)
    (hz : Wire.leNat (Generator.chacha20.window (EntropyProofs.view nonces).seed
        (EntropyProofs.view nonces).pos 8) % 2 ^ 48 = 0) :
    r = 1#u64 := by
  obtain ⟨word, hval, hr, -⟩ := h.drawn hc
  rw [← hval] at hz
  apply UScalar.eq_of_val_eq
  rw [hr, ite_eq_left hz]
  rfl

/-- Exhausted draw: when the stream cannot give a word, the draw returns `0`
(absent) and leaves the stream unchanged. -/
theorem DrawNonceRun.exhausted
    {nonces nonces' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20} {r : U64}
    (h : DrawNonceRun nonces r nonces') (he : ¬ CanDraw nonces) :
    r = 0#u64 ∧ nonces' = nonces :=
  h.ended he

/-- `draw_nonce_from` on a well-formed stream returns in a single bounded step,
and its result is `DrawNonceRun`. -/
theorem draw_nonce_from_spec
    (nonces : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (h : StreamOk nonces) :
    ∃ r nonces', nd.draw_nonce_from nonces = ok (r, nonces') ∧
      DrawNonceRun nonces r nonces' := by
  unfold nd.draw_nonce_from
  rw [EntropyProofs.can_draw_spec]
  simp only [Std.bind_ok]
  by_cases hc : CanDraw nonces
  · have hd : (EntropyProofs.view nonces).pos + nd.DRAW_OCTETS.val ≤ keystreamLength := by
      rw [LinkEffect.draw_octets_eq]; exact hc
    simp only [hd, decide_true, ↓reduceIte]
    have hu := EntropyProofs.random_u64_spec _ _ _ EntropyProofs.chacha20_computes nonces h
    rw [EntropyProofs.Advances.iff_of_le hc] at hu
    obtain ⟨word, nonces1, hw, hval, hinv, hview⟩ := hu
    simp only [hw, Std.bind_ok, lift]
    have hmask : (word &&& 281474976710655#u64).val = word.val % 2 ^ 48 := by
      have hbv : (word &&& 281474976710655#u64).val = word.val &&& (2 ^ 48 - 1) := rfl
      rw [hbv, Nat.and_two_pow_sub_one_eq_mod]
    by_cases hzero : (word &&& 281474976710655#u64) = 0#u64
    · have hmod : word.val % 2 ^ 48 = 0 := by
        rw [← hmask, hzero]; rfl
      refine ⟨1#u64, nonces1, ?_, hinv, by decide, fun _ => ⟨word, hval, ?_, hview⟩,
        fun h' => absurd hc h'⟩
      · simp [hzero]
      · rw [ite_eq_left hmod]; rfl
    · have hmod : word.val % 2 ^ 48 ≠ 0 := by
        intro hz
        apply hzero
        apply UScalar.eq_of_val_eq
        rw [hmask, hz]; rfl
      refine ⟨word &&& 281474976710655#u64, nonces1, ?_, hinv, ?_,
        fun _ => ⟨word, hval, ?_, hview⟩, fun h' => absurd hc h'⟩
      · simp [hzero]
      · rw [hmask]; exact Nat.mod_lt _ (by decide)
      · rw [hmask, ite_eq_right hmod]
  · have hd : ¬ (EntropyProofs.view nonces).pos + nd.DRAW_OCTETS.val ≤ keystreamLength := by
      rw [LinkEffect.draw_octets_eq]; exact hc
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨0#u64, nonces, rfl, h, by decide, fun h' => absurd h' hc, fun _ => ⟨rfl, rfl⟩⟩

/-- `Nd::draw_nonce` draws from the separate `nonces` stream, preserving every
other field of `Nd`. -/
theorem draw_nonce_spec {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)
    (self : nd.Nd M A N O N6 R6 D6 W OU) (h : StreamOk self.nonces) :
    ∃ r nonces', nd.Nd.draw_nonce mi self = ok (r, { self with nonces := nonces' }) ∧
      DrawNonceRun self.nonces r nonces' := by
  obtain ⟨r, nonces', hd, hrun⟩ := draw_nonce_from_spec self.nonces h
  exact ⟨r, nonces', by unfold nd.Nd.draw_nonce; rw [hd, Std.bind_ok]; rfl, hrun⟩

/-- `Nd::draw_nonce` leaves the link's own addresses as they are, whatever the state of the stream. -/
theorem draw_nonce_own {M A N O N6 R6 D6 W OU : Type} {mi : memory.Memory M A N O N6 R6 D6 W OU}
    {n n' : nd.Nd M A N O N6 R6 D6 W OU} {drawn : U64} (run : nd.Nd.draw_nonce mi n = ok (drawn, n')) :
    n'.own = n.own ∧ n'.own_len = n.own_len := by
  unfold nd.Nd.draw_nonce at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact ⟨rfl, rfl⟩

/-- `Nd::draw_nonce` leaves the Neighbor Cache as it is. -/
theorem draw_nonce_cache {M A N O N6 R6 D6 W OU : Type} {mi : memory.Memory M A N O N6 R6 D6 W OU}
    {n n' : nd.Nd M A N O N6 R6 D6 W OU} {drawn : U64} (run : nd.Nd.draw_nonce mi n = ok (drawn, n')) :
    n'.cache = n.cache := by
  unfold nd.Nd.draw_nonce at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  rfl

end LinkEffect.Nd
