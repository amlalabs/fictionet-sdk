import FictionetRouter.Groups.cuts_piece
import Library

/-! # Effect of `cuts::piece`

`cuts::piece` chooses the next fragment (or whole packet) of `octets` after
`sent` data octets on a link of `mtu` octets. When `octets` is non-empty and
its header length plus `sent` fits within `octets`, `cuts::piece` returns
without error, keeps `start + data ≤ octets.length`, and whenever `more` is
set aligns `data` to eight octets (and makes `data ≥ 8` whenever `mtu` fits
the header plus eight octets). -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Cuts

/-- What `cuts::piece` returns on valid inputs. -/
structure PiecePost (octets : Slice U8) (sent : Usize) (mtu : U32) (p : cuts.Piece) : Prop where
  start_eq : p.start.val = p.header.val + sent.val
  within : p.start.val + p.data.val ≤ octets.length
  more_align : p.more = true → p.data.val % 8 = 0
  more_pos : p.more = true → p.header.val + 8 ≤ mtu.val → 8 ≤ p.data.val
  whole_done : p.more = false → p.start.val + p.data.val = octets.length
  v4_more : p.more = true → octets.val[0]!.val / 16 = 4

private theorem usize_and_not7_val (x : Usize) :
    (x &&& ~~~ 7#usize).val = x.val - x.val % 8 := by
  have hnb : 3 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hlt : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have h7 : (7#usize).val = 7 := by scalar_tac
  have hnot : (~~~ 7#usize).val = 2 ^ UScalarTy.Usize.numBits - 1 - 7 := by
    show (~~~ (7#usize).bv).toNat = _
    rw [BitVec.toNat_not]
    change 2 ^ UScalarTy.Usize.numBits - 1 - (7#usize).val = _
    rw [h7]
  have heq : 2 ^ UScalarTy.Usize.numBits - 1 - 7 =
      (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 := by
    have hp : 2 ^ UScalarTy.Usize.numBits = 2 ^ (UScalarTy.Usize.numBits - 3) * 8 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hnb]
    have hpos : 1 ≤ 2 ^ (UScalarTy.Usize.numBits - 3) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [UScalar.val_and, hnot, heq]
  have hsub : x.val - x.val % 8 = (x.val / 8) * 8 := by omega
  rw [hsub]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  match i with
  | 0 =>
    have h1 : (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 / 2 ^ 0 % 2 = 0 := by omega
    have h2 : x.val / 8 * 8 / 2 ^ 0 % 2 = 0 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, h1, h2]
    simp
  | 1 =>
    have h1 : (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 / 2 ^ 1 % 2 = 0 := by omega
    have h2 : x.val / 8 * 8 / 2 ^ 1 % 2 = 0 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, h1, h2]
    simp
  | 2 =>
    have h1 : (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 / 2 ^ 2 % 2 = 0 := by omega
    have h2 : x.val / 8 * 8 / 2 ^ 2 % 2 = 0 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, h1, h2]
    simp
  | i + 3 =>
    have hpow : 2 ^ (i + 3) = 2 ^ i * 8 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    have hdiv : ∀ k, (k * 8) / 2 ^ (i + 3) = k / 2 ^ i := fun k => by
      rw [hpow, Nat.mul_div_mul_right _ _ (by decide)]
    have hmask : ((2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8).testBit (i + 3) =
        decide (i < UScalarTy.Usize.numBits - 3) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_two_pow_sub_one]
    have hrhs : (x.val / 8 * 8).testBit (i + 3) = x.val.testBit (i + 3) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.div_div_eq_div_mul, Nat.mul_comm 8,
        ← hpow, ← Nat.testBit_eq_decide_div_mod_eq]
    rw [hmask, hrhs]
    by_cases hlti : i + 3 < UScalarTy.Usize.numBits
    · rw [decide_eq_true (by omega : i < UScalarTy.Usize.numBits - 3), Bool.and_true]
    · have hx0 : x.val.testBit (i + 3) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [decide_eq_false (by omega : ¬ i < UScalarTy.Usize.numBits - 3), hx0, Bool.and_false]

theorem piece_spec (octets : Slice U8) (sent : Usize) (mtu : U32)
    (h0 : 0 < octets.length)
    (hlen : octets.val[0]!.val / 16 = 4 →
      ∃ hl, header.ipv4_header_len octets = ok hl ∧ hl.val + sent.val ≤ octets.length)
    (hnon4 : octets.val[0]!.val / 16 ≠ 4 → sent.val ≤ octets.length) :
    cuts.piece octets sent mtu ⦃ p => PiecePost octets sent mtu p ⦄ := by
  unfold cuts.piece
  step as ⟨b0, hb0⟩
  step as ⟨ver, hver, _⟩
  have hvv : ver.val = octets.val[0]!.val / 16 := by
    simp only [getElem!_pos octets.val 0 h0]
    rw [hver, hb0, Nat.shiftRight_eq_div_pow]
  by_cases hv4 : ver = 4#u8
  · have hv4' : octets.val[0]!.val / 16 = 4 := by
      have : ver.val = 4 := by rw [hv4]; rfl
      omega
    obtain ⟨hl, hhl, hfit⟩ := hlen hv4'
    simp only [hv4, ↓reduceIte, hhl, bind_ok]
    step as ⟨start, hstart⟩
    step as ⟨left, hleft⟩
    simp only [lift, bind_ok]
    set mtuU := UScalar.cast .Usize mtu
    set room := core.num.Usize.saturating_sub mtuU hl
    have hmtuU : mtuU.val = mtu.val := by
      have h1 : mtu.val < 2 ^ 32 := mtu.hBounds
      have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
      rw [show mtuU = UScalar.cast .Usize mtu from rfl, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hroom : room.val = mtu.val - hl.val := by
      rw [show room = core.num.Usize.saturating_sub mtuU hl from rfl,
        Library.usize_saturating_sub_val, hmtuU]
    by_cases hmore : left > room
    · simp only [hmore, decide_true, Bool.and_self, ↓reduceIte, WP.spec_ok]
      have hd_eq : (room &&& ~~~ 7#usize).val = room.val - room.val % 8 :=
        usize_and_not7_val room
      refine ⟨hstart, ?_, ?_, ?_, ?_, ?_⟩
      · change start.val + (room &&& ~~~ 7#usize).val ≤ octets.length
        scalar_tac
      · intro _
        change (room &&& ~~~ 7#usize).val % 8 = 0
        omega
      · intro _ hmtu8
        dsimp only at hmtu8
        change 8 ≤ (room &&& ~~~ 7#usize).val
        omega
      · intro h; simp at h
      · intro _; exact hv4'
    · simp only [hmore, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨hstart, ?_, ?_, ?_, ?_, ?_⟩
      · scalar_tac
      · intro h; simp at h
      · intro h; simp at h
      · intro _; scalar_tac
      · intro h; simp at h
  · have hne4 : octets.val[0]!.val / 16 ≠ 4 := by
      intro hc
      exact hv4 (UScalar.eq_of_val_eq (by rw [hvv, hc]; rfl))
    have hfit := hnon4 hne4
    simp only [hv4, ↓reduceIte, bind_ok]
    step as ⟨start, hstart⟩
    step as ⟨left, hleft⟩
    simp only [lift, bind_ok, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨hstart, ?_, ?_, ?_, ?_, ?_⟩
    · scalar_tac
    · intro h; simp at h
    · intro h; simp at h
    · intro _; scalar_tac
    · intro h; simp at h

theorem piece_ok (octets : Slice U8) (sent : Usize) (mtu : U32)
    (h0 : 0 < octets.length)
    (hlen : octets.val[0]!.val / 16 = 4 →
      ∃ hl, header.ipv4_header_len octets = ok hl ∧ hl.val + sent.val ≤ octets.length)
    (hnon4 : octets.val[0]!.val / 16 ≠ 4 → sent.val ≤ octets.length) :
    ∃ p, cuts.piece octets sent mtu = ok p ∧ PiecePost octets sent mtu p :=
  Library.ok_of_spec (piece_spec octets sent mtu h0 hlen hnon4)

end RouterProofs.Cuts
