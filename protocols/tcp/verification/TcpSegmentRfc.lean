import TcpSegmentRfc.EncodeOptions
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

set_option autoImplicit false

namespace TcpSegmentRfc

/-! ## The header's checksum from the numbers it holds -/

/-- The words of `l` added, each octet weighed by where it stands in its
word: 256 for the high octet, which the first is when `hi`, and 1 for the
low one. -/
def wt : List U8 → Bool → Nat
  | [], _ => 0
  | x :: l, true => x.val * 256 + wt l false
  | x :: l, false => x.val + wt l true

theorem words16_wt : ∀ l : List U8, (Wire.words16 l).sum = wt l true
  | [] => rfl
  | [a] => by simp [Wire.words16, wt]
  | a :: b :: l => by
    simp only [Wire.words16, List.sum_cons, wt, words16_wt l]
    omega

theorem wt_append : ∀ (a b : List U8) (p : Bool),
    wt (a ++ b) p = wt a p + wt b (if a.length % 2 = 0 then p else !p)
  | [], b, p => by simp [wt]
  | x :: a, b, true => by
    have ih := wt_append a b false
    simp only [List.cons_append, wt, ih, List.length_cons]
    by_cases h : a.length % 2 = 0
    · have h' : ¬ (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_true]
      omega
    · have h' : (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_false]
      omega
  | x :: a, b, false => by
    have ih := wt_append a b true
    simp only [List.cons_append, wt, ih, List.length_cons]
    by_cases h : a.length % 2 = 0
    · have h' : ¬ (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_false]
      omega
    · have h' : (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_true]
      omega

theorem wt_even (a b : List U8) (h : a.length % 2 = 0) : wt (a ++ b) true = wt a true + wt b true := by
  rw [wt_append]; simp [h]

/-- Octets moved by one move each to the other half of its word: their
sum is multiplied by 256, which is the same modulo 65535 as the words
there, since 256 * 256 is 1 more than 65535. -/
theorem wt_swap : ∀ l : List U8,
    (256 * wt l true) % 65535 = wt l false % 65535 ∧ (256 * wt l false) % 65535 = wt l true % 65535
  | [] => by simp [wt]
  | x :: l => by
    obtain ⟨h1, h2⟩ := wt_swap l
    simp only [wt]
    constructor <;> omega

@[simp] theorem wt_zeros : ∀ (k : Nat) (p : Bool), wt (List.replicate k 0#u8) p = 0
  | 0, p => by simp [wt]
  | k + 1, true => by simp [List.replicate_succ, wt, wt_zeros k false]
  | k + 1, false => by simp [List.replicate_succ, wt, wt_zeros k true]

theorem wt_be (k n : Nat) : wt (Wire.beBytes (2 * k) n) true % 65535 = n % 65536 ^ k % 65535 := by
  rw [← words16_wt]; exact words16_beBytes_mod k n

/-- What `weigh` gives. -/
theorem weigh_spec (sum : U64) (at' : Usize) (h : sum.val < 281474976710656) :
    segment.weigh sum at' ⦃ r => r.val = if at'.val % 2 = 0 then sum.val else 256 * sum.val ⦄ := by
  unfold segment.weigh
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  by_cases h2 : at'.val % 2 = 0
  · have : (at'.val % (2#usize : Usize).val == 0) = true := by simp [h2]
    simp only [this, ↓reduceIte, WP.spec_ok, h2]
  · have : (at'.val % (2#usize : Usize).val == 0) = false := by simp [h2]
    simp only [this, Bool.false_eq_true, ↓reduceIte, h2]
    step with U64.mul_spec (x := sum) (y := 256#u64) (by simp; scalar_tac) as ⟨r, hr⟩
    rw [hr]; ring

/-- Where `options_sum` stands after the option octets `P`: its sum equal,
modulo 65535, to their words', below `B`, and its place after them. -/
def SumAt (P : List U8) (sum : U64) (at' : Usize) (B : Nat) : Prop :=
  sum.val % 65535 = wt P true % 65535 ∧ at'.val = 20 + P.length ∧ sum.val < B

/-- One more option, `Q`, whose words from an even octet add up, modulo
65535, to `c`, added to the sum weighed by where it starts. -/
theorem sumAt_step {P Q : List U8} {sum : U64} {at' : Usize} {B c w : Nat} (h : SumAt P sum at' B)
    (hc : wt Q true % 65535 = c % 65535) (hw : w = if at'.val % 2 = 0 then c else 256 * c) :
    (sum.val + w) % 65535 = wt (P ++ Q) true % 65535 := by
  obtain ⟨hs, ha, -⟩ := h
  rw [wt_append]
  by_cases hp : P.length % 2 = 0
  · have hap : at'.val % 2 = 0 := by omega
    simp only [hp, ↓reduceIte] at ⊢
    simp only [hap, ↓reduceIte] at hw
    omega
  · have hap : ¬ at'.val % 2 = 0 := by omega
    simp only [hp, ↓reduceIte, Bool.not_true] at ⊢
    simp only [hap, ↓reduceIte] at hw
    have := (wt_swap Q).1
    omega

theorem sum_mss_spec (s : segment.Summary) :
    (match s.mss with
      | none => ok (0#u64, segment.FIXED_LEN)
      | some mss => do
        let i ← lift (UScalar.cast .U64 mss)
        let i1 ← segment.MSS_HEAD + i
        let sum1 ← 0#u64 + i1
        let at1 ← segment.FIXED_LEN + 4#usize
        ok (sum1, at1)) ⦃ p => SumAt (mssR s) p.1 p.2 131072 ⦄ := by
  have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN_eq]
  cases hm : s.mss with
  | none => simp [SumAt, mssR, hm, wt, hF]
  | some m =>
    simp only [segment.MSS_HEAD]
    have hm16 : m.val < 65536 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = m.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1⟩
    step as ⟨a1, ha1⟩
    have hwt : wt (mssR s) true % 65535 = (516 + m.val) % 65535 := by
      have := wt_be 1 m.val
      simp only [Nat.mul_one, pow_one, Nat.mod_eq_of_lt hm16] at this
      simp [mssR, hm, wt]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hwt, hs1, hi1, hiv]; simp
    · rw [ha1, hF]; simp [mssR, hm, Wire.beBytes]
    · rw [hs1, hi1, hiv]; simp; omega

theorem sum_ws_spec (s : segment.Summary) (P : List U8) (sum : U64) (at' : Usize)
    (h : SumAt P sum at' 131072) (hP : P.length ≤ 4) :
    (match s.window_scale with
      | none => ok (sum, at')
      | some shift => do
        let i ← lift (UScalar.cast .U64 shift)
        let i1 ← i * 256#u64
        let i2 ← segment.WINDOW_SCALE_HEAD + i1
        let i3 ← segment.weigh i2 at'
        let sum2 ← sum + i3
        let at2 ← at' + 3#usize
        ok (sum2, at2)) ⦃ p => SumAt (P ++ wsR s) p.1 p.2 67108864 ⦄ := by
  obtain ⟨hs, ha, hb⟩ := h
  cases hm : s.window_scale with
  | none => simp [SumAt, wsR, hm, hs, ha]; omega
  | some c =>
    simp only [segment.WINDOW_SCALE_HEAD]
    have hc : c.val < 256 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = c.val := by rw [hi]; simp
    step with U64.mul_spec (x := i) (y := 256#u64) (by simp; scalar_tac) as ⟨i1, hi1⟩
    have hi1v : i1.val = c.val * 256 := by rw [hi1, hiv]
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 771 + 256 * c.val := by
      rw [hi2, hi1v]; simp; ring
    step with weigh_spec i2 at' (by omega) as ⟨i3, hi3⟩
    have hi3b : i3.val ≤ 256 * 66051 := by rw [hi3]; split <;> omega
    step as ⟨s2, hs2⟩
    step as ⟨a2, ha2⟩
    have hwt : wt (wsR s) true % 65535 = i2.val % 65535 := by
      simp [wsR, hm, wt, hi2v]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hs2]; exact sumAt_step ⟨hs, ha, hb⟩ hwt hi3
    · rw [ha2]; simp [wsR, hm]; omega
    · rw [hs2]; omega

theorem sum_ts_spec (s : segment.Summary) (P : List U8) (sum : U64) (at' : Usize)
    (h : SumAt P sum at' 67108864) (hP : P.length ≤ 7) :
    (match s.timestamps with
      | none => ok (sum, at')
      | some stamps => do
        let i ← lift (UScalar.cast .U64 stamps.value)
        let i1 ← segment.TIMESTAMPS_HEAD + i
        let i2 ← lift (UScalar.cast .U64 stamps.echo)
        let i3 ← i1 + i2
        let i4 ← segment.weigh i3 at'
        let sum3 ← sum + i4
        let at3 ← at' + 10#usize
        ok (sum3, at3)) ⦃ p => SumAt (P ++ tsR s) p.1 p.2 8796093022208 ⦄ := by
  obtain ⟨hs, ha, hb⟩ := h
  cases hm : s.timestamps with
  | none => simp [SumAt, tsR, hm, hs, ha]; omega
  | some t =>
    simp only [segment.TIMESTAMPS_HEAD_eq]
    have hv : t.value.val < 4294967296 := by scalar_tac
    have he : t.echo.val < 4294967296 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = t.value.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = t.echo.val := by rw [hi2]; simp
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = 2058 + t.value.val + t.echo.val := by
      rw [hi3, hi1, hiv, hi2v]
    step with weigh_spec i3 at' (by omega) as ⟨i4, hi4⟩
    have hi4b : i4.val ≤ 256 * 8589936648 := by rw [hi4]; split <;> omega
    step as ⟨s3, hs3⟩
    step as ⟨a3, ha3⟩
    have hwt : wt (tsR s) true % 65535 = i3.val % 65535 := by
      have h1 := wt_be 2 t.value.val
      have h2 := wt_be 2 t.echo.val
      simp only [show 2 * 2 = 4 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt he] at h1 h2
      have hsplit : wt (Wire.beBytes 4 t.value.val ++ Wire.beBytes 4 t.echo.val) true =
          wt (Wire.beBytes 4 t.value.val) true + wt (Wire.beBytes 4 t.echo.val) true :=
        wt_even _ _ (by simp [Wire.beBytes])
      simp only [tsR, hm, List.cons_append, List.nil_append]
      simp only [wt, hsplit]
      simp
      rw [hi3v]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hs3]; exact sumAt_step ⟨hs, ha, hb⟩ hwt hi4
    · rw [ha3]; simp [tsR, hm, Wire.beBytes]; omega
    · rw [hs3]; omega

/-- The sum of the edges of SACK blocks. -/
def blkSum : List segment.SackBlock → Nat
  | [] => 0
  | b :: r => b.left.val + b.right.val + blkSum r

theorem wt_blocks : ∀ bs : List segment.SackBlock, wt (blocksR bs) true % 65535 = blkSum bs % 65535
  | [] => by simp [blocksR, blkSum, wt]
  | b :: r => by
    have ih := wt_blocks r
    have hl : b.left.val < 4294967296 := by scalar_tac
    have hr : b.right.val < 4294967296 := by scalar_tac
    have h1 := wt_be 2 b.left.val
    have h2 := wt_be 2 b.right.val
    simp only [show 2 * 2 = 4 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at h1 h2
    simp only [blocksR, blkSum]
    rw [List.append_assoc, wt_even _ _ (by simp [Wire.beBytes]), wt_even _ _ (by simp [Wire.beBytes])]
    omega

theorem blkSum_le : ∀ bs : List segment.SackBlock, blkSum bs ≤ 8589934590 * bs.length
  | [] => by simp [blkSum]
  | b :: r => by
    have := blkSum_le r
    have hl : b.left.val < 4294967296 := by scalar_tac
    have hr : b.right.val < 4294967296 := by scalar_tac
    simp only [blkSum, List.length_cons]
    omega

theorem sack_sum_loop_spec (s : segment.Summary) (count : Usize) (hc : count.val ≤ 4) :
    ∀ k (block : Usize) (acc : U64), block.val + k = count.val →
      acc.val + 8589934590 * k < 1099511627776 →
      segment.sack_sum_loop s count acc block ⦃ v =>
        v.val = acc.val + blkSum ((s.sack.val.drop block.val).take k) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro block acc hb ha
    rw [segment.sack_sum_loop]
    have : ¬ block < count := by scalar_tac
    simp [this, blkSum]
  | succ k ih =>
    intro block acc hb ha
    rw [segment.sack_sum_loop]
    have : block < count := by scalar_tac
    simp only [this, ↓reduceIte]
    have hbl : block.val < s.sack.val.length := by simp; omega
    step as ⟨sb, hsb⟩
    have hl : sb.left.val < 4294967296 := by scalar_tac
    have hr : sb.right.val < 4294967296 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = sb.left.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = sb.right.val := by rw [hi1]; simp
    step as ⟨i2, hi2⟩
    step as ⟨s1, hs1⟩
    step as ⟨b1, hb1⟩
    have hrest : blkSum ((s.sack.val.drop b1.val).take k) ≤ 8589934590 * 4 := by
      have := blkSum_le ((s.sack.val.drop b1.val).take k)
      have : ((s.sack.val.drop b1.val).take k).length ≤ 4 := by simp
      nlinarith
    step with ih b1 s1 (by omega) (by rw [hs1, hi2, hiv, hi1v]; omega) as ⟨v, hv⟩
    rw [hv, hs1, hi2, hiv, hi1v, hb1, List.drop_eq_getElem_cons hbl, List.take_succ_cons, blkSum, hsb]
    omega

theorem sack_sum_spec (s : segment.Summary) (count : Usize) (hc0 : 0 < count.val) (hc : count.val ≤ 4)
    (hcs : count.val = s.sack_len.val) :
    segment.sack_sum s count ⦃ v => v.val % 65535 = wt (sackR s) true % 65535 ∧ v.val < 68719476736 ⦄ := by
  unfold segment.sack_sum
  simp only [segment.SACK_HEAD]
  step as ⟨i1, hi1⟩
  step as ⟨i, hi⟩
  have hiv : i.val = count.val := by rw [hi]; simp
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = 1282 + 8 * count.val := by
    rw [hi4, hi1, hi3, hiv]
  step with sack_sum_loop_spec s count hc count.val 0#usize i4 (by simp) (by rw [hi4v]; omega) as ⟨v, hv⟩
  have hbound := blkSum_le ((s.sack.val.drop 0).take count.val)
  have hlen : ((s.sack.val.drop 0).take count.val).length ≤ 4 := by simp
  refine ⟨?_, by rw [hv]; nlinarith⟩
  have hsr : sackR s = [5#u8, Wire.byte (2 + 8 * s.sack_len.val)] ++ blocksR (s.sack.val.take s.sack_len.val) := by
    simp [sackR, show 0 < s.sack_len.val by omega]
  have hw := wt_blocks (s.sack.val.take s.sack_len.val)
  rw [List.drop_zero] at hv
  rw [hsr, hv, hi4v, ← hcs]
  rw [← hcs] at hw
  simp only [List.cons_append, List.nil_append, wt, Wire.byte_val]
  rw [Nat.mod_eq_of_lt (show 2 + 8 * count.val < 256 by omega)]
  simp
  omega

theorem sum_sack_spec (s : segment.Summary) (hs : s.sack_len.val ≤ 4) (P : List U8) (sum : U64) (at' : Usize)
    (h : SumAt P sum at' 17592186044416) (hP : P.length ≤ 19) :
    (if s.sack_len > 0#u8 then do
        let count ← lift (UScalar.cast .Usize s.sack_len)
        let i ← segment.sack_sum s count
        let i1 ← segment.weigh i at'
        let sum4 ← sum + i1
        let i2 ← 8#usize * count
        let i3 ← 2#usize + i2
        let at4 ← at' + i3
        ok (sum4, at4)
      else ok (sum, at')) ⦃ p => SumAt (P ++ sackR s) p.1 p.2 70368744177664 ⦄ := by
  obtain ⟨hs0, ha0, hb0⟩ := h
  by_cases h0 : 0 < s.sack_len.val
  · have : s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte, lift, bind_ok]
    have hcv : (UScalar.cast UScalarTy.Usize s.sack_len).val = s.sack_len.val := by simp
    have hsum := sack_sum_spec s (UScalar.cast UScalarTy.Usize s.sack_len) (by omega) (by omega) hcv
    step with hsum as ⟨v, hv1, hv2⟩
    step with weigh_spec v at' (by omega) as ⟨i1, hi1⟩
    have hi1b : i1.val ≤ 256 * 68719476736 := by rw [hi1]; split <;> omega
    step as ⟨s4, hs4⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hat : at'.val ≤ 39 := by omega
    step as ⟨a4, ha4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hs4]; exact sumAt_step ⟨hs0, ha0, hb0⟩ hv1.symm hi1
    · rw [ha4, hi3, hi2, ha0]
      simp [sackR, h0, hcv]
      omega
    · rw [hs4]; omega
  · have : ¬ s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have hsr : sackR s = [] := by simp [sackR, h0]
    simp only [hsr, List.append_nil]
    exact ⟨hs0, ha0, by omega⟩

/-- What `options_sum` gives: where the options end, and a sum equal,
modulo 65535, to the sum of their words. -/
theorem options_sum_spec (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    segment.options_sum s ⦃ p =>
      p.1.val % 65535 = wt (optBytesR s) true % 65535 ∧ p.2.val = 20 + (optBytesR s).length ∧
        p.1.val < 70368744177664 ⦄ := by
  unfold segment.options_sum
  have hml : (mssR s).length ≤ 4 := by unfold mssR; split <;> simp [Wire.beBytes]
  have hwl : (wsR s).length ≤ 3 := by unfold wsR; split <;> simp
  have htl : (tsR s).length ≤ 10 := by unfold tsR; split <;> simp [Wire.beBytes]
  have hpl : (spR s).length ≤ 2 := by unfold spR; split <;> simp
  apply WP.spec_bind (sum_mss_spec s)
  rintro ⟨sum, at1⟩ h1
  simp only at h1 ⊢
  apply WP.spec_bind (sum_ws_spec s _ sum at1 h1 hml)
  rintro ⟨sum1, at2⟩ h2
  simp only at h2 ⊢
  apply WP.spec_bind (sum_ts_spec s _ sum1 at2 h2 (by simp; omega))
  rintro ⟨sum2, at3⟩ h3
  simp only at h3 ⊢
  obtain ⟨hs3, ha3, hb3⟩ := h3
  have ha3' : at3.val ≤ 37 := by rw [ha3]; simp; omega
  cases hp : s.sack_permitted with
  | No =>
    have hsr : spR s = [] := by simp [spR, hp]
    have h4 : SumAt (mssR s ++ wsR s ++ tsR s ++ spR s) sum2 at3 17592186044416 :=
      ⟨by rw [hsr, List.append_nil]; exact hs3, by rw [hsr, List.append_nil]; exact ha3, by omega⟩
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact sum_sack_spec s hs _ sum2 at3 h4 (by simp; omega)
  | Yes =>
    simp only [bind_ok, ↓reduceIte]
    step with weigh_spec segment.SACK_PERMITTED_HEAD at3 (by simp [segment.SACK_PERMITTED_HEAD]) as ⟨w, hw⟩
    have hwb : w.val ≤ 256 * 1026 := by
      rw [hw]; split <;> simp [segment.SACK_PERMITTED_HEAD]
    step as ⟨s4, hs4⟩
    step as ⟨a4, ha4⟩
    have hwt : wt (spR s) true % 65535 = (segment.SACK_PERMITTED_HEAD).val % 65535 := by
      simp [spR, hp, wt, segment.SACK_PERMITTED_HEAD]
    have h4 : SumAt (mssR s ++ wsR s ++ tsR s ++ spR s) s4 a4 17592186044416 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hs4]; exact sumAt_step ⟨hs3, ha3, hb3⟩ hwt hw
      · rw [ha4, ha3]; simp [spR, hp]; omega
      · rw [hs4]; omega
    exact sum_sack_spec s hs _ s4 a4 h4 (by simp; omega)

/-- The octets `begin` writes into a header of `length` octets. -/
def hdrR (o : segment.Outgoing) (extra : List U8) (length : Nat) : List U8 :=
  fixedHeader o length ++ optBytesR o.options ++ extra ++
    List.replicate (length - 20 - (optBytesR o.options).length - extra.length) 0#u8

/-- The words of the header `put_header` writes: the fixed header's, the
options', and those of `extra` weighed by where it starts; the padding
adds nothing. -/
theorem words16_hdrR (net : segment.Network) (o : segment.Outgoing) (extra : List U8) (len hl : Nat) :
    (Wire.words16 (pseudoBytes net len ++ hdrR o extra hl)).sum =
      (Wire.words16 (pseudoBytes net len)).sum + (Wire.words16 (fixedHeader o hl)).sum +
        (wt (optBytesR o.options) true + wt extra ((optBytesR o.options).length % 2 = 0)) := by
  unfold hdrR
  rw [Wire.words16_sum_append _ _ (pseudoBytes_even _ _), List.append_assoc, List.append_assoc,
    Wire.words16_sum_append _ _ (by simp), words16_wt (optBytesR o.options ++ _),
    wt_append, wt_append, wt_zeros]
  by_cases hp : (optBytesR o.options).length % 2 = 0 <;> simp [hp] <;> omega

/-- The end of `header_sum`: the pseudo-header, the fixed header, the
options and `extra` added, then folded. -/
theorem header_total_spec (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (hl payload : Usize)
    (ov rest : U64) (ho1 : ov.val % 65535 = wt (optBytesR o.options) true % 65535)
    (ho3 : ov.val < 70368744177664)
    (hr1 : rest.val % 65535 = wt extra.val ((optBytesR o.options).length % 2 = 0) % 65535)
    (hr2 : rest.val < 16777216) (hfit : 20 + (optBytesR o.options).length + extra.length ≤ hl.val)
    (h4 : hl.val % 4 = 0) (h64 : hl.val < 64)
    (hmax : hl.val + payload.val ≤ TcpProtoSpec.maxSegmentLen (netOf net)) :
    (do
      let i ← hl + payload
      let i1 ← segment.pseudo_sum net i
      let i2 ← segment.fixed_sum o hl
      let i3 ← i1 + i2
      let i4 ← i3 + ov
      let i5 ← i4 + rest
      fictionet_codec.checksum.Internet.of_total i5) ⦃ t =>
        Holds t (pseudoBytes net (hl.val + payload.val) ++ hdrR o extra.val hl.val) ⦄ := by
  have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
    cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
  have hxl : extra.val.length = extra.length := rfl
  step as ⟨i, hi⟩
  have hiv : i.val = hl.val + payload.val := by simp [hi]
  step with pseudo_sum_spec net i (by omega) as ⟨p, hp1, hp2, hp3, hp4⟩
  step with fixed_sum_spec o hl h64 as ⟨f, hf1, hf2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  rw [hiv] at hp1 hp3
  have hW := words16_hdrR net o extra.val (hl.val + payload.val) hl.val
  apply holds_of_total
  · rw [List.length_append]
    have := pseudoBytes_even net (hl.val + payload.val)
    simp [hdrR]
    omega
  · apply foldCarries_congr
    · rw [hW, hi5, hi4, hi3]
      omega
    · rw [hW]
      omega

/-- `header_sum` holds the pseudo-header and every octet of the header
`put_header` writes, summed from the numbers they hold. -/
theorem header_sum_spec (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (hl payload : Usize)
    (hs : o.options.sack_len.val ≤ 4) (hfit : 20 + (optBytesR o.options).length + extra.length ≤ hl.val)
    (h4 : hl.val % 4 = 0) (h64 : hl.val < 64) (hmax : hl.val + payload.val ≤ TcpProtoSpec.maxSegmentLen (netOf net)) :
    segment.header_sum net o extra hl payload ⦃ t =>
      Holds t (pseudoBytes net (hl.val + payload.val) ++ hdrR o extra.val hl.val) ⦄ := by
  have hxl : extra.val.length = extra.length := rfl
  unfold segment.header_sum
  step with options_sum_spec o.options hs as ⟨ov, e, ho1, ho2, ho3⟩
  by_cases he : extra.length = 0
  · have hev : extra.val = [] := List.eq_nil_of_length_eq_zero (by rw [hxl]; exact he)
    simp only [core.slice.Slice.is_empty, he, decide_true, bind_ok, ↓reduceIte]
    exact header_total_spec net o extra hl payload ov 0#u64 ho1 ho3 (by simp [hev, wt]) (by simp) hfit h4 h64 hmax
  · simp only [core.slice.Slice.is_empty, he, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
    step with internet_spec extra as ⟨c, hc⟩
    have hnot : (~~~c).val = 65535 - c.val := by
      show (~~~c.bv).toNat = _
      rw [BitVec.toNat_not]; rfl
    have hos1 := Wire.foldCarries_lt (Wire.words16 extra.val).sum
    have hic : Wire.internetChecksum extra.val = 65535 - Wire.foldCarries (Wire.words16 extra.val).sum := rfl
    have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
    have hiv : (core.convert.num.FromU64U16.from (~~~c)).val = Wire.foldCarries (Wire.words16 extra.val).sum := by
      rw [hfrom, hnot, hc, hic]; omega
    simp only [lift, bind_ok]
    step with weigh_spec (core.convert.num.FromU64U16.from (~~~c)) e (by rw [hiv]; omega) as ⟨w, hw⟩
    apply header_total_spec net o extra hl payload ov w ho1 ho3 ?_ ?_ hfit h4 h64 hmax
    · have hm := foldCarries_mod65535 (Wire.words16 extra.val).sum
      rw [words16_wt] at hm
      rw [hw, hiv]
      by_cases hp : (optBytesR o.options).length % 2 = 0
      · have : e.val % 2 = 0 := by omega
        simp only [this, ↓reduceIte, hp, decide_true]
        rw [words16_wt]
        omega
      · have : ¬ e.val % 2 = 0 := by omega
        simp only [this, ↓reduceIte, hp, decide_false]
        have := (wt_swap extra.val).1
        rw [words16_wt]
        omega
    · rw [hw, hiv]; split <;> omega

/-! ## The segment as the spec encodes it -/

/-- The options a summary sends, in the order `put_options` writes them. -/
def optsOf (s : segment.Summary) : List TcpProtoSpec.TcpOption :=
  (match s.mss with | some m => [.mss (UInt16.ofNat m.val)] | none => []) ++
  (match s.window_scale with | some c => [.windowScale (UInt8.ofNat c.val)] | none => []) ++
  (match s.timestamps with
    | some t => [.timestamps (UInt32.ofNat t.value.val) (UInt32.ofNat t.echo.val)] | none => []) ++
  (match s.sack_permitted with | .Yes => [.sackPermitted] | .No => []) ++
  (if 0 < s.sack_len.val then [.sack ((s.sack.val.take s.sack_len.val).map blk)] else [])

theorem tb_append (a b : List U8) : tb (a ++ b) = tb a ++ tb b := by simp [tb]

theorem tb_be2 (n : Nat) : tb (Wire.beBytes 2 n) = [UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  rw [beBytes_tb]; simp [TcpProtoSpec.beBytes, List.range_succ]

theorem tb_be4 (n : Nat) : tb (Wire.beBytes 4 n) =
    [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  rw [beBytes_tb]; simp [TcpProtoSpec.beBytes, List.range_succ]

theorem u16_toNat (v : U16) : (UInt16.ofNat v.val).toNat = v.val := by
  have := v.hBounds; simp

theorem u32_toNat (v : U32) : (UInt32.ofNat v.val).toNat = v.val := by
  have := v.hBounds; simp

theorem blocksR_tb (bs : List segment.SackBlock) :
    tb (blocksR bs) = TcpProtoSpec.WireRoundTrip.sackBytes (bs.map blk) := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    simp only [blocksR, List.map_cons, TcpProtoSpec.WireRoundTrip.sackBytes, tb_append, ih, tb_be4,
      TcpProtoSpec.WireRoundTrip.be4, blk, u32_toNat]

theorem optBytes_tb (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    tb (optBytesR s) = TcpProtoSpec.WireRoundTrip.optionBytes (optsOf s) := by
  unfold optBytesR optsOf TcpProtoSpec.WireRoundTrip.optionBytes
  simp only [List.flatMap_append, tb_append]
  congr 1
  congr 1
  congr 1
  congr 1
  · cases h : s.mss <;> simp [mssR, h, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.kindMss, tb]
    exact tb_be2 _
  · cases h : s.window_scale <;> simp [wsR, h, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.kindWindowScale, tb]
  · cases h : s.timestamps <;> simp [tsR, h, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.WireRoundTrip.be4, TcpProtoSpec.kindTimestamps, tb]
    have h1 := tb_be4 (s.timestamps.get (by simp [h])).value.val
    have h2 := tb_be4 (s.timestamps.get (by simp [h])).echo.val
    simp only [tb, h, Option.get_some] at h1 h2
    rw [h1, h2]; rfl
  · cases h : s.sack_permitted <;> simp [spR, h, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.kindSackPermitted, tb]
  · unfold sackR
    split
    · simp only [tb_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        TcpProtoSpec.WireRoundTrip.encodeOption, blocksR_tb, List.length_map]
      have : (s.sack.val.take s.sack_len.val).length = s.sack_len.val := by simp; omega
      rw [this]
      simp only [tb, List.map_cons, List.map_nil, List.cons_append, List.nil_append, TcpProtoSpec.kindSack]
      congr 2
      apply UInt8.toNat.inj
      simp [Wire.byte_val, UInt8.toNat_ofNat]
    · simp [tb]

theorem flags_roundtrip : ∀ b : Nat, b < 256 →
    TcpProtoSpec.WireRoundTrip.flagsByte (TcpProtoSpec.Flags.ofNat b) = b := by
  intro b hb
  simp only [TcpProtoSpec.WireRoundTrip.flagsByte, TcpProtoSpec.Flags.ofNat]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.pow_zero, Nat.div_one, decide_eq_true_eq]
  have hc : ∀ (c m : Nat), c % 2 = c % 2 → (if c % 2 = 1 then m else 0) = c % 2 * m := by
    intro c m _
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
  rw [hc _ 128 rfl, hc _ 64 rfl, hc _ 32 rfl, hc _ 16 rfl, hc _ 8 rfl, hc _ 4 rfl, hc _ 2 rfl, hc _ 1 rfl]
  omega

/-- The spec's checksum of octets whose checksum field is zero is the
Internet checksum of the pseudo-header and the octets. -/
theorem computed_eq (net : segment.Network) (X : List U8) (h18 : 18 ≤ X.length)
    (h16 : X[16]! = 0#u8) (h17 : X[17]! = 0#u8) :
    TcpProtoSpec.computedChecksum (netOf net) (tb X) = Wire.internetChecksum (pseudoBytes net X.length ++ X) := by
  unfold TcpProtoSpec.computedChecksum TcpProtoSpec.onesComplement Wire.internetChecksum
  rw [zeroField_tb _ h18, tb_length, ← pseudoBytes_tb, ← tb_append, onesSum_tb]
  congr 1
  unfold Wire.onesSum
  rw [words16_zero_field _ _ (pseudoBytes_even _ _) h18]
  have hX : X = X.take 16 ++ [0#u8, 0#u8] ++ X.drop 18 := by
    have hd : X.drop 16 = X[16]! :: X[17]! :: X.drop 18 := by
      rw [drop_cons_bang _ 16 (by omega), drop_cons_bang _ 17 (by omega)]
    rw [h16, h17] at hd
    conv => lhs; rw [← List.take_append_drop 16 X, hd]
    simp
  have key : (Wire.words16 (pseudoBytes net X.length ++ X)).sum =
      (Wire.words16 (pseudoBytes net X.length ++ X.take 16 ++ X.drop 18)).sum := by
    have := words16_zero_field (pseudoBytes net X.length) X (pseudoBytes_even _ _) h18
    rw [← hX] at this
    exact this
  rw [key]

/-- The header the segment carries before framing. -/
def hdr0 (o : segment.Outgoing) : TcpProtoSpec.Header :=
  { srcPort := UInt16.ofNat o.source_port.val, dstPort := UInt16.ofNat o.destination_port.val,
    seq := UInt32.ofNat o.sequence.val, ack := UInt32.ofNat o.acknowledgment.val,
    dataOffset := 0, reserved := 0, flags := TcpProtoSpec.Flags.ofNat o.flags.val,
    window := UInt16.ofNat o.window.val, checksum := 0, urgent := UInt16.ofNat o.urgent.val }

theorem headerBytes_fixedHeader (o : segment.Outgoing) (hl : Nat) (h : hl < 64) (c : UInt16) :
    TcpProtoSpec.WireRoundTrip.headerBytes { hdr0 o with dataOffset := hl / 4, reserved := 0, checksum := c } =
      (tb (fixedHeader o hl)).take 16 ++ [UInt8.ofNat (c.toNat / 256), UInt8.ofNat c.toNat] ++ (tb (fixedHeader o hl)).drop 18 := by
  simp only [TcpProtoSpec.WireRoundTrip.headerBytes, hdr0, fixedHeader, tb_append, tb_be2, tb_be4, u16_toNat, u32_toNat,
    flags_roundtrip _ (u8_lt o.flags)]
  simp only [tb, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  have hb : UInt8.ofNat (Wire.byte (hl / 4 * 16)).val = UInt8.ofNat (hl / 4 * 16 + 0) := by
    rw [Wire.byte_val, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [hb]

/-- The segment a sender gives `encode_with`: its fields, the summary's
options and then the options `xs` of `extra`, and the payload. -/
def segOf (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption) (payload : List U8) :
    TcpProtoSpec.Segment :=
  { header := hdr0 o, options := optsOf o.options ++ xs, data := tb payload }

theorem area_eq (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption) (extra : List U8)
    (hx : tb extra = TcpProtoSpec.WireRoundTrip.optionBytes xs) (hs : o.options.sack_len.val ≤ 4) :
    TcpProtoSpec.WireRoundTrip.optionAreaOf (optsOf o.options ++ xs) =
      tb (optBytesR o.options ++ extra ++
        List.replicate ((4 - ((optBytesR o.options).length + extra.length) % 4) % 4) 0#u8) := by
  unfold TcpProtoSpec.WireRoundTrip.optionAreaOf
  have hob : TcpProtoSpec.WireRoundTrip.optionBytes (optsOf o.options ++ xs) = tb (optBytesR o.options ++ extra) := by
    rw [tb_append, optBytes_tb _ hs, hx]
    simp [TcpProtoSpec.WireRoundTrip.optionBytes, List.flatMap_append]
  rw [hob, tb_append (optBytesR o.options ++ extra)]
  simp [tb]

theorem encode_eq (net : segment.Network) (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption)
    (extra payload : List U8) (hx : tb extra = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hs : o.options.sack_len.val ≤ 4) (hL : (optBytesR o.options).length + extra.length ≤ 40) (hl : Nat)
    (hhl : hl = 20 + ((optBytesR o.options).length + extra.length + 3) / 4 * 4) :
    tb (wr (fixedHeader o hl ++ optBytesR o.options ++ extra ++
        List.replicate (hl - 20 - (optBytesR o.options).length - extra.length) 0#u8) 16
        (Wire.beBytes 2 (Wire.internetChecksum (pseudoBytes net (hl + payload.length) ++
          (fixedHeader o hl ++ optBytesR o.options ++ extra ++
            List.replicate (hl - 20 - (optBytesR o.options).length - extra.length) 0#u8) ++ payload))) ++
      payload) = TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs payload) := by
  have hpad : hl - 20 - (optBytesR o.options).length - extra.length =
      (4 - ((optBytesR o.options).length + extra.length) % 4) % 4 := by omega
  rw [hpad]
  generalize hR : fixedHeader o hl ++ optBytesR o.options ++ extra ++
    List.replicate ((4 - ((optBytesR o.options).length + extra.length) % 4) % 4) 0#u8 = R
  have hRl : R.length = hl := by rw [← hR]; simp; omega
  have harea := area_eq o xs extra hx hs
  have hal : (TcpProtoSpec.WireRoundTrip.optionAreaOf (optsOf o.options ++ xs)).length = hl - 20 := by
    rw [harea, tb_length]; simp; omega
  have hframe : ∀ c, TcpProtoSpec.WireRoundTrip.frame (segOf o xs payload) c =
      { hdr0 o with dataOffset := hl / 4, reserved := 0, checksum := c } := by
    intro c
    simp only [TcpProtoSpec.WireRoundTrip.frame, segOf, hal]
    congr 1
    omega
  have h0 : TcpProtoSpec.WireRoundTrip.headerBytes (TcpProtoSpec.WireRoundTrip.frame (segOf o xs payload) 0) =
      tb (fixedHeader o hl) := by
    rw [hframe, headerBytes_fixedHeader _ _ (by omega)]
    simp [fixedHeader, tb, Wire.beBytes]
  have hraw : TcpProtoSpec.WireRoundTrip.raw (segOf o xs payload) = tb (R ++ payload) := by
    unfold TcpProtoSpec.WireRoundTrip.raw
    rw [h0, ← hR]
    simp only [segOf, harea, tb_append, List.append_assoc]
  have hcs : (TcpProtoSpec.WireRoundTrip.checksumOf (netOf net) (segOf o xs payload)).toNat =
      Wire.internetChecksum (pseudoBytes net (hl + payload.length) ++ R ++ payload) := by
    unfold TcpProtoSpec.WireRoundTrip.checksumOf
    have h16 : (R ++ payload)[16]! = 0#u8 := by
      rw [← hR]; simp [fixedHeader, Wire.beBytes]
    have h17 : (R ++ payload)[17]! = 0#u8 := by
      rw [← hR]; simp [fixedHeader, Wire.beBytes]
    rw [hraw, computed_eq net _ (by simp; omega) h16 h17]
    rw [UInt16.toNat_ofNat_of_lt' (by unfold Wire.internetChecksum; simp [UInt16.size]; omega)]
    simp [hRl, List.append_assoc]
  unfold TcpProtoSpec.WireRoundTrip.encode
  rw [hframe, headerBytes_fixedHeader _ _ (by omega), hcs]
  generalize Wire.internetChecksum (pseudoBytes net (hl + payload.length) ++ R ++ payload) = X
  simp only [segOf]
  rw [harea, ← tb_be2]
  have hbl : (Wire.beBytes 2 X).length = 2 := by simp [Wire.beBytes]
  have h20l := fixedHeader_length o hl
  unfold wr
  rw [hbl, ← hR, List.append_assoc (fixedHeader o hl), List.append_assoc (fixedHeader o hl),
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [tb_append, tb_take, tb_drop, List.append_assoc]

theorem take_wr_append (R Z B : List U8) (h : 16 + B.length ≤ R.length) :
    (wr (R ++ Z) 16 B).take R.length = wr R 16 B := by
  unfold wr
  have e1 : List.take 16 (R ++ Z) = List.take 16 R := List.take_append_of_le_length (by omega)
  have e2 : List.drop (16 + B.length) (R ++ Z) = List.drop (16 + B.length) R ++ Z :=
    List.drop_append_of_le_length (by omega)
  rw [e1, e2]
  simp only [← List.append_assoc]
  exact List.take_left' (by simp; omega)

theorem encode_with_spec (net : segment.Network) (o : segment.Outgoing) (extra payload : Slice U8)
    (xs : List TcpProtoSpec.TcpOption) (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs) :
    segment.encode_with net o extra payload ⦃ r => match r with
      | some h => HlOut net o extra.length payload.length (some (UScalar.cast UScalarTy.Usize h.len)) ∧
          tb (h.bytes.val.take h.len.val ++ payload.val) =
            TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs payload.val)
      | none => HlOut net o extra.length payload.length none ⦄ := by
  unfold segment.encode_with
  step with header_len_spec net o (Slice.len extra) (Slice.len payload) as ⟨r, hr⟩
  cases r with
  | none => simpa using hr
  | some hl =>
    simp only
    obtain ⟨hs, hL, hhl, hmax⟩ := hr
    simp only [Slice.len_val] at hL hhl hmax
    have hxl : extra.val.length = extra.length := rfl
    have hpl : payload.val.length = payload.length := rfl
    have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    step as ⟨sl, back, hsl, hback⟩
    have hsll : sl.length = 60 := by
      show sl.val.length = 60
      rw [hsl, Array.repeat_val]; simp
    step with put_header_spec sl o extra hl hs (by omega) (by omega) (by omega) (by omega) as ⟨s1, hs1⟩
    generalize hR : fixedHeader o hl.val ++ optBytesR o.options ++ extra.val ++
      List.replicate (hl.val - 20 - (optBytesR o.options).length - extra.length) 0#u8 = R at hs1
    have hRl : R.length = hl.val := by rw [← hR]; simp; omega
    have hs1l : s1.val.length = 60 := by
      have : sl.val.length = 60 := hsll
      rw [hs1, wr_length _ _ _ (by rw [hRl]; omega)]
      exact this
    have hback : ∀ t : Slice U8, t.val.length = 60 → (back t).val = t.val := by
      intro t ht; rw [hback]; exact Array.from_slice_val _ _ (by simp [ht])
    step with header_sum_spec net o extra hl (Slice.len payload) hs (by omega) (by omega) (by omega)
      (by simp; omega) as ⟨t1, ht1⟩
    step with run_spec as ⟨n3, t3, hn3, ht3⟩
    have hh3 := holds_foldl payload.val _ _ ht1
    rw [← ht3] at hh3
    step as ⟨s3, back1, hs3, hback1⟩
    step with value_holds _ _ hh3 as ⟨c, hc⟩
    have hs3l : s3.length = 60 := by
      show s3.val.length = 60
      rw [hs3, hback s1 hs1l]; exact hs1l
    step with put16_spec s3 16#usize c (by rw [hs3l]; simp) as ⟨s4, hs4⟩
    step as ⟨i5, hi5⟩
    have hi5v : i5.val = hl.val := by rw [hi5]; simp [UScalar.cast_val_eq]; omega
    have hs3v : s3.val.length = 60 := hs3l
    have hs4l : s4.val.length = 60 := by rw [hs4, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]; exact hs3l
    have hb1 : (back1 s4).val = s4.val := by rw [hback1]; exact Array.from_slice_val _ _ (by simp [hs4l])
    refine ⟨⟨hs, hL, by simp [hi5v]; omega, by simp [hi5v]; omega⟩, ?_⟩
    rw [hi5v, hb1, hs4, hs3, hback s1 hs1l, hs1]
    have hwr : (wr (wr sl.val 0 R) 16 (Wire.beBytes 2 c.val)).take hl.val = wr R 16 (Wire.beBytes 2 c.val) := by
      have e0 : wr sl.val 0 R = R ++ sl.val.drop R.length := by simp [wr]
      rw [e0, ← hRl, take_wr_append _ _ _ (by simp [Wire.beBytes]; omega)]
    have hpl' : (Slice.len payload).val = payload.val.length := by simp
    rw [hwr, hc, hpl', ← hR]
    unfold hdrR
    exact encode_eq net o xs extra.val payload.val hx hs (by rw [hxl]; omega) hl.val (by rw [hxl]; omega)

theorem wr_append_left (R Z B : List U8) (h : 16 + B.length ≤ R.length) :
    wr (R ++ Z) 16 B = wr R 16 B ++ Z := by
  unfold wr
  have e1 : List.take 16 (R ++ Z) = List.take 16 R := List.take_append_of_le_length (by omega)
  have e2 : List.drop (16 + B.length) (R ++ Z) = List.drop (16 + B.length) R ++ Z :=
    List.drop_append_of_le_length (by omega)
  rw [e1, e2]
  simp

theorem hl_some_unique {net : segment.Network} {o : segment.Outgoing} {e p : Nat} {a b : Usize}
    (ha : HlOut net o e p (some a)) (hb : HlOut net o e p (some b)) : a.val = b.val := by
  simp only [HlOut] at ha hb; omega

theorem hl_none_some {net : segment.Network} {o : segment.Outgoing} {e p : Nat} {a : Usize}
    (hn : HlOut net o e p none) (ha : HlOut net o e p (some a)) : False := by
  simp only [HlOut] at hn ha; omega

theorem setSlice_zero (l s : List U8) (h : s.length ≤ l.length) : l.setSlice! 0 s = s ++ l.drop s.length := by
  simp [List.setSlice!, Nat.min_eq_left h]

theorem begin_spec (net : segment.Network) (o : segment.Outgoing) (extra header : Slice U8) (payload : Usize) :
    segment.begin net o extra header payload ⦃ p => match p.1 with
      | none => p.2 = header ∧ ¬ HlOut net o extra.length payload.val (some (Slice.len header))
      | some sum => HlOut net o extra.length payload.val (some (Slice.len header)) ∧
          p.2.val = hdrR o extra.val header.length ∧
          Holds sum (pseudoBytes net (header.length + payload.val) ++ p.2.val) ⦄ := by
  have hxl : extra.val.length = extra.length := rfl
  have hhv : header.val.length = header.length := rfl
  unfold segment.begin
  step with header_len_spec net o (Slice.len extra) payload as ⟨r, hr⟩
  simp only [Slice.len_val] at hr
  cases r with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨trivial, fun h => hl_none_some hr h⟩
  | some n =>
    simp only
    by_cases hn : n.val = header.length
    · have hne : (n != Slice.len header) = false := by
        simp; apply UScalar.eq_of_val_eq; simp [hn]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hr' := hr
      obtain ⟨hs, hL, hhl, hmax⟩ := hr
      have hfit : 20 + (optBytesR o.options).length + extra.length ≤ (Slice.len header).val := by
        simp only [Slice.len_val]; omega
      have hlb : (Slice.len header).val ≤ header.length := by simp
      step with put_header_spec header o extra (Slice.len header) hs hfit (by simp only [Slice.len_val]; omega)
        (by simp only [Slice.len_val]; omega) hlb as ⟨h1, hh1⟩
      have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
        cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
      have hlv : (Slice.len header).val = header.length := by simp
      have hR : h1.val = hdrR o extra.val header.length := by
        rw [hh1]; simp only [Slice.len_val]
        have hRl : (hdrR o extra.val header.length).length = header.length := by
          simp [hdrR]; omega
        unfold hdrR at hRl ⊢
        simp only [wr, List.take_zero, List.nil_append, hRl]
        rw [List.drop_of_length_le (by omega), List.append_nil]
      have hh1l : h1.length = header.length := by
        show h1.val.length = header.val.length
        rw [hR]; simp [hdrR]; omega
      step with header_sum_spec net o extra (Slice.len header) payload hs hfit (by rw [hlv]; omega)
        (by rw [hlv]; omega) (by rw [hlv]; omega) as ⟨t, ht⟩
      have hnv : n = Slice.len header := UScalar.eq_of_val_eq (by simp [hn])
      refine ⟨hnv ▸ hr', hR, ?_⟩
      rw [hlv] at ht
      rw [hR]
      exact ht
    · have hne : (n != Slice.len header) = true := by
        simp; intro e; apply hn; rw [e]
      simp only [hne, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, fun h => hn (by have := hl_some_unique hr h; simpa using this)⟩

theorem write_spec (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (length : Usize)
    (octets : Slice U8) (xs : List TcpProtoSpec.TcpOption)
    (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs) :
    segment.write net o extra length octets ⦃ r =>
      match r.1 with
      | true => HlOut net o extra.length (octets.length - length.val) (some length) ∧
          length.val ≤ octets.length ∧
          tb r.2.val = TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs (octets.val.drop length.val))
      | false => r.2 = octets ∧
          ¬ (length.val ≤ octets.length ∧ HlOut net o extra.length (octets.length - length.val) (some length)) ⦄ := by
  unfold segment.write
  have hav : octets.val.length = octets.length := rfl
  have hxl : extra.val.length = extra.length := rfl
  by_cases hshort : octets.length < length.val
  · have : Slice.len octets < length := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, fun h => by omega⟩
  · have : ¬ Slice.len octets < length := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨pl, hpl⟩
    have hplv : pl.val = octets.length - length.val := by simp [hpl]
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := length } octets
      (by simp; omega) as ⟨s, back, hs, hsl, hback⟩
    have hslen : Slice.len s = length := UScalar.eq_of_val_eq (by simp [hsl])
    step with begin_spec net o extra s pl as ⟨r, s1, hp⟩
    cases r with
    | none =>
      simp only at hp
      obtain ⟨hs1, hn⟩ := hp
      simp only [WP.spec_ok]
      refine ⟨?_, ?_⟩
      · apply Slice.ext
        rw [hback, hs1, hs]
        simp only [List.slice, List.drop_zero, Nat.sub_zero]
        rw [setSlice_zero _ _ (by simp), List.length_take, Nat.min_eq_left (by omega), List.take_append_drop]
      · rintro ⟨-, hh⟩
        rw [hslen, hplv] at hn
        exact hn hh
    | some sum =>
      simp only at hp
      obtain ⟨hh, hs1, hsum⟩ := hp
      have hsv : s.val.length = length.val := hsl
      have hs1l : s1.val.length = length.val := by
        rw [hs1]; simp [hdrR]; simp [HlOut] at hh; omega
      have hob : (back s1).val = s1.val ++ octets.val.drop length.val := by
        rw [hback, setSlice_zero _ _ (by omega), hs1l]
      step as ⟨s2, hs2⟩
      step with run_spec as ⟨n3, t3, hn3, ht3⟩
      have hh3 := holds_foldl s2.val _ _ hsum
      rw [← ht3] at hh3
      unfold segment.seal
      step with value_holds _ _ hh3 as ⟨c, hc⟩
      have hbl : (back s1).length = octets.length := by
        show (back s1).val.length = octets.val.length
        rw [hob]; simp; omega
      have h16 : 16 + 2 ≤ (back s1).length := by rw [hbl]; simp [HlOut] at hh; omega
      step with put16_spec (back s1) 16#usize c (by simpa using h16) as ⟨o2, ho2⟩
      rw [hslen, hplv] at hh
      refine ⟨hh, by omega, ?_⟩
      obtain ⟨hsx, hL, hhl, hmax⟩ := hh
      have hs2v : s2.val = octets.val.drop length.val := by
        rw [hs2, hob, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
          List.nil_append]
      rw [ho2, hob, hc, hs2v, hs1, hsl]
      have hRl : (hdrR o extra.val length.val).length = length.val := by simp [hdrR]; omega
      rw [wr_append_left _ _ _ (by simp [Wire.beBytes]; omega), tb_append]
      have hpay : (List.drop length.val octets.val).length = octets.length - length.val := by simp
      rw [show length.val + pl.val = length.val + (List.drop length.val octets.val).length by rw [hpay, hplv],
        ← tb_append]
      unfold hdrR
      rw [hxl]
      exact encode_eq net o xs extra.val _ hx hsx (by rw [hxl]; omega) length.val (by rw [hxl]; omega)

end TcpSegmentRfc
