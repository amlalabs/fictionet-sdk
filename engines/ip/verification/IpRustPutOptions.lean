import IpRustStamp
import IpRustLinks
import IpRustEncode
import CodecMeaning.Checksum

/-! # The options a host sends are the spec's

`put_options4_spec`: the translated `options::put_options4` writes the
options a send asks for into the header being built, zero padded to a
multiple of four octets and with every Timestamp in which nothing is
recorded yet stamped by the originating host. On options that frame and
break no rule in sender mode, the octets it writes from offset 20 are
`IpSpec.wireOptions4` (`originOptions4`, `stampArea` with `fresh`, RFC 1122
3.2.1.8(e)), and the header ends where the spec's does. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Octets

open FictionetSpec.Ip (byteAt natBytes overwrite slice)

theorem natBytes4 (x : Nat) : natBytes 4 x =
    [UInt8.ofNat (x / 16777216 % 256), UInt8.ofNat (x / 65536 % 256),
      UInt8.ofNat (x / 256 % 256), UInt8.ofNat (x % 256)] := by
  simp [natBytes, List.range_succ]

@[step]
theorem octets_step (v : U32) :
    options.octets v ⦃ a => octets a.val = natBytes 4 v.val ⦄ := by
  unfold options.octets
  step*
  simp_all [octets, octet_eq, natBytes4, Array.make, Nat.shiftRight_eq_div_pow]

theorem shift_or (x y : Nat) (i : Nat) (hy : y < 2 ^ i) : x <<< i ||| y = x * 2 ^ i + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

/-- Four octets put together most significant first, as `be32` does. -/
theorem bytes4_or (a b c d : Nat) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    ((a <<< 24 ||| b <<< 16) ||| c <<< 8) ||| d = a * 16777216 + b * 65536 + c * 256 + d := by
  have e1 : a <<< 24 ||| b <<< 16 = (a <<< 8 ||| b) <<< 16 := by
    rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]
  have e2 : (a <<< 8 ||| b) <<< 16 ||| c <<< 8 = ((a <<< 8 ||| b) <<< 8 ||| c) <<< 8 := by
    rw [Nat.shiftLeft_or_distrib (a := (a <<< 8 ||| b) <<< 8), ← Nat.shiftLeft_add]
  rw [e1, e2, shift_or _ _ _ (by omega : b < 2 ^ 8), shift_or _ _ _ (by omega : c < 2 ^ 8),
    shift_or _ _ _ (by omega : d < 2 ^ 8)]
  simp only [Nat.reducePow]
  omega

theorem cast8_32 (x : U8) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have := x.hBounds
  simp at this ⊢
  omega

theorem small_shift (x : Nat) (k : Nat) (hx : x < 256) (hk : k ≤ 24) : x <<< k % U32.size = x <<< k := by
  rw [Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  have : 2 ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hk
  have : x * 2 ^ k < 256 * 2 ^ 24 := by
    calc x * 2 ^ k < 256 * 2 ^ k := by apply Nat.mul_lt_mul_of_pos_right hx; positivity
      _ ≤ 256 * 2 ^ 24 := Nat.mul_le_mul_left _ this
  simp [U32.size, U32.numBits] at *
  omega

@[step]
theorem stamp_octets_step (now : U64) :
    options.stamp_octets now ⦃ a => octets a.val = natBytes 4 (2 ^ 31 + now.val % 2 ^ 31) ⦄ := by
  unfold options.stamp_octets
  step*
  have hi : i.val < 2 ^ 31 := by rw [i_post]; exact Nat.mod_lt _ (by decide)
  have h1 : i1.val = now.val % 2 ^ 31 := by
    rw [i1_post, UScalar.cast_val_eq, i_post]; simp; omega
  have h2 : i2.val = 2 ^ 31 + now.val % 2 ^ 31 := by
    rw [i2_post, UScalar.val_or, h1]
    have := Nat.two_pow_add_eq_or_of_lt (i := 31) (b := now.val % 2 ^ 31) (by omega) 1
    simp at this ⊢
    omega
  rw [a_post, h2]

theorem octets_length (l : List U8) : (octets l).length = l.length := by simp [octets]

theorem octets_set (l : List U8) (i : Nat) (x : U8) :
    octets (l.set i x) = (octets l).set i (octet x) := by simp [octets, List.map_set]

theorem val_of_octets (l : List U8) (i : Nat) (h : i < l.length) :
    (l[i]).val = byteAt (octets l) i := by
  simp [byteAt, octets, List.getElem?_eq_getElem h, octet_toNat]


/-! ## Reading header fields

`wire.field` hands back the subslice a field occupies when the field is
wholly inside the packet; `be16`, `be32` and `be128` read that subslice, and
fall back to reading one octet at a time (past the end as zero) otherwise.
Either way the value is the octets read most significant first. -/

/-- `field` returns none, or the `n` octets from `i`, all inside `p`. -/
theorem field_spec (p : Slice U8) (i n : Usize) :
    ∃ o, wire.field p i n = ok o ∧ (i.val + n.val ≤ p.val.length → o ≠ none) ∧
      ∀ f, o = some f →
        f.val = (p.val.drop i.val).take n.val ∧ i.val + n.val ≤ p.val.length := by
  unfold wire.field
  by_cases short : Slice.len p < n
  · simp only [short, ↓reduceIte]
    exact ⟨none, rfl, fun h => by exfalso; scalar_tac, fun f hf => by cases hf⟩
  · have nl : n.val ≤ p.val.length := by
      scalar_tac
    obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len p) (y := n) (by scalar_tac))
    simp only [short, ↓reduceIte, hd, bind_ok]
    by_cases far : i > d
    · simp only [far, ↓reduceIte]
      exact ⟨none, rfl, fun h => by exfalso; have := dv.1; scalar_tac, fun f hf => by cases hf⟩
    · have il : i.val + n.val ≤ p.val.length := by
        have := dv.1; scalar_tac
      have pl : p.val.length ≤ Usize.max := Slice.length_ineq p
      obtain ⟨e, he, ev⟩ := ok_of_spec (Usize.add_spec (x := i) (y := n) (by omega))
      obtain ⟨s, hs, sv⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := i, «end» := e } p (show i ≤ e by rw [UScalar.le_equiv, ev]; omega)
          (show e.val ≤ p.length by simp only [Slice.length, ev]; omega))
      simp only [far, ↓reduceIte, he, bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst, hs]
      refine ⟨some s, rfl, fun _ => by simp, fun f hf => ?_⟩
      cases hf
      refine ⟨?_, il⟩
      rw [sv.1]
      simp [List.slice, ev]

/-- The octet at `k` of a field `field` returned is the packet's octet at
`i + k`. -/
theorem field_at (p : Slice U8) (i n : Usize) (f : Slice U8)
    (fv : f.val = (p.val.drop i.val).take n.val) (len : i.val + n.val ≤ p.val.length)
    (k : Usize) (hk : k.val < n.val) :
    ∃ b, Slice.index_usize f k = ok b ∧ b.val = byteAt (octets p.val) (i.val + k.val) := by
  have fl : f.val.length = n.val := by rw [fv]; simp; omega
  obtain ⟨b, hb, bv⟩ := ok_of_spec
    (Slice.index_usize_spec f k (by simp only [Slice.length]; omega))
  refine ⟨b, hb, ?_⟩
  have e : f.val[k.val]? = p.val[i.val + k.val]? := by
    rw [fv]; simp [hk]
  rw [List.getElem?_eq_getElem (by omega : k.val < f.val.length),
    List.getElem?_eq_getElem (by omega : i.val + k.val < p.val.length)] at e
  rw [← val_of_octets _ _ (by omega), bv]
  exact congrArg UScalar.val (Option.some.inj e)

/-- `be16` reads two octets most significant first; a position past the
end reads as zero. -/
theorem be16_read (p : Slice U8) (i : Usize) (hi : i.val + 1 ≤ Usize.max) :
    wire.be16 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 256 +
      byteAt (octets p.val) (i.val + 1) ⦄ := by
  obtain ⟨o, ho, -, hov⟩ := field_spec p i 2#usize
  unfold wire.be16
  simp only [ho, bind_ok]
  cases o with
  | none =>
    dsimp only
    step*
    have hh : high.val = i1.val := by
      rw [high_post, UScalar.cast_val_eq]; have := i1.hBounds; simp at this ⊢; omega
    have hl : low.val = i3.val := by
      rw [low_post, UScalar.cast_val_eq]; have := i3.hBounds; simp at this ⊢; omega
    have b1 : i1.val < 256 := by have := i1.hBounds; simpa using this
    have b3 : i3.val < 2 ^ 8 := by have := i3.hBounds; simpa using this
    have h4 : i4.val = i1.val <<< 8 := by
      rw [i4_post, hh, Nat.shiftLeft_eq]
      have size : U16.size = 65536 := by simp [U16.size, U16.numBits]
      rw [size]
      apply Nat.mod_eq_of_lt
      omega
    rw [UScalar.val_or, h4, hl, shift_or _ _ _ b3, i1_post, i3_post, i2_post]
    rfl
  | some f =>
    dsimp only
    obtain ⟨fv, len⟩ := hov f rfl
    obtain ⟨a, ha, av⟩ := field_at p i 2#usize f fv len 0#usize (by simp)
    obtain ⟨b, hb, bv⟩ := field_at p i 2#usize f fv len 1#usize (by simp)
    simp only [ha, hb, bind_ok, WP.spec_ok, CodecMeaning.u16_from_be_bytes, Array.make_val,
      Wire.beNat, List.foldl_cons, List.foldl_nil]
    have av' : a.val = byteAt (octets p.val) i.val := av
    have bv' : b.val = byteAt (octets p.val) (i.val + 1) := bv
    omega

/-- `be32` reads four octets most significant first; a position past the
end reads as zero. -/
theorem be32_read (p : Slice U8) (i : Usize) (hi : i.val + 3 ≤ Usize.max) :
    wire.be32 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 16777216 +
      byteAt (octets p.val) (i.val + 1) * 65536 + byteAt (octets p.val) (i.val + 2) * 256 +
      byteAt (octets p.val) (i.val + 3) ⦄ := by
  obtain ⟨o, ho, -, hov⟩ := field_spec p i 4#usize
  unfold wire.be32
  simp only [ho, bind_ok]
  cases o with
  | none =>
    dsimp only
    step*
    have h1 := i1.hBounds; have h3 := i3.hBounds; have h5 := i5.hBounds; have h7 := i7.hBounds
    simp only [UScalar.val_or]
    rw [i12_post, UScalar.val_or, i10_post, UScalar.val_or, i8_post, i9_post, i11_post,
      a_post, b_post, c_post, d_post, cast8_32, cast8_32, cast8_32, cast8_32,
      small_shift _ _ (by simpa using h1) (by omega),
      small_shift _ _ (by simpa using h3) (by omega),
      small_shift _ _ (by simpa using h5) (by omega),
      bytes4_or _ _ _ _ (by simpa using h3) (by simpa using h5) (by simpa using h7),
      i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post]
  | some f =>
    dsimp only
    obtain ⟨fv, len⟩ := hov f rfl
    obtain ⟨a, ha, av⟩ := field_at p i 4#usize f fv len 0#usize (by simp)
    obtain ⟨b, hb, bv⟩ := field_at p i 4#usize f fv len 1#usize (by simp)
    obtain ⟨c, hc, cv⟩ := field_at p i 4#usize f fv len 2#usize (by simp)
    obtain ⟨d, hd, dv⟩ := field_at p i 4#usize f fv len 3#usize (by simp)
    simp only [ha, hb, hc, hd, bind_ok, WP.spec_ok, CodecMeaning.u32_from_be_bytes, Array.make_val,
      Wire.beNat, List.foldl_cons, List.foldl_nil]
    have av' : a.val = byteAt (octets p.val) i.val := av
    have bv' : b.val = byteAt (octets p.val) (i.val + 1) := bv
    have cv' : c.val = byteAt (octets p.val) (i.val + 2) := cv
    have dv' : d.val = byteAt (octets p.val) (i.val + 3) := dv
    omega

/-- `be32` reads four octets most significant first
(`FictionetSpec.Ip.beNat`); a position past the end reads as zero. -/
theorem be32_val (p : Slice U8) (i : Usize) (hi : i.val ≤ 64) :
    wire.be32 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 16777216 +
      byteAt (octets p.val) (i.val + 1) * 65536 + byteAt (octets p.val) (i.val + 2) * 256 +
      byteAt (octets p.val) (i.val + 3) ⦄ :=
  be32_read p i (by scalar_tac)
end Octets

/-! ## Writing octets into a list -/

section Lists

open FictionetSpec.Ip (byteAt overwrite)

theorem length_overwrite (l v : List UInt8) (off : Nat) (h : off + v.length ≤ l.length) :
    (overwrite l off v).length = l.length := by
  simp [overwrite]; omega

theorem getElem?_overwrite (l v : List UInt8) (off n : Nat) (h : off + v.length ≤ l.length) :
    (overwrite l off v)[n]? =
      if n < off then l[n]? else if n < off + v.length then v[n - off]? else l[n]? := by
  unfold overwrite
  by_cases a : n < off
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp [a]
  · by_cases b : n < off + v.length
    · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp; omega)]
      simp [a, b, show min off l.length = off by omega]
    · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp [a, b, List.getElem?_drop, show min off l.length = off by omega]
      congr 1; omega

theorem overwrite_single (l : List UInt8) (i : Nat) (v : UInt8) (h : i < l.length) :
    overwrite l i [v] = l.set i v := by
  apply List.ext_getElem?
  intro n
  rw [getElem?_overwrite _ _ _ _ (by simp; omega), List.getElem?_set]
  by_cases a : n < i
  · simp [a, show ¬ i = n by omega]
  · by_cases b : n = i
    · subst b; simp; omega
    · simp [a, show ¬ n < i + 1 by omega, show ¬ i = n by omega]

theorem overwrite_cons (l : List UInt8) (i : Nat) (x : UInt8) (vs : List UInt8)
    (h : i + 1 + vs.length ≤ l.length) :
    overwrite l i (x :: vs) = overwrite (l.set i x) (i + 1) vs := by
  apply List.ext_getElem?
  intro n
  rw [getElem?_overwrite _ _ _ _ (by simp; omega), getElem?_overwrite _ _ _ _ (by simp; omega)]
  simp only [List.getElem?_set, List.length_cons]
  by_cases a : n < i
  · simp [a, show ¬ i = n by omega, show n < i + 1 by omega]
  · by_cases b : n = i
    · subst b; simp; omega
    · by_cases c : n < i + (vs.length + 1)
      · simp [a, c, show n - i = (n - (i + 1)) + 1 by omega, show ¬ n < i + 1 by omega,
          show n < i + 1 + vs.length by omega]
      · simp [a, c, show ¬ n < i + 1 by omega, show ¬ n < i + 1 + vs.length by omega,
          show ¬ i = n by omega]

theorem overwrite_tail (Y o Z v : List UInt8) (j : Nat) (h : j + v.length ≤ o.length) :
    overwrite (Y ++ o ++ Z) (Y.length + j) v = Y ++ overwrite o j v ++ Z := by
  apply List.ext_getElem?
  intro n
  rw [getElem?_overwrite _ _ _ _ (by simp; omega)]
  by_cases a : n < Y.length
  · simp [a, show n < Y.length + j by omega, List.getElem?_append_left a]
  · have e : ∀ (P Q : List UInt8), (Y ++ P ++ Q)[n]? = (P ++ Q)[n - Y.length]? := by
      intro P Q; rw [List.append_assoc, List.getElem?_append_right (by omega)]
    rw [e, e]
    by_cases b : n - Y.length < o.length
    · rw [List.getElem?_append_left (l₁ := overwrite o j v) (by rw [length_overwrite _ _ _ h]; omega),
        List.getElem?_append_left (l₁ := o) b, getElem?_overwrite _ _ _ _ h]
      by_cases c : n < Y.length + j
      · simp [c, show n - Y.length < j by omega]
      · by_cases d : n < Y.length + j + v.length
        · simp [c, d, show ¬ n - Y.length < j by omega, show n - Y.length < j + v.length by omega,
            show n - (Y.length + j) = n - Y.length - j by omega]
        · simp [c, d, show ¬ n - Y.length < j by omega,
            show ¬ n - Y.length < j + v.length by omega]
    · rw [List.getElem?_append_right (l₁ := overwrite o j v) (by rw [length_overwrite _ _ _ h]; omega),
        List.getElem?_append_right (l₁ := o) (by omega), length_overwrite _ _ _ h]
      simp [show ¬ n < Y.length + j by omega, show ¬ n < Y.length + j + v.length by omega]

theorem overwrite_concat (o u w : List UInt8) (j : Nat) (h : j + u.length + w.length ≤ o.length) :
    overwrite o j (u ++ w) = overwrite (overwrite o j u) (j + u.length) w := by
  apply List.ext_getElem?
  intro n
  rw [getElem?_overwrite _ _ _ _ (by simp; omega),
    getElem?_overwrite _ _ _ _ (by rw [length_overwrite _ _ _ (by omega)]; omega),
    getElem?_overwrite _ _ _ _ (by omega)]
  by_cases a : n < j
  · simp [a, show n < j + u.length by omega]
  · by_cases b : n < j + u.length
    · simp [a, b, show n < j + (u.length + w.length) by omega,
        List.getElem?_append_left (show n - j < u.length by omega)]
    · by_cases c : n < j + u.length + w.length
      · simp [a, b, c, show n < j + (u.length + w.length) by omega,
          List.getElem?_append_right (show u.length ≤ n - j by omega),
          show n - j - u.length = n - (j + u.length) by omega]
      · simp [a, b, c, show ¬ n < j + (u.length + w.length) by omega]

end Lists

/-! ## Writing into the header being built -/

section Writes

open FictionetSpec.Ip (byteAt natBytes overwrite)

theorem update_octets (X : Array U8 72#usize) (i : Usize) (v : U8) (h : i.val < 72) :
    ∃ X', X.update i v = ok X' ∧ octets X'.val = overwrite (octets X.val) i.val [octet v] := by
  obtain ⟨X', hX, hXv⟩ := ok_of_spec (Array.update_spec X i v (by simpa using h))
  refine ⟨X', hX, ?_⟩
  rw [hXv, Array.set_val_eq, octets_set, overwrite_single _ _ _ (by simp [octets]; omega)]

@[step]
theorem put8_step (X : Array U8 72#usize) (i : Usize) (v : U8) (h : i.val < 72) :
    options.put8 X i v ⦃ X' => octets X'.val = overwrite (octets X.val) i.val [octet v] ⦄ := by
  unfold options.put8
  step*
  rw [X'_post, Array.set_val_eq, octets_set, overwrite_single _ _ _ (by simp [octets]; omega)]

@[step]
theorem put_octets_step (X : Array U8 72#usize) (i : Usize) (v : Array U8 4#usize) (h : i.val + 4 ≤ 72) :
    options.put_octets X i v ⦃ X' => octets X'.val = overwrite (octets X.val) i.val (octets v.val) ⦄ := by
  have hv := v.property
  obtain ⟨v0, v1, v2, v3, e⟩ : ∃ a b c d, v.val = [a, b, c, d] := by
    match hm : v.val with
    | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hm] at hv
  unfold options.put_octets
  step*
  have L : (octets X.val).length = 72 := by simp [octets]
  simp only [*, Array.set_val_eq, octets, List.map_cons, List.map_nil] at *
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  rw [overwrite_cons _ _ _ _ (by simp [L]; omega), overwrite_cons _ _ _ _ (by simp [L]; omega),
    overwrite_cons _ _ _ _ (by simp [L]; omega), overwrite_single _ _ _ (by simp [L]; omega)]
  simp [List.map_set, Nat.add_assoc]

theorem full_slice (X : Array U8 72#usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) X () = ok X.to_slice := rfl

@[step]
theorem fresh_here_step (h : Slice U8) (o e : Usize) (hat : o.val ≤ 60) :
    options.fresh_here h o e ⦃ b => b = decide (byteAt (octets h.val) o.val = 68 ∧
      byteAt (octets h.val) (o.val + 2) = 5 ∧ 4 ≤ byteAt (octets h.val) (o.val + 1) ∧
      o.val + byteAt (octets h.val) (o.val + 1) ≤ e.val) ⦄ := by
  unfold options.fresh_here
  step*

end Writes

/-! ## One Timestamp stamped by its originator -/

section Fresh

open FictionetSpec.Ip (byteAt natBytes overwrite slice)

theorem byteAt_mid (Y o Z : List UInt8) (j : Nat) (h : j < o.length) :
    byteAt (Y ++ o ++ Z) (Y.length + j) = byteAt o j := by
  unfold byteAt
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
    show Y.length + j - Y.length = j by omega]

theorem bytes_natBytes (b0 b1 b2 b3 : UInt8) (m : Nat) (hm : m < 2 ^ 32) :
    [b0, b1, b2, b3] = natBytes 4 m ↔
      b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat = m := by
  rw [natBytes4]
  simp only [List.cons.injEq, and_true]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp
    omega
  · intro e
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp <;> omega

theorem natBytes_len (n x : Nat) : (natBytes n x).length = n := by simp [natBytes]

/-- Octets 4 to 7 of an option name `m` exactly when, read most significant
first, they are `m`. -/
theorem slice4_eq (o : List UInt8) (m : Nat) (hm : m < 2 ^ 32) (h : 8 ≤ o.length) :
    slice o 4 4 = natBytes 4 m ↔
      byteAt o 4 * 16777216 + byteAt o 5 * 65536 + byteAt o 6 * 256 + byteAt o 7 = m := by
  match o, h with
  | _ :: _ :: _ :: _ :: b0 :: b1 :: b2 :: b3 :: rest, _ =>
    simp only [slice, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    exact bytes_natBytes b0 b1 b2 b3 m hm

/-- `reflectOption4` of a Timestamp with nothing recorded (pointer 5). -/
theorem reflect_fresh (now : Nat) (src o : List UInt8) (hk : byteAt o 0 = 68)
    (hp : byteAt o 2 = 5) :
    IpSpec.reflectOption4 now src o =
      if byteAt o 1 < 5 then
        (if byteAt o 3 / 16 < 15 then
          overwrite o 3 [UInt8.ofNat ((byteAt o 3 / 16 + 1) * 16 + byteAt o 3 % 16)] else o)
      else if byteAt o 3 % 16 = 0 ∧ 8 ≤ byteAt o 1 then
        overwrite (overwrite o 4 (natBytes 4 (2 ^ 31 + now % 2 ^ 31))) 2 [UInt8.ofNat 9]
      else if byteAt o 3 % 16 = 1 ∧ 12 ≤ byteAt o 1 then
        overwrite (overwrite o 4 (src ++ natBytes 4 (2 ^ 31 + now % 2 ^ 31))) 2 [UInt8.ofNat 13]
      else if byteAt o 3 % 16 = 3 ∧ 12 ≤ byteAt o 1 ∧ slice o 4 4 = src then
        overwrite (overwrite o 8 (natBytes 4 (2 ^ 31 + now % 2 ^ 31))) 2 [UInt8.ofNat 13]
      else o := by
  simp [IpSpec.reflectOption4, hk, hp]

/-- `stamp_fresh` on a Timestamp `o` with nothing recorded (pointer 5) that
lies whole in the header at `p` is `reflectOption4` of it. -/
theorem stamp_fresh_spec (X : Array U8 72#usize) (p : Usize) (now : U64) (me : U32)
    (Y o Z : List UInt8) (hX : octets X.val = Y ++ o ++ Z) (hY : Y.length = p.val)
    (hk : byteAt o 0 = 68) (hl : byteAt o 1 = o.length) (h4 : 4 ≤ o.length) (hp : byteAt o 2 = 5)
    (hfit : p.val + o.length ≤ 72) :
    options.stamp_fresh X p now me ⦃ X' =>
      octets X'.val = Y ++ IpSpec.reflectOption4 now.val (a4 me) o ++ Z ⦄ := by
  have L : (octets X.val).length = 72 := by simp [octets]
  have rd : ∀ j, j < o.length → byteAt (octets X.val) (p.val + j) = byteAt o j := by
    intro j hj; rw [hX, ← hY, byteAt_mid _ _ _ _ hj]
  have XL : X.val.length = 72 := by simp
  have small : ∀ (b : List UInt8) (i : Nat), byteAt b i < 256 := by
    intro b i; unfold byteAt; cases b[i]? with
    | none => simp
    | some x => simpa using UInt8.toNat_lt x
  have b3 := small o 3
  -- A write at `p + j` inside the option is a write into the option.
  have ow : ∀ (o' : List UInt8) (j : Nat) (v : List UInt8), j + v.length ≤ o'.length →
      overwrite (Y ++ o' ++ Z) (p.val + j) v = Y ++ overwrite o' j v ++ Z := by
    intro o' j v h; rw [← hY]; exact overwrite_tail Y o' Z v j h
  unfold options.stamp_fresh
  step*
  all_goals
    have e1 : i1.val = o.length := by
      rw [i1_post, val_of_octets _ _ (by omega), i_post, rd 1 (by omega), hl]
    have eL : len.val = o.length := by rw [len_post, U8.cast_Usize_val_eq, e1]
    have e3 : flags.val = byteAt o 3 := by
      rw [flags_post, val_of_octets _ _ (by omega), i2_post, rd 3 (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      UScalar.lt_equiv, UScalar.le_equiv, not_lt, u_eq] at *
  · -- Full, the overflow count goes up.
    have c1 : o.length < 5 := by scalar_tac
    have c2 : byteAt o 3 / 16 < 15 := by scalar_tac
    have v5 : i5.val = (byteAt o 3 / 16 + 1) * 16 + byteAt o 3 % 16 := by scalar_tac
    rw [X'_post, hX, i2_post, ow o 3 _ (by simp; omega), reflect_fresh _ _ _ hk hp, hl]
    simp only [c1, c2, ↓reduceIte, octet_eq, v5]
  · -- Full, and the overflow count is spent.
    have c1 : o.length < 5 := by scalar_tac
    have c2 : ¬ byteAt o 3 / 16 < 15 := by scalar_tac
    rw [hX, reflect_fresh _ _ _ hk hp, hl]
    simp only [c1, c2, ↓reduceIte]
  · scalar_tac
  · -- Flag 0: one timestamp.
    have c1 : ¬ o.length < 5 := by scalar_tac
    have c2 : byteAt o 3 % 16 = 0 ∧ 8 ≤ o.length := by scalar_tac
    rw [X'_post, out1_post, stamp_post, hX, i3_post, ow o 4 _ (by simp [natBytes_len]; omega), i4_post,
      ow _ 2 _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp; omega),
      reflect_fresh _ _ _ hk hp, hl]
    simp only [c1, c2, ↓reduceIte, octet_eq, and_self]
    rfl
  · scalar_tac
  · scalar_tac
  · -- Flag 1: this host's address, then the timestamp.
    have c1 : ¬ o.length < 5 := by scalar_tac
    have c2 : ¬ (byteAt o 3 % 16 = 0 ∧ 8 ≤ o.length) := by scalar_tac
    have c3 : byteAt o 3 % 16 = 1 ∧ 12 ≤ o.length := by scalar_tac
    rw [X'_post, out2_post, out1_post, a_post, stamp_post, hX, i3_post,
      ow o 4 _ (by simp [natBytes_len]; omega), i4_post,
      ow _ 8 _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp [natBytes_len]; omega), i5_post,
      ow _ 2 _ (by
        rw [length_overwrite _ _ _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp [natBytes_len]; omega),
          length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp; omega),
      reflect_fresh _ _ _ hk hp, hl]
    simp only [c1, c3, ↓reduceIte, octet_eq, and_self]
    rw [overwrite_concat _ _ _ _ (by simp [a4, natBytes_len]; omega)]
    simp [a4, natBytes_len]
  · -- Flag 3: the timestamp, when the named address is this host's.
    have c1 : ¬ o.length < 5 := by scalar_tac
    have c2 : ¬ (byteAt o 3 % 16 = 0 ∧ 8 ≤ o.length) := by scalar_tac
    have c3 : ¬ (byteAt o 3 % 16 = 1 ∧ 12 ≤ o.length) := by scalar_tac
    have f3 : byteAt o 3 % 16 = 3 := by scalar_tac
    have l12 : 12 ≤ o.length := by scalar_tac
    have mv : me.val < 2 ^ 32 := by scalar_tac
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := p) (y := 4#usize) (by scalar_tac))
    obtain ⟨named, hn, hnv⟩ := ok_of_spec (be32_val X.to_slice i3 (by scalar_tac))
    simp only [full_slice, bind_ok, hi3, hn]
    have tv : X.to_slice.val = X.val := Array.val_to_slice X
    have four : (4#usize).val = 4 := rfl
    simp only [tv, hi3v, four, Nat.add_assoc] at hnv
    rw [rd 4 (by omega), rd 5 (by omega), rd 6 (by omega), rd 7 (by omega)] at hnv
    have key : slice o 4 4 = a4 me ↔ named.val = me.val := by
      rw [a4, slice4_eq o me.val mv (by omega), hnv, Nat.add_assoc, Nat.add_assoc]
    by_cases eq : named.val = me.val
    · simp only [eq, ↓reduceIte]
      step*
      rw [X'_post, out1_post, stamp_post, hX, i4_post, ow o 8 _ (by simp [natBytes_len]; omega), i5_post,
        ow _ 2 _ (by rw [length_overwrite _ _ _ (by simp [natBytes_len]; omega)]; simp; omega),
        reflect_fresh _ _ _ hk hp, hl]
      simp only [c1, f3, l12, key.mpr eq, ↓reduceIte, octet_eq, and_self]
      rfl
    · simp only [eq, ↓reduceIte, WP.spec_ok]
      rw [hX, reflect_fresh _ _ _ hk hp, hl]
      have c4 : ¬ (byteAt o 3 % 16 = 3 ∧ 12 ≤ o.length ∧ slice o 4 4 = a4 me) :=
        fun h => eq (key.mp h.2.2)
      simp only [c1, c2, c3, c4, ↓reduceIte]
  · -- No other flag is stamped.
    have c1 : ¬ o.length < 5 := by scalar_tac
    have c2 : ¬ (byteAt o 3 % 16 = 0 ∧ 8 ≤ o.length) := by scalar_tac
    have c3 : ¬ (byteAt o 3 % 16 = 1 ∧ 12 ≤ o.length) := by scalar_tac
    have c4 : ¬ (byteAt o 3 % 16 = 3 ∧ 12 ≤ o.length ∧ slice o 4 4 = a4 me) :=
      fun h => by scalar_tac
    rw [hX, reflect_fresh _ _ _ hk hp, hl]
    simp only [c1, c2, c3, c4, ↓reduceIte]

/-- A write at `off` keeps the length and every octet before `off`. -/
theorem ow_keep (l : List UInt8) (off : Nat) (v : List UInt8) (h : off + v.length ≤ l.length) :
    (overwrite l off v).length = l.length ∧
      ∀ j, j < off → byteAt (overwrite l off v) j = byteAt l j := by
  refine ⟨length_overwrite _ _ _ h, fun j hj => ?_⟩
  unfold byteAt
  rw [getElem?_overwrite _ _ _ _ h]
  simp [hj]

/-- Stamping a Timestamp keeps its length, type and length octets. -/
theorem reflect_keeps (now : Nat) (src o : List UInt8) (hk : byteAt o 0 = 68)
    (hl : byteAt o 1 = o.length) (h4 : 4 ≤ o.length) (hp : byteAt o 2 = 5)
    (hs : src.length = 4) :
    (IpSpec.reflectOption4 now src o).length = o.length ∧
      ∀ j, j < 2 → byteAt (IpSpec.reflectOption4 now src o) j = byteAt o j := by
  rw [reflect_fresh _ _ _ hk hp, hl]
  split_ifs with c1 c2 c3 c4 c5
  · obtain ⟨la, ba⟩ := ow_keep o 3 [UInt8.ofNat ((byteAt o 3 / 16 + 1) * 16 + byteAt o 3 % 16)]
      (by simp; omega)
    exact ⟨la, fun j hj => ba j (by omega)⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · obtain ⟨la, ba⟩ := ow_keep o 4 (natBytes 4 (2 ^ 31 + now % 2 ^ 31))
      (by simp [natBytes_len]; omega)
    obtain ⟨lb, bb⟩ := ow_keep (overwrite o 4 (natBytes 4 (2 ^ 31 + now % 2 ^ 31))) 2
      [UInt8.ofNat 9] (by rw [la]; simp; omega)
    exact ⟨lb.trans la, fun j hj => (bb j hj).trans (ba j (by omega))⟩
  · obtain ⟨la, ba⟩ := ow_keep o 4 (src ++ natBytes 4 (2 ^ 31 + now % 2 ^ 31))
      (by simp [natBytes_len, hs]; omega)
    obtain ⟨lb, bb⟩ := ow_keep (overwrite o 4 (src ++ natBytes 4 (2 ^ 31 + now % 2 ^ 31))) 2
      [UInt8.ofNat 13] (by rw [la]; simp; omega)
    exact ⟨lb.trans la, fun j hj => (bb j hj).trans (ba j (by omega))⟩
  · obtain ⟨la, ba⟩ := ow_keep o 8 (natBytes 4 (2 ^ 31 + now % 2 ^ 31))
      (by simp [natBytes_len]; omega)
    obtain ⟨lb, bb⟩ := ow_keep (overwrite o 8 (natBytes 4 (2 ^ 31 + now % 2 ^ 31))) 2
      [UInt8.ofNat 13] (by rw [la]; simp; omega)
    exact ⟨lb.trans la, fun j hj => (bb j hj).trans (ba j (by omega))⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

end Fresh

/-! ## The two loops of `put_options4` -/

section Loops

open FictionetSpec.Ip (byteAt overwrite frameIpv4Options ipv4OptionErrors)

/-- The first `m` octets of `A`, then zeros: what the copy loop writes. -/
def padded (A : List UInt8) (m : Nat) : List UInt8 :=
  (List.range m).map (fun j => UInt8.ofNat (byteAt A j))

theorem padded_succ (A : List UInt8) (m : Nat) :
    padded A (m + 1) = padded A m ++ [UInt8.ofNat (byteAt A m)] := by
  simp [padded, List.range_succ]

theorem padded_eq (A : List UInt8) (m : Nat) (h : A.length ≤ m) :
    padded A m = A ++ List.replicate (m - A.length) 0 := by
  apply List.ext_getElem
  · simp [padded]; omega
  · intro j h1 h2
    simp only [padded, List.getElem_map, List.getElem_range, List.getElem_append]
    split
    · simp [byteAt, List.getElem?_eq_getElem (by assumption)]
    · simp [byteAt]
      rw [List.getElem?_eq_none (by omega)]
      rfl

theorem loop0_spec (asked : Slice U8) (e : Usize) (he : 20 ≤ e.val) (he72 : e.val ≤ 72)
    (L0 : List UInt8) (hL0 : L0.length = 72) :
    ∀ n (X : Array U8 72#usize) (k : Usize), e.val - 20 - k.val = n → k.val ≤ e.val - 20 →
      octets X.val = L0.take 20 ++ padded (octets asked.val) k.val ++ L0.drop (20 + k.val) →
      options.pad_options4_loop X asked e k ⦃ X' =>
        octets X'.val = L0.take 20 ++ padded (octets asked.val) (e.val - 20) ++ L0.drop e.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X k hn hk hX
  unfold options.pad_options4_loop
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := 20#usize) (by scalar_tac))
  simp only [hi, bind_ok]
  by_cases lt : k.val < i.val
  · have go : k < i := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (byte_at_step asked k)
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := 20#usize) (y := k) (by scalar_tac))
    simp at hiv hjv
    obtain ⟨X1, h1, h1v⟩ := update_octets X j b (by omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    simp at hk1v
    simp only [hb, hj, h1, hk1, bind_ok]
    apply ih (e.val - 20 - k1.val) (by omega) X1 k1 rfl (by omega)
    rw [h1v, hX, hjv, hk1v, octet_eq, hbv, padded_succ]
    have ly : (L0.take 20 ++ padded (octets asked.val) k.val).length = 20 + k.val := by
      simp [padded, hL0]
    have ld : 1 ≤ (L0.drop (20 + k.val)).length := by simp [hL0]; omega
    have := overwrite_tail (L0.take 20 ++ padded (octets asked.val) k.val) (L0.drop (20 + k.val)) []
      [UInt8.ofNat (byteAt (octets asked.val) k.val)] 0 (by simp; omega)
    simp only [List.append_nil, ly, Nat.add_zero] at this
    rw [List.append_assoc] at this ⊢
    rw [this, overwrite_single _ _ _ (by omega)]
    rw [List.set_eq_take_append_cons_drop, ite_yes (by simp; omega)]
    simp [List.drop_drop, Nat.add_comm, Nat.add_left_comm]
  · have stop : ¬ k < i := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp only [stop, ↓reduceIte, WP.spec_ok]
    have : k.val = e.val - 20 := by simp at hiv; omega
    rw [hX, this, show 20 + (e.val - 20) = e.val by omega]

/-- The options from header offset `at` (`R`), framed with no error and
breaking no rule in sender mode, are stamped by the second loop as
`stampArea` with `fresh` stamps them; what lies before and after is kept. -/
theorem loop1_spec (now : U64) (me : U32) (e : Usize) (he : e.val ≤ 60) :
    ∀ n (X : Array U8 72#usize) (p : Usize) (Y R T : List UInt8) (fuel : Nat),
      R.length = n → octets X.val = Y ++ R ++ T → Y.length = p.val →
      p.val + R.length = e.val → R.length ≤ fuel →
      (frameIpv4Options p.val R).error = none →
      (∀ item ∈ (frameIpv4Options p.val R).items, ipv4OptionErrors item.1 item.2 true = []) →
      options.put_options4_loop X now me e p ⦃ X' =>
        octets X'.val = Y ++ IpSpec.stampArea now.val (some (a4 me)) true fuel R ++ T ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X p Y R T fuel hn hX hY hend hfuel framed clear
  have L : (octets X.val).length = 72 := by simp [octets]
  unfold options.put_options4_loop
  simp only [bind_ok, full_slice]
  have tv : X.to_slice.val = X.val := Array.val_to_slice X
  have rd : ∀ j, j < R.length → byteAt (octets X.val) (p.val + j) = byteAt R j := by
    intro j hj; rw [hX, ← hY, byteAt_mid _ _ _ _ hj]
  cases R with
  | nil =>
    have stop : ¬ p < e := fun h => by have := (UScalar.lt_equiv _ _).mp h; simp at hend; omega
    simp only [stop, ↓reduceIte, WP.spec_ok, hX]
    cases fuel <;> simp [IpSpec.stampArea]
  | cons kind rest =>
    have lt : p < e := (UScalar.lt_equiv _ _).mpr (by simp at hend; omega)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp only [lt, ↓reduceIte]
    have r0 : byteAt (octets X.val) p.val = kind.toNat := by
      have := rd 0 (by simp); simpa [byteAt] using this
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (fresh_here_step X.to_slice p e (by simp at hend; omega))
    rw [hb, bind_ok]
    rw [tv] at hbv
    rw [frameIpv4Options.eq_def] at framed clear
    by_cases k0 : kind.toNat = 0
    · -- End of Option List: the rest is padding, kept as it is.
      have nb : b = false := by rw [hbv, r0, k0]; simp
      simp only [nb, Bool.false_eq_true, ↓reduceIte, bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step (h := X.to_slice) e p (by simp at hend; omega))
      rw [tv] at ha1v
      simp only [endNat, r0, k0, ↓reduceIte] at ha1v
      have post := ih 0 (by simp at hn; omega) X a1 (Y ++ kind :: rest) [] T 0 rfl (by simp [hX])
        (by simp at hend ⊢; omega) (by simp; omega) (by simp)
        (by simp [frameIpv4Options]) (by simp [frameIpv4Options])
      obtain ⟨X', hX', hpost⟩ := ok_of_spec post
      rw [ha1, bind_ok, hX', WP.spec_ok, hpost]
      simp [IpSpec.stampArea, k0]
    · by_cases k1 : kind.toNat = 1
      · -- No Operation: one octet.
        have nb : b = false := by rw [hbv, r0, k1]; simp
        simp only [nb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step (h := X.to_slice) e p (by simp at hend; omega))
        rw [tv] at ha1v
        simp only [endNat, r0, k1, ↓reduceIte, Nat.one_ne_zero] at ha1v
        simp only [k1, ↓reduceIte, Nat.one_ne_zero] at framed clear
        have post := ih rest.length (by simp at hn; omega) X a1 (Y ++ [kind]) rest T f rfl
          (by simp [hX]) (by simp [hY, ha1v]) (by simp at hend; omega)
          (by simp at hfuel; omega) (by rw [ha1v]; exact framed)
          (fun item mem => clear item (List.mem_cons_of_mem _ (by rw [ha1v] at mem; exact mem)))
        obtain ⟨X', hX', hpost⟩ := ok_of_spec post
        rw [ha1, bind_ok, hX', WP.spec_ok, hpost]
        simp [IpSpec.stampArea, k1]
      · -- An option with a length octet.
        simp only [k0, k1, ↓reduceIte] at framed clear
        cases rest with
        | nil => simp at framed
        | cons len8 data =>
          simp only at framed clear
          by_cases bad : len8.toNat < 2 ∨ len8.toNat - 2 > data.length
          · rw [ite_yes bad] at framed; simp at framed
          rw [ite_no bad] at framed clear
          have l2 : 2 ≤ len8.toNat := by omega
          have ld : len8.toNat - 2 ≤ data.length := by omega
          -- The option and what follows it.
          have hR : kind :: len8 :: data =
              (kind :: len8 :: data.take (len8.toNat - 2)) ++ data.drop (len8.toNat - 2) := by
            simp
          have ol : (kind :: len8 :: data.take (len8.toNat - 2)).length = len8.toNat := by
            simp; omega
          have r1 : byteAt (octets X.val) (p.val + 1) = len8.toNat := by
            have := rd 1 (by simp); simpa [byteAt] using this
          have head := clear _ (List.mem_cons_self ..)
          have l4 : kind.toNat = 68 → 4 ≤ len8.toNat := by
            intro h68
            by_contra small
            simp [ipv4OptionErrors, h68, show len8.toNat < 4 by omega] at head
          have hend' : p.val + (2 + data.length) = e.val := by simp at hend; omega
          have hfuel' : 2 + data.length ≤ f + 1 := by simp at hfuel; omega
          -- Whether the engine stamps it, and whether the spec does.
          by_cases st : kind.toNat = 68 ∧ byteAt (kind :: len8 :: data.take (len8.toNat - 2)) 2 = 5
          · have L4 := l4 st.1
            have r2 : byteAt (octets X.val) (p.val + 2) = 5 := by
              have := rd 2 (by simp; omega)
              rw [this, ← st.2]
              cases data with
              | nil => simp at ld; omega
              | cons d0 ds =>
                have : len8.toNat - 2 = (len8.toNat - 3) + 1 := by omega
                simp [byteAt, this]
            have nb : b = true := by
              rw [hbv, r0, r2, r1, st.1]; simp; omega
            simp only [nb, ↓reduceIte]
            have hX1 : octets X.val = Y ++ (kind :: len8 :: data.take (len8.toNat - 2)) ++
                (data.drop (len8.toNat - 2) ++ T) := by
              rw [hX, hR]; simp only [List.append_assoc]
            have sp := stamp_fresh_spec X p now me Y _ _ hX1 hY (by simp [byteAt, st.1])
              (by rw [ol]; simp [byteAt]) (by omega) st.2 (by omega)
            obtain ⟨X1, hX1', hpost1⟩ := ok_of_spec sp
            rw [hX1', bind_ok]
            obtain ⟨keepL, keepB⟩ := reflect_keeps now.val (a4 me) _ (by simp [byteAt, st.1])
              (by rw [ol]; simp [byteAt]) (by omega) st.2 (length_a4 me)
            have s0 : byteAt (octets X1.val) p.val = 68 := by
              rw [hpost1, ← hY, show Y.length = Y.length + 0 from rfl,
                byteAt_mid _ _ _ _ (by rw [keepL]; omega), keepB 0 (by omega)]
              simp [byteAt, st.1]
            have s1 : byteAt (octets X1.val) (p.val + 1) = len8.toNat := by
              rw [hpost1, ← hY, byteAt_mid _ _ _ _ (by rw [keepL]; omega), keepB 1 (by omega)]
              simp [byteAt]
            obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step (h := X1.to_slice) e p
              (by simp at hend; omega))
            rw [Array.val_to_slice] at ha1v
            simp only [endNat, s0, s1, show ¬ (68 = 0) by decide, show ¬ (68 = 1) by decide,
              ↓reduceIte, show ¬ len8.toNat < 2 by omega] at ha1v
            have post := ih (data.drop (len8.toNat - 2)).length (by simp at hn ⊢; omega) X1 a1
              (Y ++ IpSpec.reflectOption4 now.val (a4 me) (kind :: len8 :: data.take (len8.toNat - 2)))
              (data.drop (len8.toNat - 2)) T f rfl (by rw [hpost1]; simp)
              (by simp [keepL, hY, ha1v]; omega) (by simp [ha1v]; omega)
              (by simp; omega) (by rw [ha1v]; exact framed)
              (fun item mem => clear item (List.mem_cons_of_mem _ (by rw [ha1v] at mem; exact mem)))
            obtain ⟨X', hX', hpost⟩ := ok_of_spec post
            rw [ha1, bind_ok, hX', WP.spec_ok, hpost]
            simp [IpSpec.stampArea, st.1, st.2]
          · have nb : b = false := by
              rw [hbv, r0, r1]
              simp only [decide_eq_false_iff_not, not_and]
              intro h68 h5
              exact absurd ⟨h68, by
                have := rd 2 (by simp; omega)
                rw [h5] at this
                rw [this]
                cases data with
                | nil => simp at ld; have := l4 h68; omega
                | cons d0 ds =>
                  have := l4 h68
                  have e : len8.toNat - 2 = (len8.toNat - 3) + 1 := by omega
                  simp [byteAt, e]⟩ st
            simp only [nb, Bool.false_eq_true, ↓reduceIte, bind_ok]
            obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step (h := X.to_slice) e p
              (by simp at hend; omega))
            rw [tv] at ha1v
            simp only [endNat, r0, r1, k0, k1, ↓reduceIte, show ¬ len8.toNat < 2 by omega] at ha1v
            have post := ih (data.drop (len8.toNat - 2)).length (by simp at hn ⊢; omega) X a1
              (Y ++ (kind :: len8 :: data.take (len8.toNat - 2)))
              (data.drop (len8.toNat - 2)) T f rfl (by rw [hX, hR]; simp only [List.append_assoc])
              (by simp [hY, ha1v]; omega) (by simp [ha1v]; omega)
              (by simp; omega) (by rw [ha1v]; exact framed)
              (fun item mem => clear item (List.mem_cons_of_mem _ (by rw [ha1v] at mem; exact mem)))
            obtain ⟨X', hX', hpost⟩ := ok_of_spec post
            rw [ha1, bind_ok, hX', WP.spec_ok, hpost]
            have st' : ¬ (kind.toNat = 68 ∧ byteAt (kind :: len8 :: List.take (len8.toNat - 2) data) 2 = 5) :=
              st
            simp only [IpSpec.stampArea, k0, k1, ↓reduceIte, Option.isSome_some, true_or,
              Bool.true_eq_false, false_or]
            rw [ite_no (by simpa using st')]
            simp

/-- The requested options zero padded to the 32-bit boundary (`IpSpec.paddedOptions4`). -/
def padArea (A : List UInt8) : List UInt8 :=
  A ++ List.replicate (4 * ((A.length + 3) / 4) - A.length) 0

theorem padArea_length (A : List UInt8) : (padArea A).length = 4 * ((A.length + 3) / 4) := by
  simp [padArea]; omega

/-- `pad_options4` on at most 40 octets: the header ends at
`20 + 4 * ceil(len / 4)`, and from octet 20 it holds the padded area
(`IpSpec.paddedOptions4`); the octets before 20 and after the end are as they
were. -/
theorem pad_options4_spec (out : Array U8 72#usize) (asked : Slice U8) (h40 : asked.length ≤ 40) :
    ∃ e out', options.pad_options4 out asked = ok (e, out') ∧
      e.val = 20 + 4 * ((asked.length + 3) / 4) ∧
      octets out'.val = (octets out.val).take 20 ++ padArea (octets asked.val) ++
        (octets out.val).drop e.val := by
  have lv : (Slice.len asked).val = asked.length := Slice.len_val asked
  have al : (octets asked.val).length = asked.length := octets_length _
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (UScalar.div_ceil.spec (Slice.len asked) 4#usize (by simp))
  have qv : q.val = (asked.length + 3) / 4 := by
    rw [hqv, Nat.ceilDiv_eq_add_pred_div, lv]; rfl
  obtain ⟨q4, hq4, hq4v⟩ := ok_of_spec (Usize.mul_spec (x := q) (y := 4#usize) (by scalar_tac))
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := 20#usize) (y := q4) (by scalar_tac))
  have ev : e.val = 20 + 4 * ((asked.length + 3) / 4) := by
    simp at hev hq4v; rw [hev, hq4v, qv]; ring
  have L0 : (octets out.val).length = 72 := by simp [octets]
  obtain ⟨out1, h1, h1v⟩ := ok_of_spec (loop0_spec asked e (by omega) (by omega) (octets out.val) L0
    _ out 0#usize rfl (by simp) (by simp [padded]))
  rw [padded_eq _ _ (by rw [al]; omega), al, show e.val - 20 = 4 * ((asked.length + 3) / 4) by omega]
    at h1v
  refine ⟨e, out1, ?_, ev, ?_⟩
  · unfold options.pad_options4
    simp only [core.num.Usize.div_ceil, hq, hq4, he, h1, bind_ok]
  · rw [h1v, padArea, al]

/-- `put_options4` on options of at most 40 octets whose padded area frames
and breaks no rule in sender mode: the header ends at `20 + 4 * ceil(len / 4)`,
and from octet 20 it holds the padded area stamped as `stampArea` with `fresh`
stamps it (`wireOptions4`); the octets before 20 and after the end are as they
were. -/
theorem put_options4_spec (out : Array U8 72#usize) (asked : Slice U8) (now : U64) (me : U32)
    (h40 : asked.length ≤ 40)
    (framed : (frameIpv4Options 20 (padArea (octets asked.val))).error = none)
    (clear : ∀ item ∈ (frameIpv4Options 20 (padArea (octets asked.val))).items,
      ipv4OptionErrors item.1 item.2 true = []) :
    ∃ e out', options.put_options4 out asked now me = ok (e, out') ∧
      e.val = 20 + 4 * ((asked.length + 3) / 4) ∧
      octets out'.val = (octets out.val).take 20 ++
        IpSpec.stampArea now.val (some (a4 me)) true (padArea (octets asked.val)).length
          (padArea (octets asked.val)) ++
        (octets out.val).drop e.val := by
  obtain ⟨e, out1, h1, ev, h1v⟩ := pad_options4_spec out asked h40
  have pl : (padArea (octets asked.val)).length = 4 * ((asked.length + 3) / 4) := by
    rw [padArea_length, octets_length]
  obtain ⟨out2, h2, h2v⟩ := ok_of_spec (loop1_spec now me e (by omega) _ out1
    20#usize ((octets out.val).take 20) (padArea (octets asked.val)) ((octets out.val).drop e.val)
    _ rfl h1v (by simp [octets]) (by rw [pl, ev]; simp) le_rfl framed clear)
  refine ⟨e, out2, ?_, ev, h2v⟩
  unfold options.put_options4
  simp [h1, h2]

end Loops

end IpRust

#print axioms IpRust.stamp_fresh_spec
#print axioms IpRust.loop0_spec
#print axioms IpRust.loop1_spec
#print axioms IpRust.pad_options4_spec
#print axioms IpRust.put_options4_spec
