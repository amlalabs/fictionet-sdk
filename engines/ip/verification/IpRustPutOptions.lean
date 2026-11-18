import IpRustStamp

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

theorem octet_eq (b : U8) : octet b = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  rw [octet_toNat]
  have := b.hBounds
  simp at this ⊢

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

/-- `be32` reads four octets as one number, most significant first
(`FictionetSpec.Ip.beNat`); a position past the end reads as zero. -/
theorem be32_val (p : Slice U8) (i : Usize) (hi : i.val ≤ 64) :
    wire.be32 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 16777216 +
      byteAt (octets p.val) (i.val + 1) * 65536 + byteAt (octets p.val) (i.val + 2) * 256 +
      byteAt (octets p.val) (i.val + 3) ⦄ := by
  unfold wire.be32
  step*
  have h1 := i1.hBounds; have h3 := i3.hBounds; have h5 := i5.hBounds; have h7 := i7.hBounds
  simp only [UScalar.val_or]
  rw [i12_post, UScalar.val_or, i10_post, UScalar.val_or, i8_post, i9_post, i11_post,
    a_post, b_post, c_post, d_post, cast8_32, cast8_32, cast8_32, cast8_32,
    small_shift _ _ (by simpa using h1) (by omega), small_shift _ _ (by simpa using h3) (by omega),
    small_shift _ _ (by simpa using h5) (by omega),
    bytes4_or _ _ _ _ (by simpa using h3) (by simpa using h5) (by simpa using h7),
    i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post]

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
  simp_all [u_eq]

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
  unfold options.stamp_fresh
  step*
  all_goals
    have e1 : i1.val = o.length := by
      rw [i1_post, val_of_octets _ _ (by omega), i_post, rd 1 (by omega), hl]
    have eL : len.val = o.length := by
      rw [len_post, UScalar.cast_val_eq, e1]; have := i1.hBounds; simp at this ⊢; omega
    have e3 : flags.val = byteAt o 3 := by
      rw [flags_post, val_of_octets _ _ (by omega), i2_post, rd 3 (by omega)]
  all_goals try (simp only [u_eq] at *; omega)
  all_goals done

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
      options.put_options4_loop0 X asked e k ⦃ X' =>
        octets X'.val = L0.take 20 ++ padded (octets asked.val) (e.val - 20) ++ L0.drop e.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X k hn hk hX
  unfold options.put_options4_loop0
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
    rw [List.set_eq_take_append_cons_drop (by omega)]
    simp [List.drop_drop, Nat.add_comm, Nat.add_left_comm]
  · have stop : ¬ k < i := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp only [stop, ↓reduceIte, WP.spec_ok]
    have : k.val = e.val - 20 := by simp at hiv; omega
    rw [hX, this, show 20 + (e.val - 20) = e.val by omega]

/-- The options from header offset `at` (`R`), framed with no error and
breaking no rule in sender mode, are stamped by the second loop as
`stampArea` with `fresh` stamps them; what lies before and after is kept. -/
theorem loop1_spec (now : U64) (me : U32) (len : Usize) (hlen : len.val ≤ 40) :
    ∀ n (X : Array U8 72#usize) (p : Usize) (Y R T : List UInt8) (fuel : Nat),
      R.length = n → octets X.val = Y ++ R ++ T → Y.length = p.val →
      p.val + R.length = 20 + len.val → R.length ≤ fuel →
      (frameIpv4Options p.val R).error = none →
      (∀ item ∈ (frameIpv4Options p.val R).items, ipv4OptionErrors item.1 item.2 true = []) →
      options.put_options4_loop1 X now me len p ⦃ X' =>
        octets X'.val = Y ++ IpSpec.stampArea now.val (some (a4 me)) true fuel R ++ T ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X p Y R T fuel hn hX hY hend hfuel framed clear
  have L : (octets X.val).length = 72 := by simp [octets]
  unfold options.put_options4_loop1
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := 20#usize) (y := len) (by scalar_tac))
  simp at hiv
  simp only [hi, bind_ok, full_slice]
  done

end Loops

end IpRust
