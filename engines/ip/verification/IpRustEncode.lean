import IpRustCharge
import IpRustLinks
import CodecMeaning.Checksum
import IpIcmpEncodable

/-! # The ICMP header the engine writes is the spec's encoding

`icmp_header` writes a waiting message's 8-octet ICMP header: type, code,
the Internet checksum of the whole message (behind the IPv6 pseudo-header,
RFC 4443 2.3) and the second word. `icmp_header_spec`: the header followed
by the message's data is an encoding the spec accepts for the message
(`IpSpec.IcmpEncoded`). `request_of` hands that encoding up when the message
has no route (`Transition.emitIcmpNoRoute`); the sending transitions use the
same encoding. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-! ## Octets placed big-endian -/

/-- `out'` is `out` with the `n` octets from `at_` holding `v` big-endian
(`v` taken modulo `256 ^ n`). -/
def Put (out out' : List U8) (at_ n v : Nat) : Prop :=
  ∀ i, (out'[i]?).map UScalar.val =
    if at_ ≤ i ∧ i < at_ + n then some (v / 256 ^ (at_ + n - 1 - i) % 256)
    else (out[i]?).map UScalar.val

theorem byte_of_mod (x n e : Nat) (h : e < n) :
    x % 256 ^ n / 256 ^ e % 256 = x / 256 ^ e % 256 := by
  have split : 256 ^ n = 256 ^ e * 256 ^ (n - e) := by rw [← pow_add]; congr 1; omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 256 (by omega)

theorem byte_of_div (x n e : Nat) : x / 256 ^ n / 256 ^ e % 256 = x / 256 ^ (n + e) % 256 := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Two placements one after the other place the whole: the first holds the
high `n` octets of `v`, the second the low `m`. -/
theorem Put.append {a b c : List U8} {at_ n m x y v : Nat}
    (h1 : Put a b at_ n x) (h2 : Put b c (at_ + n) m y)
    (ex : x % 256 ^ n = v / 256 ^ m % 256 ^ n) (ey : y % 256 ^ m = v % 256 ^ m) :
    Put a c at_ (n + m) v := by
  intro i
  rw [h2 i, h1 i]
  by_cases lo : at_ + n ≤ i ∧ i < at_ + n + m
  · rw [ite_yes lo, ite_yes (show at_ ≤ i ∧ i < at_ + (n + m) by omega)]
    rw [show at_ + (n + m) - 1 - i = at_ + n + m - 1 - i by omega]
    rw [← byte_of_mod y m _ (by omega), ey, byte_of_mod v m _ (by omega)]
  · rw [ite_no lo]
    by_cases hi : at_ ≤ i ∧ i < at_ + n
    · rw [ite_yes hi, ite_yes (show at_ ≤ i ∧ i < at_ + (n + m) by omega)]
      rw [← byte_of_mod x n _ (by omega), ex, byte_of_mod _ n _ (by omega), byte_of_div]
      congr 4
      omega
    · rw [ite_no hi, ite_no (show ¬ (at_ ≤ i ∧ i < at_ + (n + m)) by omega)]

theorem cast8_val {ty : UScalarTy} (x : UScalar ty) :
    (UScalar.cast .U8 x).val = x.val % 256 := by
  rw [UScalar.cast_val_eq]; rfl

theorem cast16_val {ty : UScalarTy} (x : UScalar ty) :
    (UScalar.cast .U16 x).val = x.val % 65536 := by
  rw [UScalar.cast_val_eq]; rfl

theorem cast32_val {ty : UScalarTy} (x : UScalar ty) :
    (UScalar.cast .U32 x).val = x.val % 4294967296 := by
  rw [UScalar.cast_val_eq]; rfl

theorem shr16 (x : U16) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < 16) :
    ∃ y, x >>> k = ok y ∧ y.val = x.val / 2 ^ k.val.toNat := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec (x := x) (y := k) h0 h1)
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]⟩

theorem shr32 (x : U32) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < 32) :
    ∃ y, x >>> k = ok y ∧ y.val = x.val / 2 ^ k.val.toNat := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec (x := x) (y := k) h0 h1)
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]⟩

theorem shr128 (x : U128) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < 128) :
    ∃ y, x >>> k = ok y ∧ y.val = x.val / 2 ^ k.val.toNat := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (U128.ShiftRight_IScalar_spec (x := x) (y := k) h0 h1)
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]⟩

set_option linter.unusedSimpArgs false in
theorem put16_spec (out : Array U8 72#usize) (at_ : Usize) (v : U16) (h : at_.val + 2 ≤ 72) :
    ∃ out', wire.put16 out at_ v = ok out' ∧ Put out.val out'.val at_.val 2 v.val := by
  unfold wire.put16
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  have iv : i.val = at_.val + 1 := by simpa using hiv
  have lt : i < 72#usize := (UScalar.lt_equiv _ _).mpr (by simp; omega)
  obtain ⟨y, hy, hyv⟩ := shr16 v 8#i32 (by simp) (by simp)
  have yv : y.val = v.val / 256 := by rw [hyv]; rfl
  rw [hi, bind_ok]
  simp only [lt, ↓reduceIte, hy, lift, bind_ok]
  rw [update_ok out at_ _ (by simp; omega), bind_ok, update_ok _ i _ (by simp; omega)]
  refine ⟨_, rfl, fun j => ?_⟩
  have len : out.val.length = 72 := by simp
  rcases (by omega : j = at_.val ∨ j = at_.val + 1 ∨ (j ≠ at_.val ∧ j ≠ at_.val + 1))
    with e | e | ⟨n0, n1⟩
  · subst e
    simp [Array.set_val_eq, List.getElem?_set, len, iv, cast8_val, yv,
      show at_.val + 2 - 1 - at_.val = 1 by omega, show at_.val < 72 by omega]
  · subst e
    simp [Array.set_val_eq, List.getElem?_set, len, iv, cast8_val,
      show at_.val + 2 - 1 - (at_.val + 1) = 0 by omega, show at_.val + 1 < 72 by omega]
  · have n2 : ¬ (at_.val ≤ j ∧ j < at_.val + 2) := by omega
    simp [Array.set_val_eq, List.getElem?_set, iv, n2, Ne.symm n0, Ne.symm n1]

/-- The `n` big-endian octets of `v` set over a list from `at_` place them
(`Put`). -/
theorem put_set_slice (out : Array U8 72#usize) (at_ : Usize) (n v : Nat) (src : List U8)
    (hsrc : src = Wire.beBytes n v) (fits : at_.val + n ≤ 72) :
    Put out.val (out.val.setSlice! at_.val src) at_.val n v := by
  intro j
  have len : out.val.length = 72 := by simp
  have sl : src.length = n := by rw [hsrc]; exact Wire.length_beBytes n v
  by_cases hj : at_.val ≤ j ∧ j < at_.val + n
  · rw [ite_yes hj, List.setSlice!_getElem?_middle _ _ _ _ ⟨hj.1, by omega, by omega⟩, hsrc,
      Wire.beBytes_getElem? n v (j - at_.val) (by omega)]
    simp only [Option.map_some, Wire.byte_val]
    rw [show n - 1 - (j - at_.val) = at_.val + n - 1 - j by omega]
  · rw [ite_no hj, List.setSlice!_getElem?_same _ _ _ _ (by omega)]

theorem put32_spec (out : Array U8 72#usize) (at_ : Usize) (v : U32) (h : at_.val + 4 ≤ 72) :
    ∃ out', wire.put32 out at_ v = ok out' ∧ Put out.val out'.val at_.val 4 v.val := by
  unfold wire.put32
  have small : at_ ≤ 68#usize := (UScalar.le_equiv _ _).mpr (by simp; omega)
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 4#usize) (by scalar_tac))
  have iv : i.val = at_.val + 4 := by simpa using hiv
  obtain ⟨⟨s, back⟩, hp, pv⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step out
    { start := at_, «end» := i } ((UScalar.le_equiv _ _).mpr (by simp [iv]))
    (by simp [iv]; omega))
  obtain ⟨-, sl, bv⟩ := pv
  have srcv : (Array.to_slice (core.num.U32.to_be_bytes v)).val = Wire.beBytes 4 v.val := by
    rw [Array.val_to_slice]
    exact CodecMeaning.u32_to_be_bytes v
  obtain ⟨c, hc, cv⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    s (Array.to_slice (core.num.U32.to_be_bytes v)) (by rw [sl, iv, Slice.length, srcv, Wire.length_beBytes]; simp))
  simp only [small, ↓reduceIte, hi, bind_ok, hp, lift]
  simp only [hc, bind_ok, uncurry_apply_pair]
  refine ⟨_, rfl, ?_⟩
  rw [bv, cv, srcv]
  exact put_set_slice out at_ 4 v.val _ rfl h

theorem put128_spec (out : Array U8 72#usize) (at_ : Usize) (v : U128) (h : at_.val + 16 ≤ 72) :
    ∃ out', wire.put128 out at_ v = ok out' ∧ Put out.val out'.val at_.val 16 v.val := by
  unfold wire.put128
  have small : at_ ≤ 56#usize := (UScalar.le_equiv _ _).mpr (by simp; omega)
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 16#usize) (by scalar_tac))
  have iv : i.val = at_.val + 16 := by simpa using hiv
  obtain ⟨⟨s, back⟩, hp, pv⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step out
    { start := at_, «end» := i } ((UScalar.le_equiv _ _).mpr (by simp [iv]))
    (by simp [iv]; omega))
  obtain ⟨-, sl, bv⟩ := pv
  have srcv : (Array.to_slice (core.num.U128.to_be_bytes v)).val = Wire.beBytes 16 v.val := by
    rw [Array.val_to_slice]
    exact CodecMeaning.u128_to_be_bytes v
  obtain ⟨c, hc, cv⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    s (Array.to_slice (core.num.U128.to_be_bytes v)) (by rw [sl, iv, Slice.length, srcv, Wire.length_beBytes]; simp))
  simp only [small, ↓reduceIte, hi, bind_ok, hp, lift]
  simp only [hc, bind_ok, uncurry_apply_pair]
  refine ⟨_, rfl, ?_⟩
  rw [bv, cv, srcv]
  exact put_set_slice out at_ 16 v.val _ rfl h

/-! ## Octets as the spec reads them -/

theorem octet_eq (b : U8) : octet b = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have : b.val < 256 := by scalar_tac
  simp [octet, Nat.mod_eq_of_lt this]

theorem toWire_octets (l : List U8) : FictionetSpec.Ip.toWire (octets l) = l := by
  simp only [FictionetSpec.Ip.toWire, octets, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro b _
  rfl

theorem octets_getElem? (l : List U8) (i : Nat) :
    (octets l)[i]? = ((l[i]?).map UScalar.val).map UInt8.ofNat := by
  simp only [octets, List.getElem?_map, Option.map_map]
  congr 1
  funext b
  exact octet_eq b

theorem natBytes_getElem? (n x i : Nat) :
    (FictionetSpec.Ip.natBytes n x)[i]? =
      if i < n then some (UInt8.ofNat (x / 256 ^ (n - 1 - i) % 256)) else none := by
  by_cases h : i < n <;> simp [FictionetSpec.Ip.natBytes, h]

theorem natBytes_mod (n x : Nat) :
    FictionetSpec.Ip.natBytes n (x % 256 ^ n) = FictionetSpec.Ip.natBytes n x := by
  apply List.ext_getElem?
  intro i
  rw [natBytes_getElem?, natBytes_getElem?]
  by_cases h : i < n
  · rw [ite_yes h, ite_yes h, byte_of_mod x n _ (by omega)]
  · rw [ite_no h, ite_no h]

/-- The 40 octets of the IPv6 pseudo-header the engine writes (RFC 8200 8.1,
RFC 4443 2.3): source, destination, upper-layer length, three zeros and the
Next Header 58. -/
theorem natBytes_length (n x : Nat) : (FictionetSpec.Ip.natBytes n x).length = n := by
  simp [FictionetSpec.Ip.natBytes]

set_option linter.unusedSimpArgs false in
theorem pseudo_octets (p0 p1 p2 p3 : Array U8 72#usize) (s d : U128) (z : U32)
    (h0 : p0.val = List.replicate 72 0#u8) (h1 : Put p0.val p1.val 0 16 s.val)
    (h2 : Put p1.val p2.val 16 16 d.val) (h3 : Put p2.val p3.val 32 4 z.val) :
    octets ((p3.set 39#usize 58#u8).val.take 40) =
      a16 s ++ a16 d ++ FictionetSpec.Ip.natBytes 4 z.val ++ [0, 0, 0, 58] := by
  apply List.ext_getElem?
  intro i
  rw [octets_getElem?, List.getElem?_take, Array.set_val_eq, List.getElem?_set]
  have len3 : p3.val.length = 72 := by simp
  simp only [a16, List.getElem?_append, List.length_append, natBytes_length, natBytes_getElem?]
  by_cases hi : i < 40
  · rw [ite_yes hi]
    by_cases e : i = 39
    · subst e
      simp [len3]
    · rw [ite_no (show ¬ (39#usize).val = i by simp; omega), h3 i, h2 i, h1 i, h0]
      by_cases a : i < 16
      · simp [a, show i < 32 by omega, show i < 36 by omega, show ¬ (16 ≤ i) by omega,
          show ¬ (32 ≤ i) by omega]
      · by_cases b : i < 32
        · simp [a, b, show i < 36 by omega, show 16 ≤ i by omega, show ¬ (32 ≤ i) by omega,
            show i - 16 < 16 by omega]
          rw [show 15 - (i - 16) = 31 - i by omega]
        · by_cases c : i < 36
          · simp [a, b, c, show 16 ≤ i by omega, show 32 ≤ i by omega,
              show i - 16 - 16 < 4 by omega]
            refine ⟨by omega, ?_⟩
            rw [show 3 - (i - 32) = 35 - i by omega]
          · simp [a, b, c, show i < 72 by omega]
            rcases (by omega : i = 36 ∨ i = 37 ∨ i = 38) with e | e | e <;> subst e <;> rfl
  · rw [ite_no hi]
    simp [show ¬ i < 16 by omega, show ¬ i - 16 < 16 by omega, show ¬ i - 16 - 16 < 4 by omega]
    rw [ite_no (show ¬ i < 36 by omega)]
    exact (List.getElem?_eq_none (by simp; omega)).symm

/-- The four octets of a 32-bit word, big-endian. -/
theorem word_octets (r : U32) (a b c d : U8) (ha : a.val = r.val / 16777216 % 256)
    (hb : b.val = r.val / 65536 % 256) (hc : c.val = r.val / 256 % 256)
    (hd : d.val = r.val % 256) :
    [octet a, octet b, octet c, octet d] = FictionetSpec.Ip.natBytes 4 r.val := by
  simp only [octet_eq, ha, hb, hc, hd, FictionetSpec.Ip.natBytes]
  simp [List.range_succ]

section Encode

variable {B : Type} (bytes : B → List U8)

/-- The IPv6 pseudo-header the engine sums before an ICMPv6 message of
`size` octets (RFC 4443 2.3); none for IPv4. -/
def pseudoOf (o : engine.IcmpOutgoing B) (size : Nat) : List UInt8 :=
  match o.source, o.destination with
  | .V6 s, .V6 d => a16 s ++ a16 d ++ FictionetSpec.Ip.natBytes 4 size ++ [0, 0, 0, 58]
  | _, _ => []

/-- The message's header with its checksum field zero (RFC 792, RFC 4443
2.3: the checksum is computed with that field zero). -/
def zeroHeader (o : engine.IcmpOutgoing B) : List UInt8 :=
  [octet o.message.kind, octet o.message.code, 0, 0] ++
    FictionetSpec.Ip.natBytes 4 o.message.rest.val

/-- What `icmp_header` computes after its first eight writes: the header
with a zero checksum. -/
theorem zero_header_spec (o : engine.IcmpOutgoing B) :
    ∃ r24 r16 r8 : U32, o.message.rest >>> 24#i32 = ok r24 ∧ o.message.rest >>> 16#i32 = ok r16 ∧
      o.message.rest >>> 8#i32 = ok r8 ∧
      octets [o.message.kind, o.message.code, 0#u8, 0#u8, UScalar.cast .U8 r24,
        UScalar.cast .U8 r16, UScalar.cast .U8 r8, UScalar.cast .U8 o.message.rest] =
        zeroHeader o := by
  obtain ⟨r24, h24, v24⟩ := shr32 o.message.rest 24#i32 (by simp) (by simp)
  obtain ⟨r16, h16, v16⟩ := shr32 o.message.rest 16#i32 (by simp) (by simp)
  obtain ⟨r8, h8, v8⟩ := shr32 o.message.rest 8#i32 (by simp) (by simp)
  refine ⟨r24, r16, r8, h24, h16, h8, ?_⟩
  have w := word_octets o.message.rest (UScalar.cast .U8 r24) (UScalar.cast .U8 r16)
    (UScalar.cast .U8 r8) (UScalar.cast .U8 o.message.rest)
    (by rw [cast8_val, v24]; rfl) (by rw [cast8_val, v16]; rfl) (by rw [cast8_val, v8]; rfl)
    (by rw [cast8_val])
  simp only [zeroHeader, ← w, octets, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  rfl

set_option linter.unusedSimpArgs false in
/-- The checksum of the octets `pre`, then the header of eight octets with
a zero checksum, then the data, and the header with the checksum filled in. -/
theorem header_tail {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (data : types.Held B) (hdata : HeldIn bytes data)
    (h6 : Array U8 8#usize) (t1 : fictionet_codec.checksum.Internet) (pre : List U8)
    (hold : CodecMeaning.Holds t1 pre) :
    ∃ v vh : U16,
      v.val = Wire.internetChecksum (pre ++ h6.val ++ FictionetSpec.Ip.toWire (held bytes data)) ∧
      vh.val = v.val / 256 ∧
      (do
        let s ← lift (Array.to_slice h6)
        let (_, sum2) ←
          fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run t1 s
        let s1 ← types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst data
        let (_, sum3) ←
          fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum2 s1
        let value ← fictionet_codec.checksum.Internet.value sum3
        let i8 ← value >>> 8#i32
        let i9 ← lift (UScalar.cast .U8 i8)
        let header7 ← Array.update h6 2#usize i9
        let i10 ← lift (UScalar.cast .U8 value)
        Array.update header7 3#usize i10) =
        ok ((h6.set 2#usize (UScalar.cast .U8 vh)).set 3#usize (UScalar.cast .U8 v)) := by
  obtain ⟨⟨k2, t2⟩, hrun2, -, ht2⟩ := ok_of_spec (CodecMeaning.run_spec t1 (Array.to_slice h6))
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws data hdata
  obtain ⟨⟨k3, t3⟩, hrun3, -, ht3⟩ := ok_of_spec (CodecMeaning.run_spec t2 sl)
  have hold3 : CodecMeaning.Holds t3 (pre ++ h6.val ++ sl.val) := by
    simp only at ht2 ht3
    rw [ht3, ht2, Array.val_to_slice]
    exact CodecMeaning.holds_foldl _ _ _ (CodecMeaning.holds_foldl _ _ _ hold)
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (CodecMeaning.value_holds t3 _ hold3)
  obtain ⟨vh, hvh, hvhv⟩ := shr16 v 8#i32 (by simp) (by simp)
  refine ⟨v, vh, ?_, by rw [hvhv]; rfl, ?_⟩
  · rw [hvv, ← hslv, toWire_octets]
  · simp [lift, hrun2, hsl, hrun3, hv, hvh, update_ok (n := 8#usize) _ 2#usize _ (by simp),
      update_ok (n := 8#usize) _ 3#usize _ (by simp)]

theorem toWire_append (a b : List UInt8) :
    FictionetSpec.Ip.toWire (a ++ b) = FictionetSpec.Ip.toWire a ++ FictionetSpec.Ip.toWire b := by
  simp [FictionetSpec.Ip.toWire]

theorem pair_ok {α β γ : Type} (a : α) (b : β) (f : β → Result γ) :
    (do let (_, x) ← (ok (a, b) : Result (α × β)); f x) = f b := by
  simp

theorem holds_slice (t : fictionet_codec.checksum.Internet) (s : Slice U8) :
    ∃ k t', fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run t s =
      ok (k, t') ∧ ∀ pre, CodecMeaning.Holds t pre → CodecMeaning.Holds t' (pre ++ s.val) := by
  obtain ⟨⟨k, t'⟩, hrun, -, ht⟩ := ok_of_spec (CodecMeaning.run_spec t s)
  refine ⟨k, t', hrun, fun pre hold => ?_⟩
  simp only at ht
  rw [ht]
  exact CodecMeaning.holds_foldl _ _ _ hold

set_option linter.unusedSimpArgs false in
/-- `icmp_header` writes type, code, the Internet checksum of the
pseudo-header (IPv6), the header with a zero checksum and the data, and the
second word. -/
theorem icmp_header_ok {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (o : engine.IcmpOutgoing B)
    (inside : OutgoingIn bytes o) :
    ∃ h : Array U8 8#usize, send.icmp_header inst.coreconvertAsRefSelfSliceU8Inst o = ok h ∧
      ∃ v : U16, v.val = Wire.internetChecksum (FictionetSpec.Ip.toWire
          (pseudoOf o (8 + (held bytes o.message.data).length) ++ zeroHeader o ++
            held bytes o.message.data)) ∧
        octets h.val = [octet o.message.kind, octet o.message.code, UInt8.ofNat (v.val / 256),
          UInt8.ofNat (v.val % 256)] ++ FictionetSpec.Ip.natBytes 4 o.message.rest.val := by
  obtain ⟨-, hdata, -, -, fam, small⟩ := inside
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data hdata
  have nsmall : n.val + 8 ≤ 2 ^ 32 - 1 := by simp only [maxDraft] at small; omega
  obtain ⟨size, hs, hsv⟩ := ok_of_spec (UScalar.add_spec (x := 8#u64) (y := n) (by scalar_tac))
  have sizev : size.val = 8 + (held bytes o.message.data).length := by
    simp at hsv; omega
  obtain ⟨r24, r16, r8, h24, h16, h8, hz⟩ := zero_header_spec o
  let h6 : Array U8 8#usize := ((((((Array.repeat 8#usize 0#u8).set 0#usize o.message.kind).set
    1#usize o.message.code).set 4#usize (UScalar.cast .U8 r24)).set 5#usize
    (UScalar.cast .U8 r16)).set 6#usize (UScalar.cast .U8 r8)).set 7#usize
    (UScalar.cast .U8 o.message.rest)
  have h6val : h6.val = [o.message.kind, o.message.code, 0#u8, 0#u8, UScalar.cast .U8 r24,
      UScalar.cast .U8 r16, UScalar.cast .U8 r8, UScalar.cast .U8 o.message.rest] := by
    simp [h6, Array.set_val_eq, Array.repeat_val]
  have zero : FictionetSpec.Ip.toWire (zeroHeader o) = h6.val := by
    rw [← hz, toWire_octets, h6val]
  -- The rest of the run, from the state after the pseudo-header.
  have finish : ∀ (t1 : fictionet_codec.checksum.Internet) (pre : List U8),
      CodecMeaning.Holds t1 pre →
      octets pre = pseudoOf o (8 + (held bytes o.message.data).length) →
      ∃ v vh : U16, v.val = Wire.internetChecksum (FictionetSpec.Ip.toWire
          (pseudoOf o (8 + (held bytes o.message.data).length) ++ zeroHeader o ++
            held bytes o.message.data)) ∧
        octets ((h6.set 2#usize (UScalar.cast .U8 vh)).set 3#usize (UScalar.cast .U8 v)).val =
          [octet o.message.kind, octet o.message.code, UInt8.ofNat (v.val / 256),
            UInt8.ofNat (v.val % 256)] ++ FictionetSpec.Ip.natBytes 4 o.message.rest.val ∧
        (do
          let (_, sum2) ←
            fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run t1
              (Array.to_slice h6)
          let s1 ← types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data
          let (_, sum3) ←
            fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum2 s1
          let value ← fictionet_codec.checksum.Internet.value sum3
          let i8 ← value >>> 8#i32
          let header7 ← Array.update h6 2#usize (UScalar.cast .U8 i8)
          Array.update header7 3#usize (UScalar.cast .U8 value)) =
          ok ((h6.set 2#usize (UScalar.cast .U8 vh)).set 3#usize (UScalar.cast .U8 v)) := by
    intro t1 pre hold hpre
    obtain ⟨v, vh, hv, hvh, run⟩ := header_tail bytes laws o.message.data hdata h6 t1 pre hold
    simp only [lift, bind_ok] at run
    refine ⟨v, vh, ?_, ?_, run⟩
    · rw [hv, toWire_append, toWire_append, ← hpre, toWire_octets, zero]
    · have hz' := hz
      simp only [zeroHeader, octets, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq] at hz'
      obtain ⟨-, -, -, -, rest⟩ := hz'
      rw [← rest]
      have : v.val < 65536 := by scalar_tac
      simp [Array.set_val_eq, h6val, octets, octet_eq, cast8_val, hvh,
        Nat.mod_eq_of_lt (show v.val / 256 < 256 by omega)]
  unfold send.icmp_header
  rw [hn, bind_ok, hs, bind_ok]
  simp only [lift, bind_ok, h24, h16, h8, update_ok (n := 8#usize) _ 0#usize _ (by simp),
    update_ok (n := 8#usize) _ 1#usize _ (by simp), update_ok (n := 8#usize) _ 4#usize _ (by simp),
    update_ok (n := 8#usize) _ 5#usize _ (by simp), update_ok (n := 8#usize) _ 6#usize _ (by simp),
    update_ok (n := 8#usize) _ 7#usize _ (by simp), CodecMeaning.new_spec]
  cases hsrc : o.source with
  | V4 a =>
    cases hdst : o.destination with
    | V6 d => simp [isV6, hsrc, hdst] at fam
    | V4 b =>
      obtain ⟨v, vh, hv, hoct, run⟩ := finish _ [] CodecMeaning.holds_new
        (by simp [pseudoOf, hsrc, hdst, octets])
      simp only [bind_ok]
      exact ⟨_, run, v, hv, hoct⟩
  | V6 s =>
    cases hdst : o.destination with
    | V4 b => simp [isV6, hsrc, hdst] at fam
    | V6 d =>
      obtain ⟨p1, hp1, P1⟩ := put128_spec (Array.repeat 72#usize 0#u8) 0#usize s (by simp)
      obtain ⟨p2, hp2, P2⟩ := put128_spec p1 16#usize d (by simp)
      obtain ⟨p3, hp3, P3⟩ := put32_spec p2 32#usize (UScalar.cast .U32 size) (by simp)
      have hp4 := update_ok (n := 72#usize) p3 39#usize 58#u8 (by simp)
      obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 40#usize }
          (p3.set 39#usize 58#u8).to_slice (by simp))
      obtain ⟨k, t1, hrun1, hold1⟩ := holds_slice { sum := 0#u16, odd := none } s1
      have pre : octets s1.val = pseudoOf o (8 + (held bytes o.message.data).length) := by
        have ps := pseudo_octets (Array.repeat 72#usize 0#u8) p1 p2 p3 s d
          (UScalar.cast .U32 size) (by simp [Array.repeat_val]) (by simpa using P1)
          (by simpa using P2) (by simpa using P3)
        have nm := natBytes_mod 4 size.val
        rw [cast32_val] at ps
        norm_num at nm
        rw [nm, sizev] at ps
        rw [hs1v.1, Array.val_to_slice]
        simp only [pseudoOf, hsrc, hdst]
        simpa [List.slice] using ps
      obtain ⟨v, vh, hv, hoct, run⟩ := finish t1 s1.val
        (by simpa using hold1 [] CodecMeaning.holds_new) pre
      simp only [bind_ok, hp1, hp2, hp3, hp4, Array.index_SliceIndexRangeToUsizeSlice, hs1]
      rw [hrun1, pair_ok, bind_ok]
      exact ⟨_, run, v, hv, hoct⟩

/-! ## The header and data are the spec's encoding -/

/-- The ICMP parsers read no octet of the checksum field. -/
theorem icmp4Message_checksum (a b x y : UInt8) (t : List UInt8) :
    IpSpec.icmp4Message (a :: b :: x :: y :: t) = IpSpec.icmp4Message (a :: b :: 0 :: 0 :: t) := by
  simp [IpSpec.icmp4Message, FictionetSpec.Ip.byteAt, FictionetSpec.Ip.be16,
    FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ]

theorem icmp6Message_checksum (a b x y : UInt8) (t : List UInt8) :
    IpSpec.icmp6Message (a :: b :: x :: y :: t) = IpSpec.icmp6Message (a :: b :: 0 :: 0 :: t) := by
  simp [IpSpec.icmp6Message, FictionetSpec.Ip.byteAt, FictionetSpec.Ip.be16,
    FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ]

set_option linter.unusedSimpArgs false in
theorem be16_checksum (a b : UInt8) (v : Nat) (h : v < 65536) (t : List UInt8) :
    FictionetSpec.Ip.be16 (a :: b :: UInt8.ofNat (v / 256) :: UInt8.ofNat (v % 256) :: t) 2 = v := by
  simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, FictionetSpec.Ip.byteAt, List.range_succ,
    UInt8.toNat_ofNat]
  omega

set_option linter.unusedSimpArgs false in
theorem be32_rest (a b x y : UInt8) (r : Nat) (h : r < 4294967296) (t : List UInt8) :
    FictionetSpec.Ip.be32 (a :: b :: x :: y :: (FictionetSpec.Ip.natBytes 4 r ++ t)) 4 = r := by
  simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, FictionetSpec.Ip.byteAt, List.range_succ,
    FictionetSpec.Ip.natBytes]
  omega

set_option linter.unusedSimpArgs false in
theorem be16_rest (a b x y : UInt8) (r : Nat) (t : List UInt8) :
    FictionetSpec.Ip.be16 (a :: b :: x :: y :: (FictionetSpec.Ip.natBytes 4 r ++ t)) 4 =
      r / 65536 % 65536 := by
  simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, FictionetSpec.Ip.byteAt, List.range_succ,
    FictionetSpec.Ip.natBytes]
  omega

theorem slice_rest (a b x y : UInt8) (r : Nat) (h : r % 16777216 = 0) (t : List UInt8) :
    FictionetSpec.Ip.slice (a :: b :: x :: y :: (FictionetSpec.Ip.natBytes 4 r ++ t)) 5 3 =
      [0, 0, 0] := by
  simp [FictionetSpec.Ip.slice, FictionetSpec.Ip.natBytes, List.range_succ]
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp [UInt8.toNat_ofNat] <;> omega

theorem byteAt_kind (k c x y : U8) (t : List UInt8) :
    FictionetSpec.Ip.byteAt (octet k :: octet c :: octet x :: octet y :: t) 0 = k.val := by
  have : k.val < 256 := by scalar_tac
  simp [FictionetSpec.Ip.byteAt, octet_eq, Nat.mod_eq_of_lt this]

theorem overwrite_checksum (a b x y : UInt8) (t : List UInt8) :
    FictionetSpec.Ip.overwrite (a :: b :: x :: y :: t) 2 [0, 0] = a :: b :: 0 :: 0 :: t := by
  simp [FictionetSpec.Ip.overwrite]

theorem outgoing_ipv6 (o : engine.IcmpOutgoing B) :
    (outgoing bytes o).ipv6 = isV6 o.destination := by
  cases h : isV6 o.destination <;> simp [outgoing, message, IpSpec.IcmpOutgoing.ipv6, h]

set_option linter.unusedSimpArgs false in
/-- `icmp_header` followed by the message's data is an encoding the spec
accepts for the waiting message (`IpSpec.IcmpEncoded`): at least eight
octets, the message the protocol reads from them, the Internet checksum over
them with the checksum field zero (behind the pseudo-header for ICMPv6), and
the reserved octets zero. -/
theorem icmp_header_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (o : engine.IcmpOutgoing B) (inside : OutgoingIn bytes o) :
    ∃ h : Array U8 8#usize, send.icmp_header inst.coreconvertAsRefSelfSliceU8Inst o = ok h ∧
      IpSpec.IcmpEncoded (outgoing bytes o) (octets h.val ++ held bytes o.message.data) := by
  obtain ⟨h, run, v, hv, hoct⟩ := icmp_header_ok bytes laws o inside
  obtain ⟨-, -, kind, rest, fam, -⟩ := inside
  refine ⟨h, run, ?_⟩
  have v16 : v.val < 65536 := by scalar_tac
  have r32 : o.message.rest.val < 4294967296 := by scalar_tac
  -- The payload, octet by octet.
  have nb : FictionetSpec.Ip.natBytes 4 o.message.rest.val =
      FictionetSpec.Ip.natBytes 4 o.message.rest.val := rfl
  rw [hoct]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have kindAt := byteAt_kind o.message.kind o.message.code o.message.kind o.message.kind
  unfold IpSpec.IcmpEncoded
  refine ⟨by simp [natBytes_length], ?_, ?_, ?_⟩
  · -- The message the protocol reads.
    cases hd : isV6 o.destination <;>
      simp only [outgoing, message, hd, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, List.append_assoc]
    · exact icmp4Message_checksum _ _ _ _ _
    · exact icmp6Message_checksum _ _ _ _ _
  · -- The checksum.
    rw [be16_checksum _ _ _ v16, hv]
    congr 1
    simp only [IpSpec.Control.checksumBytes, outgoing_ipv6, overwrite_checksum]
    have len : (FictionetSpec.Ip.natBytes 4 o.message.rest.val).length = 4 := natBytes_length 4 _
    have blen : (octet o.message.kind :: octet o.message.code :: 0 :: 0 ::
        (FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data)).length =
        8 + (held bytes o.message.data).length := by
      simp [len]; omega
    cases hs : o.source <;> cases hd : o.destination <;> simp [isV6, hs, hd] at fam
    · simp [pseudoOf, zeroHeader, hs, hd, isV6, outgoing, addr, IpSpec.Control.bytes]
    · simp only [pseudoOf, zeroHeader, hs, hd, isV6, outgoing, addr, IpSpec.Control.source,
        IpSpec.Control.destination, IpSpec.Control.bytes, ↓reduceIte,
        List.cons_append, List.nil_append, List.append_assoc, List.length_cons, blen]
  · -- The reserved octets.
    have ipv6 := outgoing_ipv6 bytes o
    rw [ipv6]
    have k0 : FictionetSpec.Ip.byteAt (octet o.message.kind :: octet o.message.code ::
        UInt8.ofNat (v.val / 256) :: UInt8.ofNat (v.val % 256) ::
        (FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data)) 0 =
        o.message.kind.val := by
      have : o.message.kind.val < 256 := by scalar_tac
      simp [FictionetSpec.Ip.byteAt, octet_eq, UInt8.toNat_ofNat, Nat.mod_eq_of_lt this]
    unfold QueuedKind at kind
    unfold RestOk at rest
    cases hd : isV6 o.destination <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at kind rest ⊢
    · obtain ⟨r3, r11, r12⟩ := rest
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [k0] at e
        have c := r3 e
        split at c
        · rename_i c4
          have c4' : FictionetSpec.Ip.byteAt (octet o.message.kind :: octet o.message.code ::
              UInt8.ofNat (v.val / 256) :: UInt8.ofNat (v.val % 256) ::
              (FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data)) 1 = 4 := by
            have : o.message.code.val < 256 := by scalar_tac
            simp [FictionetSpec.Ip.byteAt, octet_eq, UInt8.toNat_ofNat, Nat.mod_eq_of_lt this, c4]
          rw [ite_yes c4', be16_rest]
          omega
        · rename_i c4
          have c4' : ¬ FictionetSpec.Ip.byteAt (octet o.message.kind :: octet o.message.code ::
              UInt8.ofNat (v.val / 256) :: UInt8.ofNat (v.val % 256) ::
              (FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data)) 1 = 4 := by
            have : o.message.code.val < 256 := by scalar_tac
            simp [FictionetSpec.Ip.byteAt, octet_eq, UInt8.toNat_ofNat, Nat.mod_eq_of_lt this, c4]
          rw [ite_no c4', be32_rest _ _ _ _ _ r32, c]
      · rw [k0] at e
        rw [be32_rest _ _ _ _ _ r32, r11 e]
      · rw [k0] at e
        exact slice_rest _ _ _ _ _ (r12 e) _
    · obtain ⟨r2, r13⟩ := rest
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [k0] at e
        have : o.message.code.val < 256 := by scalar_tac
        simp [FictionetSpec.Ip.byteAt, octet_eq, UInt8.toNat_ofNat, Nat.mod_eq_of_lt this, r2 e]
      · rw [k0] at e
        rw [be32_rest _ _ _ _ _ r32, r13 e]

/-! ## The request a refused ICMP message stands for -/

theorem held_clone {Draft : Type} {inst : buffer.Buffer B Draft} {draft : Draft → List U8}
    (laws : BufferLaws bytes inst draft) (h : types.Held B) :
    ∃ h', types.Held.Insts.CoreCloneClone.clone inst.corecloneCloneInst h = ok h' ∧
      held bytes h' = held bytes h ∧ (HeldIn bytes h → HeldIn bytes h') := by
  obtain ⟨b', hb, hbv⟩ := laws.clone h.buf
  unfold types.Held.Insts.CoreCloneClone.clone
  refine ⟨{ buf := b', span := h.span }, ?_, ?_, ?_⟩
  · simp [hb, fictionet_codec.parse.Span.Insts.CoreCloneClone.clone]
  · simp [held, hbv]
  · intro hin; unfold HeldIn at hin ⊢; simp only [hbv]; exact hin

set_option linter.unusedSimpArgs false in
/-- `request_of` is the spec's refused request (`Transition.emitIcmpNoRoute`):
the message's request, whose payload is the encoded message, an encoding the
spec accepts for it (`IpSpec.IcmpEncoded`). -/
theorem request_of_spec {Draft : Type} {inst : buffer.Buffer B Draft} {draft : Draft → List U8}
    (laws : BufferLaws bytes inst draft) (o : engine.IcmpOutgoing B)
    (inside : OutgoingIn bytes o) :
    ∃ r, send.request_of inst o = ok r ∧ ∃ payload,
      IpSpec.IcmpEncoded (outgoing bytes o) payload ∧
      send bytes r = (outgoing bytes o).request payload ∧ SendIn bytes r := by
  obtain ⟨h, hh, enc⟩ := icmp_header_spec bytes laws o inside
  obtain ⟨hopt, hdata, -, -, -, small⟩ := inside
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws o.message.data hdata
  have slen : sl.length = (held bytes o.message.data).length := by
    rw [← hslv]; simp [octets, Slice.length]
  obtain ⟨size, hs, hsv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := Slice.len sl)
    (by simp only [maxDraft] at small; simp [Slice.len] at *; scalar_tac))
  have sizev : size.val = 8 + sl.length := by simp [Slice.len] at hsv; omega
  obtain ⟨d0, hd0, hd0v⟩ := laws.fresh size (by rw [sizev, slen]; exact small)
  obtain ⟨d1, hd1, hd1v⟩ := laws.write d0 0#usize (Array.to_slice h)
    (by rw [hd0v]; simp [sizev])
  obtain ⟨d2, hd2, hd2v⟩ := laws.write d1 8#usize sl
    (by rw [hd1v, hd0v]; simp [sizev])
  obtain ⟨t, ht, htv⟩ := laws.finish d2
  have tv : bytes t = h.val ++ sl.val := by
    rw [htv, hd2v, hd1v, hd0v]
    simp [sizev, Slice.length]
  obtain ⟨a, ha, hav, hai⟩ := held_clone bytes laws o.options
  have v6 : fictionet_core.endpoints.Address.is_v6 o.destination = ok (isV6 o.destination) := by
    cases o.destination <;> rfl
  let payload : types.Held B := { buf := t, span := { start := 0#usize, «end» := size } }
  have hp : held bytes payload = octets h.val ++ held bytes o.message.data := by
    rw [← hslv]
    simp [payload, held, tv, sizev, octets, Slice.length]
  let r : engine.Send B :=
    { source := o.source, destination := o.destination,
      protocol := if isV6 o.destination then 58#u8 else 1#u8, tos := o.tos,
      hop_limit := some o.hop_limit, dont_fragment := false, options := a, payload := payload,
      receiver_limit := some 65535#u32, initializing := false }
  refine ⟨r, ?_, octets h.val ++ held bytes o.message.data, enc, ?_, hai hopt, ?_⟩
  · unfold send.request_of
    simp only [v6, hh, hsl, hs, hd0, lift, hd1, hd2, ht, ha, bind_ok, r, payload]
    split <;> simp only [bind_ok]
  · cases hd : o.destination <;>
      simp [r, send, outgoing, IpSpec.IcmpOutgoing.request, IpSpec.IcmpOutgoing.ipv6, message,
        isV6, hav, hp, hd]
  · unfold HeldIn
    simp [r, payload, tv, sizev, Slice.length]

/-! ## Every state related to an engine state is `IcmpReady` -/

/-- A message whose type octet is one the engine queues (`QueuedKind`) is of
a kind the spec queues (`IpSpec.Interface.Queued`). -/
theorem queued_of_kind (ipv6 : Bool) (b : List UInt8)
    (kind : QueuedKind ipv6 (FictionetSpec.Ip.byteAt b 0)) :
    IpSpec.Interface.Queued (message ipv6 b) := by
  unfold QueuedKind at kind
  cases ipv6 <;> simp only [message, Bool.false_eq_true, ↓reduceIte] at kind ⊢
  · rcases kind with k | k | k | k <;>
      simp [IpSpec.icmp4Message, k, IpSpec.Interface.Queued]
  · rcases kind with k | k | k | k | k <;>
      simp [IpSpec.icmp6Message, k, IpSpec.Interface.Queued]

/-- Every spec state related to an engine state is `IcmpReady`: each waiting
message is of a kind the spec queues and has an encoding (the one
`icmp_header` writes), and no report waits (`Rel.errors`). So the no-route
refusal of `emitIcmp` is available, with a determined payload, from every
related state (`IpSpec.Interface.ready_no_route_refused`), not only from
states a spec run reaches. -/
theorem Rel.icmpReady {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) : IpSpec.Interface.IcmpReady m := by
  refine ⟨fun o' ho => ?_, fun r hr => by rw [rel.errors] at hr; cases hr⟩
  obtain ⟨xs, -, hm, hin⟩ := rel.icmp
  rw [hm] at ho
  obtain ⟨o, mem, rfl⟩ := List.mem_map.mp ho
  obtain ⟨h, -, enc⟩ := icmp_header_spec bytes laws o (hin o mem)
  refine ⟨?_, _, enc⟩
  obtain ⟨-, -, kind, -⟩ := hin o mem
  apply queued_of_kind
  have : o.message.kind.val < 256 := by scalar_tac
  simpa [outgoing, FictionetSpec.Ip.byteAt, octet_eq, UInt8.toNat_ofNat,
    Nat.mod_eq_of_lt this] using kind

end Encode

end IpRust
