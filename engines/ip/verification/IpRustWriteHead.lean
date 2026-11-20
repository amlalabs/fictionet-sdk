import IpRustSendable4

/-! # The IPv4 header a send writes

`write_head4_spec`: `send.write_head` on an IPv4 head whose options meet the
sender rules and whose Total Length fits 16 bits writes the header `Emits4`
asks for (RFC 791 3.1): IHL, TOS, Total Length, DF as asked with MF and the
offset zero, TTL, protocol, addresses, the padded options stamped at the
clock (`wireOptions4`), and the header checksum a sender writes, which also
verifies (`withChecksum`, `ChecksumVerifies`). The Identification is the
head's. `checksum_middle`: a checksum word written at an even offset makes
the sum all ones. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes byteAt)

namespace IpRust

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem wire_octet_val (x : UInt8) : (⟨x.toBitVec⟩ : U8).val = x.toNat := by rfl

theorem put_octets {a b : Array U8 72#usize} {at_ n v : Nat}
    (h : Put a.val b.val at_ n v) (fits : at_ + n ≤ 72) :
    octets b.val = (octets a.val).take at_ ++ natBytes n v ++
      (octets a.val).drop (at_ + n) := by
  apply List.ext_getElem?
  intro i
  rw [octets_getElem?, h]
  have al : a.val.length = 72 := by simp
  simp only [List.getElem?_append, List.length_append, List.length_take,
    octets_length, al, List.getElem?_take, List.getElem?_drop,
    natBytes_length, natBytes_getElem?]
  have lo : min at_ 72 = at_ := by omega
  rw [lo]
  by_cases hi : i < at_
  · simp [hi, show i < at_ + n by omega,
      show ¬ at_ ≤ i by omega, octets_getElem?]
  · by_cases hn : i < at_ + n
    · simp [hi, hn, show at_ ≤ i by omega, show i - at_ < n by omega,
        show n - 1 - (i - at_) = at_ + n - 1 - i by omega]
    · simp only [hn, ↓reduceIte]
      rw [octets_getElem?]
      rw [show at_ + n + (i - (at_ + n)) = i by omega]
      simp

theorem checksum_middle (A B : List UInt8) (hA : A.length = 10) :
    let k := Wire.internetChecksum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B))
    FictionetSpec.Ip.ChecksumVerifies (A ++ natBytes 2 k ++ B) ∧
      A ++ natBytes 2 k ++ B =
        FictionetSpec.Ip.withChecksum (A ++ natBytes 2 k ++ B) 10 := by
  let n := (Wire.words16 (FictionetSpec.Ip.toWire A)).sum +
    (Wire.words16 (FictionetSpec.Ip.toWire B)).sum
  have even : (FictionetSpec.Ip.toWire A).length % 2 = 0 := by
    simp [FictionetSpec.Ip.toWire, hA]
  have zsum : Wire.onesSum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B)) =
      Wire.foldCarries n := by
    rw [toWire_append, toWire_append, List.append_assoc, Wire.onesSum,
      Wire.words16_sum_append _ _ even]
    simp [FictionetSpec.Ip.toWire, Wire.words16, n, UScalar.val]
  let k := Wire.internetChecksum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B))
  have ks : k = 65535 - Wire.foldCarries n := by
    simp only [k, Wire.internetChecksum, zsum]
  have kb : k < 65536 := by omega
  have word : (Wire.words16 (FictionetSpec.Ip.toWire (natBytes 2 k) ++
      FictionetSpec.Ip.toWire B)).sum = k + (Wire.words16 (FictionetSpec.Ip.toWire B)).sum := by
    simp [natBytes, List.range_succ, FictionetSpec.Ip.toWire, Wire.words16, wire_octet_val]
    omega
  constructor
  · unfold FictionetSpec.Ip.ChecksumVerifies
    rw [toWire_append, toWire_append, List.append_assoc, Wire.onesSum,
      Wire.words16_sum_append _ _ even, word]
    rw [show (Wire.words16 (FictionetSpec.Ip.toWire A)).sum +
      (k + (Wire.words16 (FictionetSpec.Ip.toWire B)).sum) = n + k by dsimp [n]; omega]
    rw [← Wire.foldCarries_add_left, ks]
    have bound := Wire.foldCarries_lt n
    rw [Nat.add_sub_of_le (by omega : Wire.foldCarries n ≤ 65535)]
    exact Wire.foldCarries_of_lt (by omega)
  · have middle : ∀ X Y : List UInt8, X.length = 2 → Y.length = 2 →
        FictionetSpec.Ip.overwrite (A ++ X ++ B) 10 Y = A ++ Y ++ B := by
      intro X Y hX hY
      simp [FictionetSpec.Ip.overwrite, List.drop_append, hA, hX, hY]
    change A ++ natBytes 2 k ++ B = FictionetSpec.Ip.withChecksum (A ++ natBytes 2 k ++ B) 10
    unfold FictionetSpec.Ip.withChecksum
    rw [middle _ _ (natBytes_length 2 k) (by simp)]
    exact (middle _ _ (by simp) (natBytes_length 2 k)).symm

theorem set_get_val (a : Array U8 72#usize) (j : Usize) (x : U8) (i : Nat)
    (hj : j.val < 72) :
    ((a.set j x).val[i]?).map UScalar.val =
      if j.val = i then some x.val else (a.val[i]?).map UScalar.val := by
  have al : a.val.length = 72 := by simp
  by_cases h : j.val = i
  · have hi : i < 72 := by omega
    simp [Array.set_val_eq, h, hi, al]
  · simp [Array.set_val_eq, h]

theorem head_zero_octets (o a b c d : Array U8 72#usize)
    (first tos flags ttl proto : U8) (size id : U16) (src dst : U32)
    (pa : Put ((o.set 0#usize first).set 1#usize tos).val a.val 2 2 size.val)
    (pb : Put a.val b.val 4 2 id.val)
    (pc : Put ((((((b.set 6#usize flags).set 7#usize 0#u8).set 8#usize ttl).set
      9#usize proto).set 10#usize 0#u8).set 11#usize 0#u8).val c.val 12 4 src.val)
    (pd : Put c.val d.val 16 4 dst.val) :
    octets d.val = [octet first, octet tos] ++ natBytes 2 size.val ++ natBytes 2 id.val ++
      [octet flags, 0, octet ttl, octet proto, 0, 0] ++ a4 src ++ a4 dst ++
      (octets o.val).drop 20 := by
  apply List.ext_getElem?
  intro i
  have fields := pd i
  rw [pc i] at fields
  rw [set_get_val _ 11#usize _ i (by simp), set_get_val _ 10#usize _ i (by simp),
    set_get_val _ 9#usize _ i (by simp), set_get_val _ 8#usize _ i (by simp),
    set_get_val _ 7#usize _ i (by simp), set_get_val _ 6#usize _ i (by simp), pb i, pa i,
    set_get_val _ 1#usize _ i (by simp), set_get_val _ 0#usize _ i (by simp)] at fields
  rw [octets_getElem?, fields]
  by_cases hi : i < 20
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
        i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19)
      with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
      subst i <;>
      simp [a4, natBytes, List.range_succ, octet_eq]
  · have ge : 20 ≤ i := by omega
    rw [ite_no (by omega), ite_no (by omega)]
    simp only [show (11#usize).val ≠ i by simp; omega,
      show (10#usize).val ≠ i by simp; omega,
      show (9#usize).val ≠ i by simp; omega,
      show (8#usize).val ≠ i by simp; omega,
      show (7#usize).val ≠ i by simp; omega,
      show (6#usize).val ≠ i by simp; omega, ↓reduceIte]
    rw [ite_no (by omega), ite_no (by omega)]
    simp only [show (1#usize).val ≠ i by simp; omega,
      show (0#usize).val ≠ i by simp; omega, ↓reduceIte]
    rw [← octets_getElem?]
    rw [List.getElem?_append_right (by simp [a4, natBytes_length]; omega)]
    simp only [List.getElem?_drop, List.length_append, List.length_cons, List.length_nil,
      a4, natBytes_length]
    congr 1
    omega

/-! ## The fixed header written at once -/

/-- The number `fixed4_word` makes: IHL 5, the type of service, `total`, the
Identification, the flags octet `fl`, a zero, the TTL, the protocol, a zero
checksum and `src`, most significant first. -/
def fixed4 (tos total id fl ttl proto src : Nat) : Nat :=
  (69 * 2 ^ 56 + tos * 2 ^ 48 + total * 2 ^ 32 + id * 2 ^ 16 + fl * 2 ^ 8) * 2 ^ 64 +
    (ttl * 2 ^ 56 + proto * 2 ^ 48 + src)

theorem fixed4_word_spec (h : send.Head) (total : U16) (src : U32) :
    send.fixed4_word h total src ⦃ x => x.val =
      fixed4 h.tos.val total.val h.id.val (if h.dont_fragment then 64 else 0)
        h.hop_limit.val h.protocol.val src.val ⦄ := by
  unfold send.fixed4_word
  obtain ⟨flags, hf, fv⟩ : ∃ flags : U64,
      (if h.dont_fragment then ok 64#u64 else ok 0#u64) = ok flags ∧
        flags.val = (if h.dont_fragment then 64 else 0) := by
    cases h.dont_fragment <;> simp
  have _fb : flags.val ≤ 64 := by rw [fv]; split <;> omega
  have _t8 : h.tos.val < 256 := by have := h.tos.hBounds; simpa using this
  have _l8 : h.hop_limit.val < 256 := by have := h.hop_limit.hBounds; simpa using this
  have _p8 : h.protocol.val < 256 := by have := h.protocol.hBounds; simpa using this
  have _s16 : total.val < 65536 := by have := total.hBounds; simpa using this
  have _i16 : h.id.val < 65536 := by have := h.id.hBounds; simpa using this
  have _s32 : src.val < 4294967296 := by have := src.hBounds; simpa using this
  have c0 := core.convert.num.FromU64U8.from_val_eq h.tos
  have c1 := core.convert.num.FromU64U16.from_val_eq total
  have c2 := core.convert.num.FromU64U16.from_val_eq h.id
  have c3 := core.convert.num.FromU64U8.from_val_eq h.hop_limit
  have c4 := core.convert.num.FromU64U8.from_val_eq h.protocol
  have c5 := core.convert.num.FromU64U32.from_val_eq src
  obtain ⟨i1, h1, v1⟩ := ok_of_spec (U64.mul_spec
    (x := core.convert.num.FromU64U8.from h.tos) (y := 281474976710656#u64)
    (by scalar_tac))
  obtain ⟨i2, h2, v2⟩ := ok_of_spec (U64.add_spec (x := 4971973988617027584#u64) (y := i1)
    (by scalar_tac))
  obtain ⟨i4, h4, v4⟩ := ok_of_spec (U64.mul_spec
    (x := core.convert.num.FromU64U16.from total) (y := 4294967296#u64)
    (by scalar_tac))
  obtain ⟨i5, h5, v5⟩ := ok_of_spec (U64.add_spec (x := i2) (y := i4)
    (by scalar_tac))
  obtain ⟨i7, h7, v7⟩ := ok_of_spec (U64.mul_spec
    (x := core.convert.num.FromU64U16.from h.id) (y := 65536#u64)
    (by scalar_tac))
  obtain ⟨i8, h8, v8⟩ := ok_of_spec (U64.add_spec (x := i5) (y := i7)
    (by scalar_tac))
  obtain ⟨i9, h9, v9⟩ := ok_of_spec (U64.mul_spec (x := flags) (y := 256#u64)
    (by scalar_tac))
  obtain ⟨w0, hw0, vw0⟩ := ok_of_spec (U64.add_spec (x := i8) (y := i9)
    (by scalar_tac))
  obtain ⟨i11, h11, v11⟩ := ok_of_spec (U64.mul_spec
    (x := core.convert.num.FromU64U8.from h.hop_limit) (y := 72057594037927936#u64)
    (by scalar_tac))
  obtain ⟨i13, h13, v13⟩ := ok_of_spec (U64.mul_spec
    (x := core.convert.num.FromU64U8.from h.protocol) (y := 281474976710656#u64)
    (by scalar_tac))
  obtain ⟨i14, h14, v14⟩ := ok_of_spec (U64.add_spec (x := i11) (y := i13)
    (by scalar_tac))
  obtain ⟨w1, hw1, vw1⟩ := ok_of_spec (U64.add_spec (x := i14)
    (y := core.convert.num.FromU64U32.from src)
    (by scalar_tac))
  have d0 := core.convert.num.FromU128U64.from_val_eq w0
  have d1 := core.convert.num.FromU128U64.from_val_eq w1
  have _w0b : w0.val < 18446744073709551616 := by
    have := w0.hBounds; simp at this; omega
  have _w1b : w1.val < 18446744073709551616 := by
    have := w1.hBounds; simp at this; omega
  obtain ⟨i17, h17, v17⟩ := ok_of_spec (U128.mul_spec
    (x := core.convert.num.FromU128U64.from w0) (y := 18446744073709551616#u128)
    (by scalar_tac))
  obtain ⟨r, hr, vr⟩ := ok_of_spec (U128.add_spec (x := i17)
    (y := core.convert.num.FromU128U64.from w1)
    (by scalar_tac))
  simp only [hf, bind_ok, lift, h1, h2, h4, h5, h7, h8, h9, hw0, h11, h13, h14, hw1, h17, hr,
    WP.spec_ok]
  rw [vr, v17, d0, d1, vw0, vw1, v8, v5, v2, v1, v4, v7, v9, v14, v11, v13, c0, c1, c2, c3,
    c4, c5, fv]
  unfold fixed4
  simp

/-- `put_fixed4` places the first sixteen octets of the header at once. -/
theorem put_fixed4_spec (out : Array U8 72#usize) (h : send.Head) (total : U16) (src : U32) :
    ∃ out', send.put_fixed4 out h total src = ok out' ∧ Put out.val out'.val 0 16
      (fixed4 h.tos.val total.val h.id.val (if h.dont_fragment then 64 else 0)
        h.hop_limit.val h.protocol.val src.val) := by
  obtain ⟨x, hx, xv⟩ := ok_of_spec (fixed4_word_spec h total src)
  obtain ⟨o, ho, po⟩ := put128_spec out 0#usize x (by simp)
  refine ⟨o, ?_, ?_⟩
  · unfold send.put_fixed4
    rw [hx, bind_ok, ho]
  · rw [← xv]
    exact po

theorem octet_injective : Function.Injective octet := fun x y hxy =>
  UScalar.eq_of_val_eq (by rw [← octet_toNat x, ← octet_toNat y, hxy])

theorem octets_injective {a b : List U8} (h : octets a = octets b) : a = b :=
  (List.map_injective_iff.mpr octet_injective) h

set_option linter.unusedSimpArgs false in
/-- The header `put_fixed4` and the destination write: the octets the field
by field writes give, with IHL 5. -/
theorem fixed_zero_octets (o o2 d : Array U8 72#usize)
    (tos flags ttl proto : U8) (size id : U16) (src dst : U32) (fl : Nat)
    (fv : flags.val = fl)
    (p2 : Put o.val o2.val 0 16 (fixed4 tos.val size.val id.val fl ttl.val proto.val src.val))
    (pd : Put o2.val d.val 16 4 dst.val) :
    octets d.val = [UInt8.ofNat 69, octet tos] ++ natBytes 2 size.val ++ natBytes 2 id.val ++
      [octet flags, 0, octet ttl, octet proto, 0, 0] ++ a4 src ++ a4 dst ++
      (octets o.val).drop 20 := by
  have _t8 : tos.val < 256 := by have := tos.hBounds; simpa using this
  have _f8 : fl < 256 := by rw [← fv]; have := flags.hBounds; simpa using this
  have _l8 : ttl.val < 256 := by have := ttl.hBounds; simpa using this
  have _p8 : proto.val < 256 := by have := proto.hBounds; simpa using this
  have _s16 : size.val < 65536 := by have := size.hBounds; simpa using this
  have _i16 : id.val < 65536 := by have := id.hBounds; simpa using this
  have _s32 : src.val < 4294967296 := by have := src.hBounds; simpa using this
  have ofl : octet flags = UInt8.ofNat fl := by rw [octet_eq, fv]
  rw [ofl]
  apply List.ext_getElem?
  intro i
  have fields := pd i
  rw [p2 i] at fields
  rw [octets_getElem?, fields]
  by_cases hi : i < 20
  swap
  · rw [ite_no (by omega), ite_no (by omega)]
    rw [← octets_getElem?]
    rw [List.getElem?_append_right (by simp [a4, natBytes_length]; omega)]
    simp only [List.getElem?_drop, List.length_append, List.length_cons, List.length_nil,
      a4, natBytes_length]
    congr 1
    omega
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
      i = 18 ∨ i = 19)
    with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
    subst i
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 0) % 256 = 69 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 1) % 256 = tos.val by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 2) % 256 = size.val / 256 % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 3) % 256 = size.val % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 4) % 256 = id.val / 256 % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 5) % 256 = id.val % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 6) % 256 = fl by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 7) % 256 = 0 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 8) % 256 = ttl.val by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 9) % 256 = proto.val by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 10) % 256 = 0 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 11) % 256 = 0 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 12) % 256 = src.val / 16777216 % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 13) % 256 = src.val / 65536 % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 14) % 256 = src.val / 256 % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_no (by omega), ite_yes (by omega)]
    rw [show fixed4 tos.val size.val id.val fl ttl.val proto.val src.val /
        256 ^ (0 + 16 - 1 - 15) % 256 = src.val % 256 by unfold fixed4; omega]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_yes (by omega)]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_yes (by omega)]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_yes (by omega)]
    simp [a4, natBytes, List.range_succ, octet_eq]
  · rw [ite_yes (by omega)]
    simp [a4, natBytes, List.range_succ, octet_eq]

theorem write_head4_spec (out : Array U8 72#usize) (h : send.Head) (body : Usize) (now : U64)
    (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (len40 : h.options_len.val ≤ 40)
    (m : IpSpec.Machine) (req : IpSpec.Send) (hnow : m.now = now.val)
    (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = h.dont_fragment)
    (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload.length = body.val)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + body.val ≤ 65535) :
    ∃ e out', send.write_head out h body now = ok (e, out') ∧
      e.val = 20 + 4 * ((req.options.length + 3) / 4) ∧
      IpSpec.Emits4 m req ((octets out'.val).take e.val ++ req.payload) ∧
      FictionetSpec.Ip.v4Identification ((octets out'.val).take e.val ++ req.payload) = h.id.val := by
  obtain ⟨asked, hasked, hav⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := h.options_len } h.options.to_slice (by simpa using len40))
  have askedval : asked.val = h.options.val.take h.options_len.val := by
    simpa [List.slice] using hav.1
  have av : octets asked.val = req.options := by rw [askedval, ← ropt]
  have al : asked.length = h.options_len.val := hav.2
  have pl : padArea (octets asked.val) = IpSpec.paddedOptions4 req := by
    rw [av]; rfl
  obtain ⟨framed, clear, -, -⟩ := IpSpec.Interface.sender_options_facts _ sender
  obtain ⟨e, o, ho, ev, ov⟩ := put_options4_spec out asked now src (by omega)
    (by rw [pl]; exact framed) (by rw [pl]; exact clear)
  have avlen : asked.length = req.options.length := by rw [← av, octets_length]
  rw [avlen] at ev
  have e20 : 20 ≤ e.val := by omega
  have e60 : e.val ≤ 60 := by rw [ev, ← avlen, al]; omega
  let W := IpSpec.wireOptions4 m req
  have ov' : octets o.val = (octets out.val).take 20 ++ W ++
      (octets out.val).drop e.val := by
    rw [ov, pl]
    simp only [W, IpSpec.wireOptions4, IpSpec.originOptions4, hnow, rs]
  have wl : W.length = e.val - 20 := by
    have lengths := congrArg List.length ov'
    have ol : (octets out.val).length = 72 := by simp [octets]
    have oL : (octets o.val).length = 72 := by simp [octets]
    simp only [List.length_append, List.length_take, List.length_drop, ol, oL] at lengths
    omega
  obtain ⟨q, hq, qv⟩ := ok_of_spec (Usize.div_spec (x := e) (y := 4#usize) (by simp))
  have qval : q.val = e.val / 4 := by simpa using qv
  let first := 64#u8 ||| UScalar.cast .U8 q
  let flags : U8 := if h.dont_fragment then 64#u8 else 0#u8
  let o3 := (o.set 0#usize first).set 1#usize h.tos
  have addbound : e.val + body.val ≤ Usize.max := by
    have : 65535 ≤ Usize.max := by
      clear * -
      scalar_tac
    omega
  obtain ⟨sz, hsz, szv⟩ := ok_of_spec (Usize.add_spec (x := e) (y := body) addbound)
  have szval : sz.val = e.val + body.val := by simpa using szv
  let size := UScalar.cast .U16 sz
  have sizeval : size.val = e.val + body.val := by
    simp only [size, cast16_val, szval]
    apply Nat.mod_eq_of_lt
    omega
  obtain ⟨a, ha, pa⟩ := put16_spec o3 2#usize size (by simp)
  obtain ⟨b, hb, pb⟩ := put16_spec a 4#usize h.id (by simp)
  let o11 := ((((((b.set 6#usize flags).set 7#usize 0#u8).set 8#usize h.hop_limit).set
    9#usize h.protocol).set 10#usize 0#u8).set 11#usize 0#u8)
  obtain ⟨c, hc, pc⟩ := put32_spec o11 12#usize src (by simp)
  obtain ⟨d, hd', pd⟩ := put32_spec c 16#usize dst (by simp)
  have dv := head_zero_octets o a b c d first h.tos flags h.hop_limit h.protocol size h.id
    src dst pa pb pc pd
  let A := [octet first, octet h.tos] ++ natBytes 2 size.val ++ natBytes 2 h.id.val ++
    [octet flags, 0, octet h.hop_limit, octet h.protocol]
  let B := a4 src ++ a4 dst ++ W
  let T := (octets out.val).drop e.val
  have AL : A.length = 10 := by simp [A, natBytes_length]
  have BL : B.length = 8 + W.length := by simp [B, a4, natBytes_length]; omega
  have full : octets d.val = A ++ [0, 0] ++ B ++ T := by
    rw [dv, ov']
    have pref : ((octets out.val).take 20).length = 20 := by simp [octets]
    simp only [List.append_assoc, List.drop_append, pref, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega : ((octets out.val).take 20).length ≤ 20),
      List.nil_append]
    simp [A, B, T, List.append_assoc]
  have ZL : (A ++ [0, 0] ++ B).length = e.val := by
    simp only [List.length_append, AL, BL, List.length_cons, List.length_nil]
    omega
  have taken : (octets d.val).take e.val = A ++ [0, 0] ++ B := by
    rw [full, ← ZL, List.take_append_length]
  obtain ⟨sl, hsl, slv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e }
      d.to_slice (by simp; omega))
  have slbytes : octets sl.val = A ++ [0, 0] ++ B := by
    rw [slv.1, Array.val_to_slice]
    simpa [List.slice, octets, List.map_take] using taken
  obtain ⟨sum, hsum, sumv⟩ := ok_of_spec (CodecMeaning.internet_spec sl)
  have sumval : sum.val = Wire.internetChecksum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B)) := by
    rw [sumv, ← slbytes, toWire_octets]
  obtain ⟨out', hout', pout'⟩ := put16_spec d 10#usize sum (by simp)
  have finalfull : octets out'.val = A ++ natBytes 2 sum.val ++ B ++ T := by
    rw [put_octets pout' (by simp), full]
    simp [List.drop_append, AL, List.append_assoc]
  have FL : (A ++ natBytes 2 sum.val ++ B).length = e.val := by
    simp only [List.length_append, AL, BL, natBytes_length]
    omega
  have finaltake : (octets out'.val).take e.val = A ++ natBytes 2 sum.val ++ B := by
    rw [finalfull, ← FL, List.take_append_length]
  have checksum := checksum_middle A B AL
  rw [← sumval] at checksum
  let H := A ++ natBytes 2 sum.val ++ B
  let P := H ++ req.payload
  have plen : P.length = e.val + req.payload.length := by
    change (H ++ req.payload).length = _
    rw [List.length_append, show H.length = e.val from FL]
  have takeP : P.take e.val = H := List.take_left' FL
  have dropP : P.drop e.val = req.payload := List.drop_left' FL
  have qsmall : q.val < 64 := by omega
  have firstval : first.val = 64 + 5 + (req.options.length + 3) / 4 := by
    simp only [first, UScalar.val_or, cast8_val]
    change 64 ||| (q.val % 256) = _
    rw [Nat.mod_eq_of_lt (by omega : q.val < 256)]
    calc
      64 ||| q.val = 64 + q.val := shift_or 1 q.val 6 (by omega)
      _ = _ := by omega
  have f0 : byteAt P 0 = first.val := octet_toNat first
  have f1 : byteAt P 1 = h.tos.val := octet_toNat h.tos
  have f6 : byteAt P 6 = flags.val := octet_toNat flags
  have f7 : byteAt P 7 = 0 := rfl
  have f8 : byteAt P 8 = h.hop_limit.val := octet_toNat h.hop_limit
  have f9 : byteAt P 9 = h.protocol.val := octet_toNat h.protocol
  have frag : byteAt P 6 / 128 = 0 ∧ FictionetSpec.Ip.v4DF P = req.dontFragment ∧
      FictionetSpec.Ip.v4MF P = false ∧ FictionetSpec.Ip.v4FragmentOffset P = 0 := by
    cases df : h.dont_fragment <;>
      simp [FictionetSpec.Ip.v4DF, FictionetSpec.Ip.v4MF, FictionetSpec.Ip.v4FragmentOffset,
        IpSpec.Interface.be16_eq, f6, f7, rdf, flags, df]
  have sizeField : FictionetSpec.Ip.v4TotalLength P = size.val := by
    have bound : size.val < 65536 := by have := size.hBounds; simpa using this
    simp [FictionetSpec.Ip.v4TotalLength, IpSpec.Interface.be16_eq, byteAt, P, H, A,
      natBytes, List.range_succ, UInt8.toNat_ofNat']; omega
  have idField : FictionetSpec.Ip.v4Identification P = h.id.val := by
    have bound : h.id.val < 65536 := by have := h.id.hBounds; simpa using this
    simp [FictionetSpec.Ip.v4Identification, IpSpec.Interface.be16_eq, byteAt, P, H, A,
      natBytes, List.range_succ, UInt8.toNat_ofNat']; omega
  have area : FictionetSpec.Ip.slice P 20 (e.val - 20) = W := by
    change (W ++ req.payload).take (e.val - 20) = W
    exact List.take_left' wl
  -- With no options the header goes out in one store (`put_fixed4`) and
  -- holds the same octets.
  have fast : e = 20#usize → ∃ o2, send.put_fixed4 o h size src = ok o2 ∧
      wire.put32 o2 16#usize dst = ok d := by
    intro e20
    have e20v : e.val = 20 := by rw [e20]; rfl
    obtain ⟨o2, h2, p2⟩ := put_fixed4_spec o h size src
    obtain ⟨d2, h3, p3⟩ := put32_spec o2 16#usize dst (by simp)
    refine ⟨o2, h2, ?_⟩
    rw [h3]
    have fl : flags.val = (if h.dont_fragment then 64 else 0) := by
      cases df : h.dont_fragment <;> simp [flags, df]
    have same := fixed_zero_octets o o2 d2 h.tos flags h.hop_limit h.protocol size h.id src dst
      _ fl p2 p3
    have f69 : octet first = UInt8.ofNat 69 := by
      rw [octet_eq, firstval]
      congr 1
      omega
    congr 1
    apply Aeneas.Std.Array.ext
    apply octets_injective
    rw [same, dv, f69]
  refine ⟨e, out', ?_, ev, ?_, ?_⟩
  · have pick : (if h.dont_fragment then ok 64#u8 else ok 0#u8) = ok flags := by
      cases flag : h.dont_fragment <;> simp [flag, flags]
    by_cases e20 : e = 20#usize
    · obtain ⟨o2, h2, h3⟩ := fast e20
      have c20 : (e = 20#usize) = True := eq_true e20
      unfold send.write_head
      simp (disch := simp) [hs, hd, Array.index_SliceIndexRangeToUsizeSlice, hasked, ho, c20,
        lift, hsz, h2, h3, hsl, hsum, hout', size]
    · have c20 : (e = 20#usize) = False := eq_false e20
      unfold send.write_head
      simp (disch := simp) [hs, hd, Array.index_SliceIndexRangeToUsizeSlice, hasked, ho, c20,
        hq, lift, hsz, ha, hb, hc, hd', hsl, hsum, hout', update_ok, o3, o11, first, size, pick]
  · rw [finaltake]
    change IpSpec.Emits4 m req P
    unfold IpSpec.Emits4
    dsimp only
    rw [← ev]
    refine ⟨plen, f0.trans firstval, f1.trans rtos.symm, ?_, frag.1, frag.2.1, frag.2.2.1,
      frag.2.2.2, f8.trans rttl.symm, f9.trans rproto.symm, ?_, ?_, area, ?_, ?_, dropP⟩
    · rw [sizeField, plen, hbody, sizeval]
    · exact (show IpSpec.source4 P = a4 src by rfl).trans rs.symm
    · exact (show IpSpec.destination4 P = a4 dst by rfl).trans rd.symm
    · rw [takeP]; exact checksum.1
    · rw [takeP]; exact checksum.2
  · rw [finaltake]
    exact idField

end IpRust

#print axioms IpRust.put_octets
#print axioms IpRust.wire_octet_val
#print axioms IpRust.checksum_middle
#print axioms IpRust.head_zero_octets
#print axioms IpRust.set_get_val
#print axioms IpRust.write_head4_spec
