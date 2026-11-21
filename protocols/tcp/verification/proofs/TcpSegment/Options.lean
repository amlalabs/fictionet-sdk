import TcpSegment.Read

/-! # `segment::options` is `rfc/tcp`'s `parseOptions`

`options_spec`: on any option area, `options` gives the error
`TcpProtoSpec.parseOptions` gives, or, when that gives a list, a summary that
reads as the list's `digest`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp

namespace TcpSegment

/-! ## Octets -/

theorem octets_drop (s : Slice U8) (i : Nat) (h : i < s.val.length) :
    (octets s).drop i = byteOf s.val[i] :: (octets s).drop (i + 1) := by
  unfold octets
  rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]

theorem octets_drop_length (s : Slice U8) (i : Nat) :
    ((octets s).drop i).length = s.val.length - i := by
  simp

theorem getD_octets (s : Slice U8) (i : Nat) (h : i < s.val.length) :
    (octets s).getD i 0 = byteOf s.val[i] := by
  simp [octets, List.getD_eq_getElem?_getD, h]

theorem index_spec (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  have := Slice.index_usize_spec s i (by scalar_tac)
  simp only [WP.spec] at this
  cases e : Slice.index_usize s i with
  | ok v =>
    rw [e] at this
    simp at this
    rw [this]
    simp [List.getElem!_eq_getElem?_getD, h]
  | fail _ => rw [e] at this; simp at this
  | div => rw [e] at this; simp at this

/-! ## Numbers -/

theorem u16Of_eq (x : U16) : u16Of x = UInt16.ofNat x.val := by
  apply UInt16.toNat_inj.mp
  rw [u16Of_toNat, UInt16.toNat_ofNat_of_lt' (by scalar_tac)]

theorem u32Of_eq (x : U32) : u32Of x = UInt32.ofNat x.val := by
  apply UInt32.toNat_inj.mp
  rw [u32Of_toNat, UInt32.toNat_ofNat_of_lt' (by scalar_tac)]

theorem byteOf_eq (x : U8) : byteOf x = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat, UInt8.toNat_ofNat_of_lt' (by scalar_tac)]

/-- `be16` reads the two octets at `at` big-endian. -/
theorem be16_spec (s : Slice U8) (a : Usize) (h : a.val + 1 < s.val.length) :
    segment.be16 s a ⦃ v => v.val = TcpProtoSpec.be16At (octets s) a.val ⦄ := by
  unfold segment.be16
  rw [index_spec s a (by omega)]
  simp only [bind_ok]
  step as ⟨b, hb⟩
  rw [index_spec s b (by omega)]
  simp only [bind_ok, WP.spec_ok]
  rw [CodecMeaning.u16_from_be_bytes]
  simp only [Array.make, Wire.beNat, List.foldl, TcpProtoSpec.be16At, TcpProtoSpec.byteAt]
  rw [getD_octets s _ (by omega), getD_octets s _ (by omega), byteOf_toNat, byteOf_toNat]
  simp [hb]

/-- `be32` reads the four octets at `at` big-endian. -/
theorem be32_spec (s : Slice U8) (a : Usize) (h : a.val + 3 < s.val.length) :
    segment.be32 s a ⦃ v => v.val = TcpProtoSpec.be32At (octets s) a.val ⦄ := by
  unfold segment.be32
  rw [index_spec s a (by omega)]
  simp only [bind_ok]
  step as ⟨b, hb⟩
  rw [index_spec s b (by omega)]
  simp only [bind_ok]
  step as ⟨c, hc⟩
  rw [index_spec s c (by omega)]
  simp only [bind_ok]
  step as ⟨d, hd⟩
  rw [index_spec s d (by omega)]
  simp only [bind_ok, WP.spec_ok]
  rw [CodecMeaning.u32_from_be_bytes]
  simp only [Array.make, Wire.beNat, List.foldl, TcpProtoSpec.be32At, TcpProtoSpec.be16At,
    TcpProtoSpec.byteAt]
  rw [getD_octets s _ (by omega), getD_octets s _ (by omega), getD_octets s _ (by omega),
    getD_octets s _ (by omega)]
  simp only [byteOf_toNat, hb, hc, hd]
  ring_nf

/-! ## Padding -/

theorem zeros_loop_spec (s : Slice U8) (a : Usize) (h : a.val ≤ s.val.length) :
    segment.zeros_loop s a = ok (((octets s).drop a.val).all (· == 0)) := by
  generalize hn : s.val.length - a.val = n
  induction n generalizing a with
  | zero =>
    rw [segment.zeros_loop]
    have : ¬ a < Slice.len s := by scalar_tac
    simp only [this, ↓reduceIte]
    have : (octets s).drop a.val = [] := by simp; omega
    rw [this]
    rfl
  | succ n ih =>
    rw [segment.zeros_loop]
    have lt : a.val < s.val.length := by omega
    have : a < Slice.len s := by scalar_tac
    simp only [this, ↓reduceIte, bind_ok]
    rw [index_spec s a lt, octets_drop s a.val lt, List.all_cons]
    simp only [bind_ok]
    by_cases z : s.val[a.val] = 0#u8
    · have hz : (s.val[a.val] != 0#u8) = false := by simp [z]
      have hb : (byteOf s.val[a.val] == 0) = true := by rw [z]; rfl
      simp only [hz, hb, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      step as ⟨a1, ha1⟩
      rw [ih a1 (by omega) (by omega)]
      rw [ha1]
    · have hz : (s.val[a.val] != 0#u8) = true := by simp [z]
      have hb : (byteOf s.val[a.val] == 0) = false := by
        apply beq_false_of_ne
        intro e
        apply z
        apply byteOf_inj
        rw [e]
        rfl
      simp [hz, hb]

end TcpSegment
