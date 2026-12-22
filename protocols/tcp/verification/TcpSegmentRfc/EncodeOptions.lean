import TcpSegmentRfc.DecodeSegment
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

set_option autoImplicit false

namespace TcpSegmentRfc

/-! ## Writing octets -/

theorem u16_to_be_bytes (x : U16) :
    (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have number : Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
    have digits := core.num.U16.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have size : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-- `l` with the octets `w` written from `a` on. -/
def wr (l : List U8) (a : Nat) (w : List U8) : List U8 := l.take a ++ w ++ l.drop (a + w.length)

theorem wr_length (l : List U8) (a : Nat) (w : List U8) (h : a + w.length ≤ l.length) :
    (wr l a w).length = l.length := by
  simp [wr]; omega

theorem set_wr (l : List U8) (a : Nat) (x : U8) (h : a < l.length) : l.set a x = wr l a [x] := by
  unfold wr
  simp [List.set_eq_take_append_cons_drop, h]

theorem wr_wr (l : List U8) (a : Nat) (w1 w2 : List U8) (h : a + w1.length + w2.length ≤ l.length) :
    wr (wr l a w1) (a + w1.length) w2 = wr l a (w1 ++ w2) := by
  unfold wr
  have h1 : (l.take a).length = a := by simp; omega
  rw [List.take_append, List.take_append]
  simp [h1, List.drop_append, List.take_drop, List.drop_drop]
  have e1 : List.take (a + w1.length) (List.take a l) = List.take a l := by
    rw [List.take_take]; congr 1; omega
  have e2 : List.drop (a + w1.length + w2.length) (List.take a l) = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  have e3 : List.drop (a + w1.length + w2.length - a) w1 = [] := List.drop_eq_nil_of_le (by omega)
  have e4 : a + w1.length + (a + w1.length + w2.length - a - w1.length) = a + (w1.length + w2.length) := by
    omega
  rw [e1, e2, e3, e4]
  simp

theorem wr_set (l : List U8) (a : Nat) (w : List U8) (x : U8) (h : a + w.length + 1 ≤ l.length) :
    (wr l a w).set (a + w.length) x = wr l a (w ++ [x]) := by
  rw [set_wr _ _ _ (by rw [wr_length _ _ _ (by omega)]; omega), wr_wr _ _ _ _ (by simp; omega)]

theorem set2 (l : List U8) (a : Nat) (x y : U8) (h : a + 2 ≤ l.length) :
    (l.set a x).set (a + 1) y = wr l a [x, y] := by
  rw [set_wr l a x (by omega)]
  exact wr_set l a [x] y (by simp; omega)

theorem set3 (l : List U8) (a : Nat) (x y z : U8) (h : a + 3 ≤ l.length) :
    ((l.set a x).set (a + 1) y).set (a + 2) z = wr l a [x, y, z] := by
  rw [set2 l a x y (by omega)]
  rw [show a + 2 = a + [x, y].length from rfl, wr_set l a [x, y] z (by simp; omega)]
  rfl

theorem set4 (l : List U8) (a : Nat) (x y z u : U8) (h : a + 4 ≤ l.length) :
    ((((l.set a x).set (a + 1) y).set (a + 2) z).set (a + 3) u) = wr l a [x, y, z, u] := by
  rw [set2 l a x y (by omega)]
  rw [show a + 2 = a + [x, y].length from rfl, wr_set l a [x, y] z (by simp; omega)]
  rw [show a + 3 = a + ([x, y] ++ [z]).length from rfl, wr_set l a _ u (by simp; omega)]
  rfl

theorem upd (s : Slice U8) (i : Usize) (x : U8) (h : i.val < s.length) :
    Slice.update s i x ⦃ r => r = s.set i x ⦄ := by
  have := Slice.update_spec s i x h
  exact this

theorem setSlice_wr (l w : List U8) (a : Nat) (h : a + w.length ≤ l.length) : l.setSlice! a w = wr l a w := by
  simp [List.setSlice!, wr, Nat.min_eq_left (by omega : w.length ≤ l.length - a)]

theorem put16_spec (bytes : Slice U8) (at' : Usize) (v : U16) (h : at'.val + 2 ≤ bytes.length) :
    segment.put16 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 2 v.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.put16
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U16.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2, Slice.setSlice!_val]
  simp only [Array.to_slice, Slice.from_val]
  rw [u16_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]

theorem put32_spec (bytes : Slice U8) (at' : Usize) (v : U32) (h : at'.val + 4 ≤ bytes.length) :
    segment.put32 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 4 v.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.put32
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U32.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2, Slice.setSlice!_val]
  simp only [Array.to_slice, Slice.from_val]
  rw [u32_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]

theorem u64_to_be_bytes (x : U64) :
    (core.num.U64.to_be_bytes x).val = Wire.beBytes 8 x.val := by
  have number : Wire.beNat (core.num.U64.to_be_bytes x).val = x.val := by
    have digits := core.num.U64.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes x).val
  have size : (core.num.U64.to_be_bytes x).val.length = 8 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem put64_spec (bytes : Slice U8) (at' : Usize) (v : U64) (h : at'.val + 8 ≤ bytes.length) :
    segment.put64 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 8 v.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.put64
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U64.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2, Slice.setSlice!_val]
  simp only [Array.to_slice, Slice.from_val]
  rw [u64_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]

/-- The `a + b` big-endian octets of a number are those of its high part,
then those of its low part. -/
theorem be_split : ∀ (a b x y : Nat), y < 256 ^ b →
    Wire.beBytes (a + b) (x * 256 ^ b + y) = Wire.beBytes a x ++ Wire.beBytes b y
  | 0, b, x, y, hy => by
    rw [Nat.zero_add, show Wire.beBytes 0 x = [] from rfl, List.nil_append,
      ← Wire.beBytes_beNat.beBytes_mod b (x * 256 ^ b + y), ← Wire.beBytes_beNat.beBytes_mod b y,
      Nat.add_comm, Nat.add_mul_mod_self_right]
  | a + 1, b, x, y, hy => by
    have hp : 0 < 256 ^ b := pow_pos (by norm_num) _
    have hd : (x * 256 ^ b + y) / 256 ^ b = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
    have e1 : Wire.beBytes (a + 1 + b) (x * 256 ^ b + y) =
        Wire.byte ((x * 256 ^ b + y) / 256 ^ (a + b)) :: Wire.beBytes (a + b) (x * 256 ^ b + y) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    rw [e1, be_split a b x y hy]
    show _ = (Wire.byte (x / 256 ^ a) :: Wire.beBytes a x) ++ Wire.beBytes b y
    rw [pow_add, Nat.mul_comm (256 ^ a), ← Nat.div_div_eq_div_mul, hd]
    rfl

theorem be_one (b : U8) : Wire.beBytes 1 b.val = [b] := by
  simp [Wire.beBytes, Wire.byte_val_self]

theorem be_one_nat (n : Nat) : Wire.beBytes 1 n = [Wire.byte n] := by
  simp [Wire.beBytes]

/-- A header's last four octets zeroed first, then octets from 0 written
over all but fewer than four of them: the octets, then zeros. -/
theorem wr_pad (l : List U8) (hl : Nat) (W : List U8) (h4 : 4 ≤ hl) (hW1 : hl - 4 ≤ W.length)
    (hW2 : W.length ≤ hl) (hll : hl ≤ l.length) :
    wr (wr l (hl - 4) [0#u8, 0#u8, 0#u8, 0#u8]) 0 W = wr l 0 (W ++ List.replicate (hl - W.length) 0#u8) := by
  have hz : ([0#u8, 0#u8, 0#u8, 0#u8] : List U8) = List.replicate 4 0#u8 := rfl
  rw [hz]
  unfold wr
  have ht : (l.take (hl - 4)).length = hl - 4 := by simp; omega
  simp only [List.take_zero, List.nil_append, List.length_append, List.length_replicate, Nat.zero_add]
  rw [List.append_assoc W]
  congr 1
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by rw [ht]; omega), List.nil_append, ht,
    List.drop_append, List.drop_replicate, List.length_replicate,
    show W.length - (hl - 4) - 4 = 0 by omega, List.drop_zero]
  congr 1
  · congr 1; omega
  · congr 1; omega

/-! ## The options as sent -/

def mssR (s : segment.Summary) : List U8 :=
  match s.mss with
  | some m => [2#u8, 4#u8] ++ Wire.beBytes 2 m.val
  | none => []

def wsR (s : segment.Summary) : List U8 :=
  match s.window_scale with
  | some c => [3#u8, 3#u8, c]
  | none => []

def tsR (s : segment.Summary) : List U8 :=
  match s.timestamps with
  | some t => [8#u8, 10#u8] ++ Wire.beBytes 4 t.value.val ++ Wire.beBytes 4 t.echo.val
  | none => []

def spR (s : segment.Summary) : List U8 :=
  match s.sack_permitted with
  | .Yes => [4#u8, 2#u8]
  | .No => []

def blocksR : List segment.SackBlock → List U8
  | [] => []
  | b :: r => Wire.beBytes 4 b.left.val ++ Wire.beBytes 4 b.right.val ++ blocksR r

@[simp] theorem blocksR_length (bs : List segment.SackBlock) : (blocksR bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b r ih => simp [blocksR, ih, Wire.beBytes]; omega

def sackR (s : segment.Summary) : List U8 :=
  if 0 < s.sack_len.val then
    [5#u8, Wire.byte (2 + 8 * s.sack_len.val)] ++ blocksR (s.sack.val.take s.sack_len.val)
  else []

/-- The option octets `put_options` writes. -/
def optBytesR (s : segment.Summary) : List U8 := mssR s ++ wsR s ++ tsR s ++ spR s ++ sackR s

theorem wr_nil (l : List U8) (a : Nat) : wr l a [] = l := by simp [wr]

theorem wr_wr' (l : List U8) (a b : Nat) (w1 w2 : List U8) (hb : b = a + w1.length)
    (h : a + w1.length + w2.length ≤ l.length) :
    wr (wr l a w1) b w2 = wr l a (w1 ++ w2) := by
  subst hb; exact wr_wr l a w1 w2 h

theorem put_mss_spec (bytes : Slice U8) (s : segment.Summary) (h : 20 + (mssR s).length ≤ bytes.length) :
    (match s.mss with
      | none => ok (bytes, segment.FIXED_LEN)
      | some mss => do
        let bytes2 ← Slice.update bytes segment.FIXED_LEN segment.MSS
        let i ← segment.FIXED_LEN + 1#usize
        let bytes3 ← Slice.update bytes2 i 4#u8
        let i1 ← segment.FIXED_LEN + 2#usize
        let bytes4 ← segment.put16 bytes3 i1 mss
        let at1 ← segment.FIXED_LEN + 4#usize
        ok (bytes4, at1)) ⦃ p => p.1.val = wr bytes.val 20 (mssR s) ∧ p.2.val = 20 + (mssR s).length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN_eq]
  cases hm : s.mss with
  | none => simp [mssR, hm, wr_nil, hF]
  | some m =>
    simp only [mssR, hm] at h ⊢
    simp [Wire.beBytes] at h
    step with upd bytes segment.FIXED_LEN _ (by omega) as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    step with upd b1 a1 _ (by rw [hb1]; simp; omega) as ⟨b2, hb2⟩
    step as ⟨a2, ha2⟩
    step with put16_spec b2 a2 m (by rw [hb2, hb1]; simp; omega) as ⟨b3, hb3⟩
    step as ⟨a3, ha3⟩
    refine ⟨?_, by simp [Wire.beBytes]; omega⟩
    rw [hb3, hb2, Slice.set_val_eq, hb1, Slice.set_val_eq, ha1, hF, ha2, hF, set2 _ _ _ _ (by omega),
      wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.beBytes]; omega)]
    simp [segment.MSS]

theorem put_ws_spec (b : Slice U8) (at' : Usize) (s : segment.Summary)
    (h : at'.val + (wsR s).length ≤ b.length) :
    (match s.window_scale with
      | none => ok (b, at')
      | some shift => do
        let bytes3 ← Slice.update b at' segment.WINDOW_SCALE
        let i ← at' + 1#usize
        let bytes4 ← Slice.update bytes3 i 3#u8
        let i1 ← at' + 2#usize
        let s ← Slice.update bytes4 i1 shift
        let at2 ← at' + 3#usize
        ok (s, at2)) ⦃ p => p.1.val = wr b.val at'.val (wsR s) ∧ p.2.val = at'.val + (wsR s).length ⦄ := by
  have hav : b.val.length = b.length := rfl
  cases hm : s.window_scale with
  | none => simp [wsR, hm, wr_nil]
  | some c =>
    simp only [wsR, hm] at h ⊢
    simp at h
    step with upd b at' _ (by omega) as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    step with upd b1 a1 _ (by rw [hb1]; simp; omega) as ⟨b2, hb2⟩
    step as ⟨a2, ha2⟩
    step with upd b2 a2 _ (by rw [hb2, hb1]; simp; omega) as ⟨b3, hb3⟩
    step as ⟨a3, ha3⟩
    refine ⟨?_, by simp; omega⟩
    rw [hb3, Slice.set_val_eq, hb2, Slice.set_val_eq, hb1, Slice.set_val_eq, ha1, ha2,
      set3 _ _ _ _ _ (by omega)]
    simp [segment.WINDOW_SCALE]

theorem put_ts_spec (b : Slice U8) (at' : Usize) (s : segment.Summary)
    (h : at'.val + (tsR s).length ≤ b.length) :
    (match s.timestamps with
      | none => ok (b, at')
      | some stamps => do
        let i ← lift (core.convert.num.FromU16U8.from segment.TIMESTAMPS)
        let i1 ← i <<< 8#i32
        let i2 ← i1 + 10#u16
        let bytes4 ← segment.put16 b at' i2
        let i3 ← at' + 2#usize
        let i4 ← lift (core.convert.num.FromU64U32.from stamps.value)
        let i5 ← i4 <<< 32#i32
        let i6 ← lift (core.convert.num.FromU64U32.from stamps.echo)
        let i7 ← i5 + i6
        let bytes5 ← segment.put64 bytes4 i3 i7
        let at3 ← at' + 10#usize
        ok (bytes5, at3)) ⦃ p => p.1.val = wr b.val at'.val (tsR s) ∧ p.2.val = at'.val + (tsR s).length ⦄ := by
  have hav : b.val.length = b.length := rfl
  cases hm : s.timestamps with
  | none => simp [tsR, hm, wr_nil]
  | some t =>
    simp only [tsR, hm] at h ⊢
    simp [Wire.beBytes] at h
    have hv : t.value.val < 4294967296 := by scalar_tac
    have he : t.echo.val < 4294967296 := by scalar_tac
    simp only [lift, bind_ok]
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2⟩
    have e16 : U16.size = 65536 := by rw [U16.size_def, U16.numBits_def]; rfl
    have hi2v : i2.val = 2058 := by
      rw [hi2, hi1, Nat.shiftLeft_eq, e16, core.convert.num.FromU16U8.from_val_eq]; simp [segment.TIMESTAMPS]
    step with put16_spec b at' i2 (by omega) as ⟨b1, hb1⟩
    step as ⟨a2, ha2⟩
    step as ⟨i5, hi5, _⟩
    have hi5v : i5.val = t.value.val * 4294967296 := by
      rw [hi5, Nat.shiftLeft_eq, core.convert.num.FromU64U32.from_val_eq]
      have e2 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
      rw [e2, show (2 : Nat) ^ 32 = 4294967296 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    step as ⟨i7, hi7⟩
    have hb1l : b1.length = b.length := by
      have e := congrArg List.length hb1
      rw [wr_length _ _ _ (by simp [Wire.beBytes]; omega)] at e
      exact e
    step with put64_spec b1 a2 i7 (by rw [hb1l]; omega) as ⟨b2, hb2⟩
    step as ⟨a3, ha3⟩
    refine ⟨?_, by simp [Wire.beBytes]; omega⟩
    have hw16 : Wire.beBytes 2 i2.val = [8#u8, 10#u8] := by rw [hi2v]; rfl
    have hw64 : Wire.beBytes 8 i7.val = Wire.beBytes 4 t.value.val ++ Wire.beBytes 4 t.echo.val := by
      rw [hi7, hi5v, core.convert.num.FromU64U32.from_val_eq]
      exact be_split 4 4 t.value.val t.echo.val (by norm_num; omega)
    rw [hb2, hb1, ha2, hw16, hw64,
      wr_wr' b.val at'.val (at'.val + 2) _ _ (by simp) (by simp [Wire.beBytes]; omega)]
    simp

theorem slice_len_set (b : Slice U8) (i : Usize) (x : U8) : (b.set i x).length = b.length := by
  simp [Slice.length, Slice.set_val_eq]

theorem put_loop_spec (a : Std.Array segment.SackBlock 4#usize) (count : Usize) (hc : count.val ≤ 4) :
    ∀ k (bytes : Slice U8) (at' block : Usize), block.val + k = count.val → at'.val + 8 * k ≤ bytes.length →
      segment.put_options_loop bytes a at' count block ⦃ p =>
        p.1.val = at'.val + 8 * k ∧ p.2.val = wr bytes.val at'.val (blocksR ((a.val.drop block.val).take k)) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro bytes at' block hb hl
    rw [segment.put_options_loop]
    have : ¬ block < count := by scalar_tac
    simp [this, blocksR, wr_nil]
  | succ k ih =>
    intro bytes at' block hb hl
    have hav : bytes.val.length = bytes.length := rfl
    rw [segment.put_options_loop]
    have : block < count := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨sb, hsb⟩
    step with put32_spec bytes at' sb.left (by omega) as ⟨b1, hb1⟩
    step as ⟨a4, ha4⟩
    have hb1l : b1.length = bytes.length := by
      have e := congrArg List.length hb1
      rw [wr_length _ _ _ (by simp [Wire.beBytes]; omega)] at e
      exact e
    step with put32_spec b1 a4 sb.right (by rw [hb1l]; omega) as ⟨b2, hb2⟩
    have hb2l : b2.length = bytes.length := by
      have e := congrArg List.length hb2
      have : b1.val.length = b1.length := rfl
      rw [wr_length _ _ _ (by simp [Wire.beBytes]; omega)] at e
      rw [← hb1l]; exact e
    step as ⟨a8, ha8⟩
    step as ⟨bl1, hbl1⟩
    step with ih b2 a8 bl1 (by omega) (by rw [hb2l]; omega) as ⟨p, he, hb3⟩
    refine ⟨by omega, ?_⟩
    have hbl : block.val < a.val.length := by simp; omega
    rw [hb3, hb2, hb1, ha4, ha8, hbl1]
    rw [List.drop_eq_getElem_cons hbl, List.take_succ_cons, blocksR]
    rw [wr_wr' bytes.val at'.val (at'.val + 4) _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)]
    rw [wr_wr' bytes.val at'.val (at'.val + 8) _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)]
    rw [hsb]

theorem put_sack_spec (b : Slice U8) (at' : Usize) (s : segment.Summary) (hs : s.sack_len.val ≤ 4)
    (h : at'.val + (sackR s).length ≤ b.length) :
    (if s.sack_len > 0#u8 then do
      let count ← lift (UScalar.cast .Usize s.sack_len)
      let bytes5 ← Slice.update b at' segment.SACK
      let i ← 8#usize * count
      let i1 ← 2#usize + i
      let i2 ← at' + 1#usize
      let i3 ← lift (UScalar.cast .U8 i1)
      let s1 ← Slice.update bytes5 i2 i3
      let at4 ← at' + 2#usize
      segment.put_options_loop s1 s.sack at4 count 0#usize
    else ok (at', b)) ⦃ p => p.1.val = at'.val + (sackR s).length ∧ p.2.val = wr b.val at'.val (sackR s) ⦄ := by
  have hav : b.val.length = b.length := rfl
  by_cases h0 : 0 < s.sack_len.val
  · have : s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte]
    simp only [sackR, h0, ↓reduceIte] at h ⊢
    simp at h
    step as ⟨count, hcount⟩
    have hcv : count.val = s.sack_len.val := by simp [hcount]
    step with upd b at' _ (by omega) as ⟨b1, hb1⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with upd b1 i2 _ (by rw [hb1]; simp; omega) as ⟨b2, hb2⟩
    step as ⟨a2, ha2⟩
    have hb2l : b2.length = b.length := by rw [hb2, hb1, slice_len_set, slice_len_set]
    step with put_loop_spec s.sack count (by omega) count.val b2 a2 0#usize (by simp)
      (by rw [hb2l]; omega) as ⟨p, hp1, hp2⟩
    refine ⟨by simp; omega, ?_⟩
    rw [hp2, hb2, Slice.set_val_eq, hb1, Slice.set_val_eq, ha2, hi2, set2 _ _ _ _ (by omega),
      wr_wr' _ _ _ _ _ (by simp) (by simp; omega)]
    have hi3v : i3 = Wire.byte (2 + 8 * s.sack_len.val) := by
      apply UScalar.eq_of_val_eq
      rw [hi3, Wire.byte_val]
      simp [UScalar.cast_val_eq, hi1, hi, hcv]
    simp [hi3v, segment.SACK, hcv]
  · have : ¬ s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte, sackR, h0, WP.spec_ok]
    simp [wr_nil]

theorem put_options_spec (bytes : Slice U8) (s : segment.Summary) (hs : s.sack_len.val ≤ 4)
    (h : 20 + (optBytesR s).length ≤ bytes.length) :
    segment.put_options bytes s ⦃ p =>
      p.1.val = 20 + (optBytesR s).length ∧ p.2.val = wr bytes.val 20 (optBytesR s) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hlen : ∀ (b : Slice U8) (w : List U8) (a : Nat), b.val = wr bytes.val a w → a + w.length ≤ bytes.length →
      b.length = bytes.length := by
    intro b w a hb ha
    have e := congrArg List.length hb
    rw [wr_length _ _ _ (by omega)] at e
    exact e
  unfold segment.put_options
  simp only [optBytesR, List.length_append] at h
  apply WP.spec_bind (put_mss_spec bytes s (by omega))
  rintro ⟨b1, a1⟩ ⟨hb1, ha1⟩
  simp only at hb1 ha1 ⊢
  apply WP.spec_bind (put_ws_spec b1 a1 s (by rw [hlen b1 _ _ hb1 (by omega)]; omega))
  rintro ⟨b2, a2⟩ ⟨hb2, ha2⟩
  simp only at hb2 ha2 ⊢
  rw [hb1, ha1, wr_wr' _ _ _ _ _ rfl (by omega)] at hb2
  rw [ha1] at ha2
  apply WP.spec_bind (put_ts_spec b2 a2 s (by rw [hlen b2 _ _ hb2 (by simp; omega)]; omega))
  rintro ⟨b3, a3⟩ ⟨hb3, ha3⟩
  simp only at hb3 ha3 ⊢
  rw [hb2, ha2, wr_wr' _ _ _ _ _ (by simp; omega) (by simp; omega)] at hb3
  rw [ha2] at ha3
  have hb3l := hlen b3 _ _ hb3 (by simp; omega)
  cases hsp : s.sack_permitted with
  | No =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hsr : spR s = [] := by simp [spR, hsp]
    apply WP.spec_mono (put_sack_spec b3 a3 s hs (by rw [hb3l]; simp [hsr] at h; omega))
    rintro ⟨e, b4⟩ ⟨he, hb4⟩
    simp only at he hb4 ⊢
    refine ⟨by rw [he, ha3]; simp [optBytesR, hsr]; omega, ?_⟩
    rw [hb4, hb3, ha3, wr_wr' _ _ _ _ _ (by simp; omega) (by simp; omega)]
    simp [optBytesR, hsr]
  | Yes =>
    simp only [bind_ok, ↓reduceIte]
    have hsr : spR s = [4#u8, 2#u8] := by simp [spR, hsp]
    simp only [hsr] at h
    step with upd b3 a3 _ (by rw [hb3l]; simp at h; omega) as ⟨c1, hc1⟩
    step as ⟨i, hi⟩
    step with upd c1 i _ (by rw [hc1, slice_len_set, hb3l]; simp at h; omega) as ⟨c2, hc2⟩
    step as ⟨a4, ha4⟩
    have hc2v : c2.val = wr bytes.val 20 (mssR s ++ wsR s ++ tsR s ++ spR s) := by
      rw [hc2, Slice.set_val_eq, hc1, Slice.set_val_eq, hi, hb3, set2 _ _ _ _ (by
        rw [wr_length _ _ _ (by simp; omega)]; simp at h ⊢; omega)]
      rw [wr_wr' _ _ _ _ _ (by simp; omega) (by simp at h ⊢; omega), hsr]
      simp [segment.SACK_PERMITTED]
    have hc2l := hlen c2 _ _ hc2v (by simp [hsr] at h ⊢; omega)
    apply WP.spec_mono (put_sack_spec c2 a4 s hs (by rw [hc2l]; simp at h; omega))
    rintro ⟨e, b4⟩ ⟨he, hb4⟩
    simp only at he hb4 ⊢
    refine ⟨by rw [he, ha4, ha3]; simp [optBytesR, hsr]; omega, ?_⟩
    rw [hb4, hc2v, ha4, ha3, wr_wr' _ _ _ _ _ (by simp [hsr]; omega) (by simp [hsr] at h ⊢; omega)]
    simp [optBytesR]

theorem options_len_spec (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    segment.options_len s ⦃ n => n.val = (optBytesR s).length ⦄ := by
  unfold segment.options_len
  have hm : (mssR s).length = if s.mss.isSome then 4 else 0 := by
    cases h : s.mss <;> simp [mssR, h, Wire.beBytes]
  have hw : (wsR s).length = if s.window_scale.isSome then 3 else 0 := by
    cases h : s.window_scale <;> simp [wsR, h]
  have ht : (tsR s).length = if s.timestamps.isSome then 10 else 0 := by
    cases h : s.timestamps <;> simp [tsR, h, Wire.beBytes]
  have hp : (spR s).length = match s.sack_permitted with | .Yes => 2 | .No => 0 := by
    cases h : s.sack_permitted <;> simp [spR, h]
  have hk : (sackR s).length = if 0 < s.sack_len.val then 2 + 8 * s.sack_len.val else 0 := by
    unfold sackR
    split
    · simp; omega
    · simp
  simp only [optBytesR, List.length_append, hm, hw, ht, hp, hk, core.option.Option.is_some]
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
    step* <;> (have : ¬ 0 < s.sack_len.val := by scalar_tac) <;> simp_all

/-- What `header_len` decides. -/
def HlOut (net : segment.Network) (o : segment.Outgoing) (extra payload : Nat) : Option Usize → Prop
  | some hl => o.options.sack_len.val ≤ 4 ∧ (optBytesR o.options).length + extra ≤ 40 ∧
      hl.val = 20 + ((optBytesR o.options).length + extra + 3) / 4 * 4 ∧
      hl.val + payload ≤ TcpProtoSpec.maxSegmentLen (netOf net)
  | none => 4 < o.options.sack_len.val ∨ 40 < (optBytesR o.options).length + extra ∨
      TcpProtoSpec.maxSegmentLen (netOf net) < 20 + ((optBytesR o.options).length + extra + 3) / 4 * 4 + payload

theorem header_len_spec (net : segment.Network) (o : segment.Outgoing) (extra payload : Usize) :
    segment.header_len net o extra payload ⦃ r => HlOut net o extra.val payload.val r ⦄ := by
  unfold segment.header_len
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast UScalarTy.Usize o.options.sack_len).val = o.options.sack_len.val := by simp
  by_cases h4 : 4 < o.options.sack_len.val
  · have : UScalar.cast UScalarTy.Usize o.options.sack_len > segment.SACK_MAX := by
      simp [segment.SACK_MAX]; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, HlOut, h4, true_or]
  · have : ¬ UScalar.cast UScalarTy.Usize o.options.sack_len > segment.SACK_MAX := by
      simp [segment.SACK_MAX]; scalar_tac
    simp only [this, ↓reduceIte]
    step with options_len_spec o.options (by omega) as ⟨n, hn⟩
    by_cases h40 : 40 < n.val
    · have : n > segment.AREA_MAX := by simp [segment.AREA_MAX]; scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
      right; left; omega
    · have : ¬ n > segment.AREA_MAX := by simp [segment.AREA_MAX]; scalar_tac
      simp only [this, ↓reduceIte]
      step as ⟨i1, hi1⟩
      by_cases hx : i1.val < extra.val
      · have : i1 < extra := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
        right; left; simp [segment.AREA_MAX] at hi1; omega
      · have : ¬ i1 < extra := by scalar_tac
        simp only [this, ↓reduceIte]
        step as ⟨i2, hi2⟩
        step with core.num.Usize.div_ceil.spec as ⟨i3, hi3⟩
        have hdc : i3.val = (i2.val + 3) / 4 := by rw [hi3, Nat.ceilDiv_eq_add_pred_div]; omega
        have hi3b : i3.val ≤ 10 := by
          have : (segment.AREA_MAX).val = 40 := by simp [segment.AREA_MAX]
          omega
        step with Usize.mul_spec (x := i3) (y := 4#usize) (by simp; scalar_tac) as ⟨i4, hi4⟩
        step with Usize.add_spec (x := segment.FIXED_LEN) (y := i4) (by simp [segment.FIXED_LEN_eq]; scalar_tac) as ⟨hl, hhl⟩
        obtain ⟨m, hm, hmv⟩ : ∃ m, segment.max_segment_len net = ok m ∧
            m.val = TcpProtoSpec.maxSegmentLen (netOf net) := by
          cases net <;> exact ⟨_, rfl, by simp [netOf, TcpProtoSpec.maxSegmentLen]⟩
        rw [hm, bind_ok]
        have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN_eq]
        have hA : (segment.AREA_MAX).val = 40 := by simp [segment.AREA_MAX]
        have hmx : 65515 ≤ m.val := by
          rw [hmv]; cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
        step as ⟨i6, hi6⟩
        by_cases hp : i6.val < payload.val
        · have : i6 < payload := by scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
          right; right; omega
        · have : ¬ i6 < payload := by scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
          refine ⟨by omega, by omega, by omega, by omega⟩

theorem copy_loop_spec (extra : Slice U8) (e : Usize) :
    ∀ k (bytes : Slice U8) (at' : Usize), at'.val + k = extra.length → e.val + extra.length ≤ bytes.length →
      segment.put_header_loop bytes extra e at' ⦃ b =>
        b.val = wr bytes.val (e.val + at'.val) (extra.val.drop at'.val) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro bytes at' hk hl
    rw [segment.put_header_loop]
    have : ¬ at' < Slice.len extra := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : extra.val.drop at'.val = [] := by simp; have : extra.val.length = extra.length := rfl; omega
    rw [this, wr_nil]
  | succ k ih =>
    intro bytes at' hk hl
    have hev : extra.val.length = extra.length := rfl
    have hav : bytes.val.length = bytes.length := rfl
    rw [segment.put_header_loop]
    have : at' < Slice.len extra := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step with upd bytes i2 x (by omega) as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    step with ih b1 a1 (by omega) (by rw [hb1, slice_len_set]; omega) as ⟨b2, hb2⟩
    rw [hb2, hb1, Slice.set_val_eq, hi2, ha1, set_wr _ _ _ (by omega)]
    rw [wr_wr' _ _ _ _ _ (by simp; omega) (by simp; omega)]
    rw [drop_cons_bang extra.val at'.val (by omega)]
    simp [hx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : at'.val < extra.val.length)]

/-- The twenty octets of the fixed header `put_header` writes, checksum zero. -/
def fixedHeader (o : segment.Outgoing) (hl : Nat) : List U8 :=
  Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++
    Wire.beBytes 4 o.sequence.val ++ Wire.beBytes 4 o.acknowledgment.val ++
    [Wire.byte (hl / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val ++ [0#u8, 0#u8] ++
    Wire.beBytes 2 o.urgent.val

@[simp] theorem fixedHeader_length (o : segment.Outgoing) (hl : Nat) : (fixedHeader o hl).length = 20 := by
  simp [fixedHeader, Wire.beBytes]

theorem wr_set' (l : List U8) (a i : Nat) (w : List U8) (x : U8) (hi : i = a + w.length)
    (h : a + w.length + 1 ≤ l.length) : (wr l a w).set i x = wr l a (w ++ [x]) := by
  subst hi; exact wr_set l a w x h

theorem put_header_spec (bytes : Slice U8) (o : segment.Outgoing) (extra : Slice U8) (hl : Usize)
    (hs : o.options.sack_len.val ≤ 4)
    (hfit : 20 + (optBytesR o.options).length + extra.length ≤ hl.val)
    (hpad : hl.val < 24 + (optBytesR o.options).length + extra.length) (h64 : hl.val < 64)
    (hlb : hl.val ≤ bytes.length) :
    segment.put_header bytes o extra hl ⦃ b =>
      b.val = wr bytes.val 0 (fixedHeader o hl.val ++ optBytesR o.options ++ extra.val ++
        List.replicate (hl.val - 20 - (optBytesR o.options).length - extra.length) 0#u8) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hev : extra.val.length = extra.length := rfl
  have hlen : ∀ (b : Slice U8) (z : List U8) (w : List U8) (a : Nat), z.length = bytes.length →
      b.val = wr z a w → a + w.length ≤ bytes.length → b.length = bytes.length := by
    intro b z w a hz hb ha
    have e := congrArg List.length hb
    rw [wr_length _ _ _ (by omega)] at e
    show b.val.length = _
    rw [e, hz]
  have e2 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
  have hsp : o.source_port.val < 65536 := by scalar_tac
  have hdp : o.destination_port.val < 65536 := by scalar_tac
  have hsq : o.sequence.val < 4294967296 := by scalar_tac
  have hak : o.acknowledgment.val < 4294967296 := by scalar_tac
  have hfl : o.flags.val < 256 := by scalar_tac
  have hwn : o.window.val < 65536 := by scalar_tac
  have hur : o.urgent.val < 65536 := by scalar_tac
  unfold segment.put_header
  simp only [lift, bind_ok]
  -- The last word zero.
  step as ⟨i, hi⟩
  step with put32_spec bytes i 0#u32 (by omega) as ⟨b0, hb0⟩
  have hz : Wire.beBytes 4 0 = [0#u8, 0#u8, 0#u8, 0#u8] := by simp [Wire.beBytes]; rfl
  rw [hz] at hb0
  have hZl : (wr bytes.val (hl.val - 4) [0#u8, 0#u8, 0#u8, 0#u8]).length = bytes.length := by
    rw [wr_length _ _ _ (by simp; omega)]
  have hb0l : b0.length = bytes.length := hlen b0 bytes.val _ _ hav (by rw [hb0, hi]) (by simp; omega)
  have hb0v : b0.val.length = bytes.length := hb0l
  -- The ports and Sequence Number.
  step as ⟨i2, hi2, _⟩
  step as ⟨i4, hi4, _⟩
  have hi2v : i2.val = o.source_port.val * 281474976710656 := by
    rw [hi2, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e2,
      show (2 : Nat) ^ 48 = 281474976710656 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hi4v : i4.val = o.destination_port.val * 4294967296 := by
    rw [hi4, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e2,
      show (2 : Nat) ^ 32 = 4294967296 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i5, hi5⟩
  step as ⟨i7, hi7⟩
  step with put64_spec b0 0#usize i7 (by rw [hb0l]; simp; omega) as ⟨b1, hb1⟩
  have hW0 : Wire.beBytes 8 i7.val = Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++
      Wire.beBytes 4 o.sequence.val := by
    rw [hi7, hi5, hi2v, hi4v, core.convert.num.FromU64U32.from_val_eq, List.append_assoc,
      show o.source_port.val * 281474976710656 + o.destination_port.val * 4294967296 + o.sequence.val =
        o.source_port.val * 256 ^ 6 + (o.destination_port.val * 256 ^ 4 + o.sequence.val) by ring,
      ← be_split 2 4 _ _ (by norm_num; omega)]
    exact be_split 2 6 _ _ (by norm_num; omega)
  rw [hW0] at hb1
  have hb1l : b1.length = bytes.length := hlen b1 _ _ _ hZl (by rw [hb1, hb0, hi]) (by simp [Wire.beBytes]; omega)
  -- Acknowledgment Number, Data Offset, the control bits and Window.
  step as ⟨i9, hi9, _⟩
  have hi9v : i9.val = o.acknowledgment.val * 4294967296 := by
    rw [hi9, Nat.shiftLeft_eq, core.convert.num.FromU64U32.from_val_eq, e2,
      show (2 : Nat) ^ 32 = 4294967296 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i10, hi10⟩
  step as ⟨i12, hi12, _⟩
  have hi11v : (UScalar.cast UScalarTy.U64 i10).val = hl.val / 4 := by
    rw [UScalar.cast_val_eq, hi10]
    rw [show (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hi12v : i12.val = hl.val / 4 * 268435456 := by
    rw [hi12, hi11v, Nat.shiftLeft_eq, e2, show (2 : Nat) ^ 28 = 268435456 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i13, hi13⟩
  step as ⟨i15, hi15, _⟩
  have hi15v : i15.val = o.flags.val * 65536 := by
    rw [hi15, Nat.shiftLeft_eq, core.convert.num.FromU64U8.from_val_eq, e2,
      show (2 : Nat) ^ 16 = 65536 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i16, hi16⟩
  step as ⟨i18, hi18⟩
  step with put64_spec b1 8#usize i18 (by rw [hb1l]; simp; omega) as ⟨b2, hb2⟩
  have hW1 : Wire.beBytes 8 i18.val = Wire.beBytes 4 o.acknowledgment.val ++
      ([Wire.byte (hl.val / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val) := by
    rw [hi18, hi16, hi13, hi9v, hi12v, hi15v, core.convert.num.FromU64U16.from_val_eq,
      show o.acknowledgment.val * 4294967296 + hl.val / 4 * 268435456 + o.flags.val * 65536 + o.window.val =
        o.acknowledgment.val * 256 ^ 4 + ((hl.val / 4 * 16) * 256 ^ 3 + (o.flags.val * 256 ^ 2 + o.window.val)) by
        ring,
      be_split 4 4 _ _ (by norm_num; omega),
      show (4 : Nat) = 1 + 3 from rfl, be_split 1 3 _ _ (by norm_num; omega),
      show (3 : Nat) = 1 + 2 from rfl, be_split 1 2 _ _ (by norm_num; omega)]
    simp [be_one_nat, Wire.byte_val_self]
  rw [hW1] at hb2
  rw [hb1, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)] at hb2
  have hb2l : b2.length = bytes.length := hlen b2 _ _ _ hZl (by rw [hb2, hb0, hi]) (by simp [Wire.beBytes]; omega)
  -- A zero checksum and Urgent Pointer.
  step with put32_spec b2 16#usize _ (by rw [hb2l]; simp; omega) as ⟨b3, hb3⟩
  have h00 : Wire.beBytes 2 0 = [0#u8, 0#u8] := by simp [Wire.beBytes]; rfl
  have hW2 : Wire.beBytes 4 (core.convert.num.FromU32U16.from o.urgent).val =
      [0#u8, 0#u8] ++ Wire.beBytes 2 o.urgent.val := by
    have hsp := be_split 2 2 0 o.urgent.val (by norm_num; omega)
    rw [Nat.zero_mul, Nat.zero_add, h00] at hsp
    rw [core.convert.num.FromU32U16.from_val_eq]
    exact hsp
  rw [hW2] at hb3
  rw [hb2, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)] at hb3
  have hH : Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++
      Wire.beBytes 4 o.sequence.val ++ (Wire.beBytes 4 o.acknowledgment.val ++
      ([Wire.byte (hl.val / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val)) ++
      ([0#u8, 0#u8] ++ Wire.beBytes 2 o.urgent.val) = fixedHeader o hl.val := by
    simp [fixedHeader]
  rw [hH] at hb3
  have hb3l : b3.length = bytes.length := hlen b3 _ _ _ hZl (by rw [hb3, hb0, hi]) (by simp; omega)
  -- The options and `extra`.
  step with put_options_spec b3 o.options hs (by rw [hb3l]; omega) as ⟨e, b4, he, hb4⟩
  have he' : e.val = 20 + (optBytesR o.options).length := he
  rw [hb3, wr_wr' _ _ _ _ _ (by simp) (by simp; omega)] at hb4
  have hb4l : b4.length = bytes.length := hlen b4 _ _ _ hZl (by rw [hb4, hb0, hi]) (by simp; omega)
  step with copy_loop_spec extra e extra.length b4 0#usize (by simp) (by rw [hb4l]; omega) as ⟨b5, hb5⟩
  rw [hb4, he, Nat.add_zero, List.drop_zero, wr_wr' _ _ _ _ _ (by simp) (by simp; omega)] at hb5
  rw [hb5, hb0, hi]
  rw [wr_pad bytes.val hl.val _ (by omega) (by simp; omega) (by simp; omega) (by omega)]
  have hc : hl.val - (fixedHeader o hl.val ++ optBytesR o.options ++ extra.val).length =
      hl.val - 20 - (optBytesR o.options).length - extra.length := by
    simp only [List.length_append, fixedHeader_length, hev]
    omega
  rw [hc]

/-- `fixed_sum` is the sum of the fixed header's words, modulo 65535. -/
theorem fixed_sum_spec (o : segment.Outgoing) (hl : Usize) (h64 : hl.val < 64) :
    segment.fixed_sum o hl ⦃ v =>
      v.val % 65535 = (Wire.words16 (fixedHeader o hl.val)).sum % 65535 ∧ v.val < 17179869184 ⦄ := by
  have m1 := words16_beBytes_mod 1 o.source_port.val
  have m2 := words16_beBytes_mod 1 o.destination_port.val
  have m3 := words16_beBytes_mod 2 o.sequence.val
  have m4 := words16_beBytes_mod 2 o.acknowledgment.val
  have m5 := words16_beBytes_mod 1 o.window.val
  have m6 := words16_beBytes_mod 1 o.urgent.val
  simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
    pow_one] at m1 m2 m3 m4 m5 m6
  have hw : (Wire.words16 (fixedHeader o hl.val)).sum = (Wire.words16 (Wire.beBytes 2 o.source_port.val)).sum +
      (Wire.words16 (Wire.beBytes 2 o.destination_port.val)).sum + (Wire.words16 (Wire.beBytes 4 o.sequence.val)).sum +
      (Wire.words16 (Wire.beBytes 4 o.acknowledgment.val)).sum + (hl.val / 4 * 16 * 256 + o.flags.val) +
      (Wire.words16 (Wire.beBytes 2 o.window.val)).sum + (Wire.words16 (Wire.beBytes 2 o.urgent.val)).sum := by
    simp only [fixedHeader]
    rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
    simp only [Wire.words16, List.sum_cons, List.sum_nil, Wire.byte_val]
    have : hl.val / 4 * 16 % 256 = hl.val / 4 * 16 := Nat.mod_eq_of_lt (by omega)
    rw [this]
    simp
  unfold segment.fixed_sum
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨off, hoff, _⟩
  step as ⟨i4, hi4⟩
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  step as ⟨i10, hi10, _⟩
  step as ⟨i11, hi11⟩
  step as ⟨i13, hi13⟩
  step as ⟨i15, hi15⟩
  step as ⟨v, hv⟩
  have hiv : i.val = hl.val / 4 := by simp [hi]
  have hoffv : off.val = hl.val / 4 * 16 := by
    rw [hoff, UScalar.cast_val_eq, Nat.shiftLeft_eq, hiv]
    have e1 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
    have e2 : (2 : Nat) ^ 4 = 16 := rfl
    have e3 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; rfl
    rw [e1, e2, e3]
    omega
  have h10 : i10.val = hl.val / 4 * 16 * 256 := by
    rw [hi10, U8.cast_U64_val_eq, Nat.shiftLeft_eq, hoffv]
    have e1 : (2 : Nat) ^ 8 = 256 := rfl
    have e2 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
    rw [e1, e2]
    omega
  simp only [U16.cast_U64_val_eq, U32.cast_U64_val_eq, U8.cast_U64_val_eq] at hi4 hi6 hi8 hi11 hi13 hi15 hv
  have b1 : o.source_port.val < 65536 := by scalar_tac
  have b2 : o.destination_port.val < 65536 := by scalar_tac
  have b3 : o.window.val < 65536 := by scalar_tac
  have b4 : o.urgent.val < 65536 := by scalar_tac
  have b5 : o.sequence.val < 4294967296 := by scalar_tac
  have b6 : o.acknowledgment.val < 4294967296 := by scalar_tac
  have b7 : o.flags.val < 256 := by scalar_tac
  refine ⟨?_, ?_⟩ <;> omega


end TcpSegmentRfc
