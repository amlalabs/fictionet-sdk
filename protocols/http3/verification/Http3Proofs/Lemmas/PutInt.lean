import Http3Proofs.Lemmas.Common
import QuicProofs.Lemmas.WriterFacts
import QuicProofs.Lemmas.WriterRfc
import CodecMeaning.Emit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The variable-length integer writer (RFC 9000 section 16)

QUIC's `PutInteger`, which every HTTP/3 writer uses, against
`Wire.Varint.Encodes`: `VarInt::emitter` accepts exactly the integers whose
width holds their value (`emitter_ok`, `emitter_err`), and the writer then
writes, across any calls with any rooms (`CodecMeaning.Writes`), the
big-endian octets of the value under the two bits that say the width, an
encoding RFC 9000 permits. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.PutInt

/-- The writer holds `n` octets still to write, the top `n` octets of its
`bytes`, which are those of `m`. -/
structure PutAt (p : quic.varint.PutInteger) (n m : Nat) : Prop where
  left : p.left.val = n
  le : n ≤ 8
  lt : m < 256 ^ n
  bytes : p.bytes.val = m * 2 ^ (64 - 8 * n)

theorem u8_sat_sub_val (a b : U8) :
    (core.num.U8.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U8.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U8.numBits
  scalar_tac

theorem put_next (p : quic.varint.PutInteger) (n m : Nat) (h : PutAt p (n + 1) m) :
    ∃ p', quic.varint.PutInteger.next p = ok (some (byte (m / 256 ^ n)), p') ∧
      PutAt p' n (m % 256 ^ n) := by
  have hl := h.left
  have hle := h.le
  have hlt := h.lt
  have hb := h.bytes
  have hne : ¬ p.left = 0#u8 := fun e => by rw [e] at hl; simp at hl
  obtain ⟨i1, hi1, hi1v, -⟩ := Library.ok_of_spec
    (U64.ShiftRight_IScalar_spec p.bytes 56#i32 (by decide) (by decide))
  obtain ⟨i2, hi2, hi2v, -⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec p.bytes 8#i32 (by decide) (by decide))
  have h256 : (256 : Nat) ^ (n + 1) = 256 ^ n * 256 := pow_succ _ _
  have hsh : (64 - 8 * (n + 1)) + 8 * n = 56 := by omega
  have hdiv : p.bytes.val / 2 ^ 56 = m / 256 ^ n := by
    rw [hb, ← hsh, pow_add, show (2 : Nat) ^ (8 * n) = 256 ^ n by rw [pow_mul]; norm_num]
    rw [Nat.mul_comm (2 ^ (64 - 8 * (n + 1))) (256 ^ n), Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  have hi1v' : i1.val = m / 256 ^ n := by
    rw [hi1v, Nat.shiftRight_eq_div_pow]
    exact hdiv
  have hcast : UScalar.cast .U8 i1 = byte (m / 256 ^ n) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, byte_val, hi1v']
    rfl
  have hi2v' : i2.val = (m % 256 ^ n) * 2 ^ (64 - 8 * n) := by
    rw [hi2v]
    simp only [Nat.shiftLeft_eq]
    have : (8#i32).toNat = 8 := rfl
    have hn64 : U64.numBits = 64 := by simp [U64.numBits]
    rw [this, hb, U64.size, hn64]
    have e1 : m * 2 ^ (64 - 8 * (n + 1)) * 2 ^ 8 = m * 2 ^ (64 - 8 * n) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [e1]
    have hm : m = m / 256 ^ n * 256 ^ n + m % 256 ^ n := (Nat.div_add_mod' m _).symm
    have e2 : (256 : Nat) ^ n * 2 ^ (64 - 8 * n) = 2 ^ 64 := by
      rw [show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [pow_mul]; norm_num, ← pow_add]; congr 1; omega
    conv_lhs => rw [hm]
    rw [Nat.add_mul, mul_assoc, e2, Nat.add_comm, Nat.mul_comm (m / 256 ^ n), Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have : m % 256 ^ n < 256 ^ n := Nat.mod_lt _ (by positivity)
    calc m % 256 ^ n * 2 ^ (64 - 8 * n) < 256 ^ n * 2 ^ (64 - 8 * n) :=
          Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      _ = 2 ^ 64 := e2
  have hsat : (core.num.U8.saturating_sub p.left 1#u8).val = n := by
    rw [u8_sat_sub_val, hl]; rfl
  refine ⟨⟨i2, core.num.U8.saturating_sub p.left 1#u8⟩, ?_, ⟨hsat, by omega,
    Nat.mod_lt _ (by positivity), hi2v'⟩⟩
  simp only [quic.varint.PutInteger.next, hne, ↓reduceIte, lift, bind_ok, hi1, hi2, hcast]

theorem put_next_zero (p : quic.varint.PutInteger) (h : p.left.val = 0) :
    quic.varint.PutInteger.next p = ok (none, p) := by
  have : p.left = 0#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp [quic.varint.PutInteger.next, this]

theorem drop_set_after {α : Type} (l : List α) (i : Nat) (x : α) (k : Nat) (h : i < k) :
    (l.set i x).drop k = l.drop k := by
  induction l generalizing i k with
  | nil => simp
  | cons y l ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => simp
      | succ i => simp only [List.set_cons_succ, List.drop_succ_cons]; exact ih i k (by omega)

/-- The writer's loop from octet `written` of the room. -/
theorem put_loop (n : Nat) : ∀ (p : quic.varint.PutInteger) (m : Nat) (out : Slice U8)
    (written : Usize), PutAt p n m → written.val ≤ out.val.length →
    ∃ p' out' w', quic.varint.PutInteger.write_loop p out written = ok (p', out', w') ∧
      w'.val = written.val + min n (out.val.length - written.val) ∧
      out'.val = out.val.take written.val ++ (beBytes n m).take (min n (out.val.length - written.val)) ++
        out.val.drop (written.val + min n (out.val.length - written.val)) ∧
      PutAt p' (n - min n (out.val.length - written.val))
        (m % 256 ^ (n - min n (out.val.length - written.val))) := by
  induction n with
  | zero =>
    intro p m out written h hw
    have hm : m = 0 := by have := h.lt; simp at this; omega
    refine ⟨p, out, written, ?_, by simp, by simp, by simpa [hm] using h⟩
    rw [quic.varint.PutInteger.write_loop]
    split
    · simp [put_next_zero p h.left]
    · rfl
  | succ n ih =>
    intro p m out written h hw
    by_cases hlt : written.val < out.val.length
    · obtain ⟨p1, hp1, hat1⟩ := put_next p n m h
      have hlen : written.val < out.length := hlt
      obtain ⟨out1, hu, hv⟩ := Library.ok_of_spec (Slice.update_spec out written
        (byte (m / 256 ^ n)) hlen)
      have hsat : (core.num.Usize.saturating_add written 1#usize).val = written.val + 1 := by
        rw [Library.usize_sat_add_val]; have := out.property; simp; omega
      obtain ⟨p', out', w', hrec, hw', hout', hat'⟩ := ih p1 (m % 256 ^ n) out1
        (core.num.Usize.saturating_add written 1#usize) hat1
        (by rw [hsat, hv]; simp [Slice.set_val_eq]; omega)
      have hl1 : out1.val.length = out.val.length := by rw [hv]; simp [Slice.set_val_eq]
      have hk : min (n + 1) (out.val.length - written.val) =
          1 + min n (out1.val.length - (written.val + 1)) := by rw [hl1]; omega
      have hK : min (n + 1) (out.val.length - written.val) =
          min n (out.val.length - (written.val + 1)) + 1 := by omega
      rw [hsat, hl1] at hw' hout' hat'
      have hout1 : out1.val = out.val.set written.val (byte (m / 256 ^ n)) := by
        rw [hv]; simp [Slice.set_val_eq]
      refine ⟨p', out', w', ?_, ?_, ?_, ?_⟩
      · rw [quic.varint.PutInteger.write_loop]
        have hc : written < Slice.len out := by scalar_tac
        simp only [hc, ↓reduceIte, hp1, bind_ok, hu, lift, uncurry_apply_pair]
        exact hrec
      · rw [hw', hK]; omega
      · rw [hout', hout1, Library.take_set_succ _ _ _ hlt, drop_set_after _ _ _ _ (by omega), hK,
          Wire.beBytes, List.take_succ_cons, ← beBytes_beNat.beBytes_mod n m]
        simp [Nat.add_assoc]; omega
      · rw [hK]
        have e : n + 1 - (min n (out.val.length - (written.val + 1)) + 1) =
            n - min n (out.val.length - (written.val + 1)) := by omega
        rw [e]
        have hd : 256 ^ (n - min n (out.val.length - (written.val + 1))) ∣ 256 ^ n :=
          Nat.pow_dvd_pow _ (by omega)
        rw [Nat.mod_mod_of_dvd _ hd] at hat'
        exact hat'
    · have hwl : written.val = out.val.length := by omega
      refine ⟨p, out, written, ?_, by simp [hwl], by simp [hwl], ?_⟩
      · rw [quic.varint.PutInteger.write_loop]
        have hc : ¬ written < Slice.len out := by scalar_tac
        simp only [hc, ↓reduceIte]
      · simp only [hwl, Nat.sub_self, Nat.min_zero, Nat.sub_zero]
        rw [Nat.mod_eq_of_lt h.lt]
        exact h

/-- A writer that holds the top `n` octets of `m` writes them, across any
calls with any rooms. -/
theorem put_writes (p : quic.varint.PutInteger) (n m : Nat) (h : PutAt p n m) :
    CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p (beBytes n m) := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ n m, PutAt e n m ∧ W = beBytes n m) ?_ ⟨n, m, h, rfl⟩
  rintro e W ⟨n, m, he, rfl⟩ out
  obtain ⟨p', out', w', hloop, hw', hout', hat'⟩ := put_loop n e m out 0#usize he (by simp)
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at hw' hout' hat'
  simp only [Nat.sub_zero, List.take_zero, List.nil_append, Nat.zero_add] at hw' hout' hat'
  refine ⟨w', decide (p'.left = 0#u8), p', out', ?_, ?_, ?_, ?_, ?_⟩
  · simp only [quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit.emit,
      quic.varint.PutInteger.write, hloop, bind_ok, uncurry_apply_pair]
  · rw [hw', Wire.length_beBytes]; omega
  · rw [hout', hw']
  · rw [Wire.length_beBytes, hw']
    have hl := hat'.left
    constructor
    · intro hd
      simp only [decide_eq_true_eq] at hd
      rw [hd] at hl
      simp at hl
      omega
    · intro hk
      simp only [decide_eq_true_eq]
      apply UScalar.eq_of_val_eq
      rw [hl]
      simp
      omega
  · refine ⟨n - min n out.val.length, m % 256 ^ (n - min n out.val.length), hat', ?_⟩
    rw [hw', beBytes_beNat.beBytes_mod]
    have := QuicWriterFacts.beBytes_drop m (min n out.val.length) (n - min n out.val.length)
    rw [show min n out.val.length + (n - min n out.val.length) = n by omega] at this
    exact this

/-- The octets of `v` in width `2^k`: the value under the two bits `k`. -/
def encOf (k : Nat) (v : Nat) : Wire.Bytes := beBytes (2 ^ k) (k * 2 ^ (8 * 2 ^ k - 2) + v)

theorem encOf_encodes (k : Fin 4) (v : Nat) (hv : v < 2 ^ (8 * 2 ^ k.val - 2)) :
    Wire.Varint.Encodes v (octs (encOf k.val v)) := by
  refine ⟨k, by simp [encOf], hv, ?_⟩
  rw [value_octs, encOf, beNat_beBytes]
  apply Nat.mod_eq_of_lt
  have hlt := QuicWriterRfc.tag_lt k v hv
  exact hlt

theorem shift_bound (x a b : Nat) (h : x < 2 ^ a) (hab : a + b = 64) : x * 2 ^ b < 2 ^ 64 := by
  rw [← hab, pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos b)

theorem shl_val (x : U64) (n : Nat) (y : I32) (hy : IScalar.toNat y = n) (h0 : 0 ≤ y.val)
    (h1 : y.val < 64) (hx : x.val * 2 ^ n < 2 ^ 64) :
    ∃ z : U64, x <<< y = ok z ∧ z.val = x.val * 2 ^ n := by
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec (U64.ShiftLeft_IScalar_spec x y h0 h1)
  refine ⟨z, hz, ?_⟩
  rw [hzv, hy, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  simpa [U64.size, U64.numBits] using hx

theorem or_add (v t : Nat) (k : Nat) (hv : v < 2 ^ k) : v ||| t * 2 ^ k = t * 2 ^ k + v := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq]
  exact (Nat.shiftLeft_add_eq_or_of_lt hv t).symm

/-- `VarInt::emitter` on an integer whose width holds its value: a writer of
its RFC 9000 encoding in that width. -/
theorem emitter_ok (v : quic.varint.VarInt) (k : Fin 4) (hw : v.width.val = 2 ^ k.val)
    (hv : v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    ∃ p, quic.varint.VarInt.emitter v = ok (.Ok p) ∧
      PutAt p v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val) := by
  obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (QuicWriterFacts.valid_spec v)
  have htrue : b = true := hbv.mpr ⟨k, hw, hv⟩
  subst htrue
  have hlt := QuicWriterRfc.tag_lt k v.value.val hv
  simp only [quic.varint.VarInt.emitter, quic.varint.PutInteger.new, hb, ↓reduceIte]
  fin_cases k
  · have hw1 : v.width = 1#u8 := UScalar.eq_of_val_eq (by rw [hw]; rfl)
    obtain ⟨z, hz, hzv⟩ := shl_val v.value 56 56#i32 rfl (by decide) (by decide)
      (by simp at hv; omega)
    simp only [hw1, hz, bind_ok]
    refine ⟨_, rfl, ⟨by simp, by simp, by simpa using hlt, by simp [hzv]⟩⟩
  · have hw2 : v.width = 2#u8 := UScalar.eq_of_val_eq (by rw [hw]; rfl)
    have hor : (v.value ||| 16384#u64).val = 1 * 2 ^ 14 + v.value.val := by
      rw [UScalar.val_or, show (16384#u64).val = 1 * 2 ^ 14 from rfl, or_add _ _ _ (by simpa using hv)]
    have hv' : v.value.val < 16384 := by simpa using hv
    obtain ⟨z, hz, hzv⟩ := shl_val (v.value ||| 16384#u64) 48 48#i32 rfl (by decide)
      (by decide) (by rw [hor]; exact shift_bound _ 16 48 (by norm_num; omega) rfl)
    simp only [hw2, hz, bind_ok, lift]
    refine ⟨_, rfl, ⟨by simp, by simp, by simpa using hlt, by simp [hzv, hor]⟩⟩
  · have hw4 : v.width = 4#u8 := UScalar.eq_of_val_eq (by rw [hw]; rfl)
    have hor : (v.value ||| 2147483648#u64).val = 2 * 2 ^ 30 + v.value.val := by
      have hv' : v.value.val < 2 ^ 31 := by
        have : v.value.val < 1073741824 := by simpa using hv
        norm_num; omega
      rw [UScalar.val_or, show (2147483648#u64).val = 1 * 2 ^ 31 from rfl, or_add _ _ _ hv']
      norm_num
    have hv' : v.value.val < 1073741824 := by simpa using hv
    obtain ⟨z, hz, hzv⟩ := shl_val (v.value ||| 2147483648#u64) 32 32#i32 rfl
      (by decide) (by decide) (by rw [hor]; exact shift_bound _ 32 32 (by norm_num; omega) rfl)
    simp only [hw4, hz, bind_ok, lift]
    refine ⟨_, rfl, ⟨by simp, by simp, by simpa using hlt, by simp [hzv, hor]⟩⟩
  · have hw8 : v.width = 8#u8 := UScalar.eq_of_val_eq (by rw [hw]; rfl)
    have hor : (v.value ||| 13835058055282163712#u64).val = 3 * 2 ^ 62 + v.value.val := by
      rw [UScalar.val_or, show (13835058055282163712#u64).val = 3 * 2 ^ 62 from rfl,
        or_add _ _ _ (by simpa using hv)]
    simp only [hw8, bind_ok, lift]
    split <;> (try (exfalso; simp (config := { decide := true }) at *; done))
    refine ⟨_, rfl, ⟨by simp, by simp, by simpa using hlt, by simp [hor]⟩⟩

/-- `VarInt::emitter` on an integer whose width is not one RFC 9000 has or
does not hold its value: refused. -/
theorem emitter_err (v : quic.varint.VarInt)
    (h : ¬ ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    quic.varint.VarInt.emitter v = ok (.Err .Size) := by
  obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (QuicWriterFacts.valid_spec v)
  have hf : b = false := by
    cases b
    · rfl
    · exact absurd (hbv.mp rfl) h
  subst hf
  simp [quic.varint.VarInt.emitter, quic.varint.PutInteger.new, hb]

end Http3Rfc.PutInt
