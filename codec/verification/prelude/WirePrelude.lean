module

public import Aeneas

@[expose] public section

/-! # The wire prelude

One definition each of what every wire spec talks about: bytes, unsigned
numbers written in big-endian or little-endian byte order, and spans of a
message. Specs import this file instead of defining their own, and codec's
meaning theorems state what each parser reads in these terms, so a spec and
the code meet without a conversion.

The byte type is the one the Aeneas translation reads (`Aeneas.Std.U8`).
This file imports no translation. -/

namespace Wire

open Aeneas.Std

/-! ## Bytes -/

/-- One octet on the wire. -/
abbrev Byte := U8

/-- An octet string, first octet first. -/
abbrev Bytes := List Byte

/-- The octet holding the low eight bits of `n`. -/
def byte (n : Nat) : Byte := ⟨BitVec.ofNat 8 n⟩

theorem byte_val (n : Nat) : (byte n).val = n % 256 := by
  show (BitVec.ofNat 8 n).toNat = n % 256
  rw [BitVec.toNat_ofNat]

theorem val_lt (b : Byte) : b.val < 256 := by
  scalar_tac

theorem byte_val_self (b : Byte) : byte b.val = b := by
  apply UScalar.eq_of_val_eq
  rw [byte_val]
  exact Nat.mod_eq_of_lt (val_lt b)

/-! ## Big-endian numbers -/

/-- The number whose base-256 digits are the bytes, most significant first. -/
def beNat (l : Bytes) : Nat := l.foldl (fun acc b => acc * 256 + b.val) 0

/-- The `w` bytes of `n` modulo `256 ^ w`, most significant first. -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => byte (n / 256 ^ w) :: beBytes w n

theorem foldl_be (acc : Nat) (l : Bytes) :
    l.foldl (fun acc b => acc * 256 + b.val) acc = acc * 256 ^ l.length + beNat l := by
  induction l generalizing acc with
  | nil => simp [beNat]
  | cons b l ih =>
    simp only [List.foldl_cons, beNat, List.length_cons]
    rw [ih, ih (0 * 256 + b.val)]
    simp only [zero_mul, zero_add, pow_succ]
    ring

@[simp] theorem beNat_nil : beNat [] = 0 := rfl

theorem beNat_cons (b : Byte) (l : Bytes) :
    beNat (b :: l) = b.val * 256 ^ l.length + beNat l := by
  simp only [beNat, List.foldl_cons]
  rw [foldl_be]
  simp [beNat]

theorem beNat_append (a b : Bytes) :
    beNat (a ++ b) = beNat a * 256 ^ b.length + beNat b := by
  simp only [beNat, List.foldl_append]
  rw [foldl_be]
  rfl

theorem beNat_append_byte (a : Bytes) (b : Byte) :
    beNat (a ++ [b]) = beNat a * 256 + b.val := by
  rw [beNat_append]
  simp [beNat]

theorem beNat_lt (l : Bytes) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [beNat_cons, List.length_cons, pow_succ]
    have hb := val_lt b
    have : b.val * 256 ^ l.length + beNat l < (b.val + 1) * 256 ^ l.length := by
      rw [add_mul, one_mul]; omega
    calc b.val * 256 ^ l.length + beNat l < (b.val + 1) * 256 ^ l.length := this
      _ ≤ 256 * 256 ^ l.length := Nat.mul_le_mul_right _ hb
      _ = 256 ^ l.length * 256 := Nat.mul_comm _ _

@[simp] theorem length_beBytes (w n : Nat) : (beBytes w n).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [beBytes, ih]

theorem beNat_beBytes (w n : Nat) : beNat (beBytes w n) = n % 256 ^ w := by
  induction w with
  | zero => simp [beBytes, Nat.mod_one]
  | succ w ih =>
    rw [beBytes, beNat_cons, length_beBytes, ih, byte_val, pow_succ, Nat.mod_mul]
    ring

/-- Only the low `w` bytes of `n` are written. -/
theorem beBytes_beNat.beBytes_mod : ∀ (w n : Nat), beBytes w (n % 256 ^ w) = beBytes w n := by
  intro w
  induction w with
  | zero => intro n; rfl
  | succ w ih =>
    intro n
    simp only [beBytes]
    congr 1
    · apply UScalar.eq_of_val_eq
      rw [byte_val, byte_val, pow_succ, Nat.mod_mul_right_div_self]
      simp [Nat.mod_mod_of_dvd]
    · rw [← ih n, ← ih (n % 256 ^ (w + 1)), pow_succ, Nat.mod_mul_right_mod]

theorem beBytes_beNat (l : Bytes) : beBytes l.length (beNat l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, beBytes, beNat_cons]
    have hl := beNat_lt l
    have hp : 0 < 256 ^ l.length := pow_pos (by norm_num) _
    have hd : (b.val * 256 ^ l.length + beNat l) / 256 ^ l.length = b.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl, zero_add]
    have hm : (b.val * 256 ^ l.length + beNat l) % 256 ^ l.length = beNat l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    rw [hd, byte_val_self]
    congr 1
    have := beBytes_beNat.beBytes_mod l.length (b.val * 256 ^ l.length + beNat l)
    rw [← this, hm, ih]

/-! ## Little-endian numbers -/

/-- The number whose base-256 digits are the bytes, least significant first. -/
def leNat : Bytes → Nat
  | [] => 0
  | b :: l => b.val + 256 * leNat l

/-- The `w` bytes of `n` modulo `256 ^ w`, least significant first. -/
def leBytes : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => byte n :: leBytes w (n / 256)

theorem leNat_eq_beNat_reverse (l : Bytes) : leNat l = beNat l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [leNat, List.reverse_cons, beNat_append_byte, ih]
    ring

theorem leNat_nil : leNat [] = 0 := rfl

theorem leNat_append_byte (a : Bytes) (b : Byte) :
    leNat (a ++ [b]) = leNat a + b.val * 256 ^ a.length := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih =>
    simp only [List.cons_append, leNat, ih, List.length_cons, pow_succ]
    ring

theorem leNat_lt (l : Bytes) : leNat l < 256 ^ l.length := by
  rw [leNat_eq_beNat_reverse, ← List.length_reverse]
  exact beNat_lt _

@[simp] theorem length_leBytes (w n : Nat) : (leBytes w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [leBytes, ih]

theorem leNat_leBytes (w n : Nat) : leNat (leBytes w n) = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [leBytes, leNat, Nat.mod_one]
  | succ w ih =>
    rw [leBytes, leNat, ih, byte_val, pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]

theorem leBytes_leNat (l : Bytes) : leBytes l.length (leNat l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, leBytes, leNat]
    have hb := val_lt b
    have hd : (b.val + 256 * leNat l) / 256 = leNat l := by omega
    rw [hd, ih]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [byte_val]
    omega

/-! ## One byte of a number -/

/-- Byte `i` of a number written big-endian in `w` bytes holds the digit of
`256 ^ (w - 1 - i)`. -/
theorem beBytes_getElem? (w n i : Nat) (h : i < w) :
    (beBytes w n)[i]? = some (byte (n / 256 ^ (w - 1 - i))) := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero => simp [beBytes]
    | succ j =>
      rw [beBytes, List.getElem?_cons_succ, ih j (by omega),
        show w + 1 - 1 - (j + 1) = w - 1 - j by omega]

/-- Byte `i` of a number written little-endian holds the digit of
`256 ^ i`. -/
theorem leBytes_getElem? (w n i : Nat) (h : i < w) :
    (leBytes w n)[i]? = some (byte (n / 256 ^ i)) := by
  induction w generalizing n i with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero => simp [leBytes]
    | succ j =>
      rw [leBytes, List.getElem?_cons_succ, ih (n / 256) j (by omega), Nat.div_div_eq_div_mul,
        pow_succ', Nat.mul_comm]

/-! ## Spans -/

/-- The bytes from position `start` up to, not including, position `stop`. -/
structure Span where
  start : Nat
  stop : Nat
deriving DecidableEq, Repr

/-- How many bytes a span covers. -/
def Span.len (s : Span) : Nat := s.stop - s.start

/-- The bytes of `l` a span covers. -/
def Span.of (s : Span) (l : Bytes) : Bytes := (l.drop s.start).take s.len

/-- The same bytes, counted from `k` positions earlier. -/
def Span.shift (s : Span) (k : Nat) : Span := ⟨s.start + k, s.stop + k⟩

theorem Span.len_shift (s : Span) (k : Nat) : (s.shift k).len = s.len := by
  simp only [Span.shift, Span.len]
  omega

theorem Span.of_shift (s : Span) (a l : Bytes) : (s.shift a.length).of (a ++ l) = s.of l := by
  rw [Span.of, Span.of, Span.len_shift]
  simp only [Span.shift, List.drop_append]
  simp

theorem Span.length_of (s : Span) (l : Bytes) (h : s.stop ≤ l.length) :
    (s.of l).length = s.len := by
  simp only [Span.of, Span.len, List.length_take, List.length_drop]
  omega

/-! ## The Internet checksum (RFC 1071) -/

/-- The 16-bit words of a byte string, each pair of bytes one word with the
first byte high. A final odd byte is the high byte of a last word whose low
byte is zero (RFC 1071 section 1). -/
def words16 : Bytes → List Nat
  | [] => []
  | [a] => [a.val * 256]
  | a :: b :: l => (a.val * 256 + b.val) :: words16 l

/-- Adds the carries above the low 16 bits back into them until none are
left (RFC 1071 section 4.1: `while (sum>>16) sum = (sum & 0xffff) + (sum >> 16)`). -/
def foldCarries (n : Nat) : Nat :=
  if h : n < 65536 then n else foldCarries (n % 65536 + n / 65536)
termination_by n
decreasing_by omega

/-- The 16-bit one's-complement sum of the words of `l`: the words added,
then the carries folded back in (RFC 1071 sections 1 and 4.1). -/
def onesSum (l : Bytes) : Nat := foldCarries (words16 l).sum

/-- The Internet checksum of `l`: the 16-bit one's complement of its
one's-complement sum (RFC 1071 section 1). -/
def internetChecksum (l : Bytes) : Nat := 65535 - onesSum l

/-- Folding the carries leaves zero for zero, and otherwise the number in
1 through 65535 that is equal to `n` modulo 65535. -/
theorem foldCarries_eq (n : Nat) :
    foldCarries n = if n = 0 then 0 else (n - 1) % 65535 + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [foldCarries]
    by_cases h : n < 65536
    · simp only [h, ↓reduceDIte]
      split <;> omega
    · simp only [h, ↓reduceDIte]
      rw [ih _ (by omega)]
      split <;> split <;> omega

theorem foldCarries_lt (n : Nat) : foldCarries n < 65536 := by
  rw [foldCarries_eq]
  split <;> omega

theorem foldCarries_of_lt {n : Nat} (h : n < 65536) : foldCarries n = n := by
  rw [foldCarries]
  simp [h]

/-- Carries folded early or late give the same sum. -/
theorem foldCarries_add_left (a b : Nat) :
    foldCarries (foldCarries a + b) = foldCarries (a + b) := by
  rw [foldCarries_eq a]
  rw [foldCarries_eq, foldCarries_eq (a + b)]
  split <;> split <;> split <;> omega

/-- A carry out of the low 16 bits weighs one. -/
theorem foldCarries_carry (a x : Nat) :
    foldCarries (a + x * 65536) = foldCarries (a + x) := by
  rw [foldCarries_eq, foldCarries_eq]
  split <;> split <;> omega

/-- A carry out of the low 32 bits weighs one too. -/
theorem foldCarries_carry32 (a x : Nat) :
    foldCarries (a + x * 4294967296) = foldCarries (a + x) := by
  rw [show x * 4294967296 = (x * 65536) * 65536 by ring, foldCarries_carry, foldCarries_carry]

/-- Adding the bits above the low 32 back into them leaves the folded sum
as it was. -/
theorem foldCarries_fold32 (x y : Nat) :
    foldCarries (x % 4294967296 + x / 4294967296 + y) = foldCarries (x + y) := by
  have h := foldCarries_carry32 (x % 4294967296 + y) (x / 4294967296)
  rw [show x % 4294967296 + x / 4294967296 + y = x % 4294967296 + y + x / 4294967296 by omega,
    ← h]
  congr 1
  omega

/-- Four bytes read as one big-endian 32-bit number add to a sum as their
two 16-bit words do. -/
theorem foldCarries_beNat_four (a : Nat) (l : Bytes) (h : l.length = 4) :
    foldCarries (a + beNat l) = foldCarries (a + (words16 l).sum) := by
  match l, h with
  | [b0, b1, b2, b3], _ =>
    simp only [beNat, List.foldl_cons, List.foldl_nil, words16, List.sum_cons, List.sum_nil]
    rw [show 0 * 256 + b0.val = b0.val by omega,
      show a + (((b0.val * 256 + b1.val) * 256 + b2.val) * 256 + b3.val) =
        (a + (b2.val * 256 + b3.val)) + (b0.val * 256 + b1.val) * 65536 by ring,
      foldCarries_carry]
    congr 1
    ring

/-- The words of an even number of bytes followed by more bytes. -/
theorem words16_append : ∀ (a b : Bytes), a.length % 2 = 0 →
    words16 (a ++ b) = words16 a ++ words16 b
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: l, b, h => by
    simp only [List.cons_append, words16, List.cons.injEq, true_and]
    exact words16_append l b (by simp only [List.length_cons] at h; omega)

/-- The sum of the words of an even number of bytes followed by more. -/
theorem words16_sum_append (a b : Bytes) (h : a.length % 2 = 0) :
    (words16 (a ++ b)).sum = (words16 a).sum + (words16 b).sum := by
  rw [words16_append a b h, List.sum_append]

end Wire
