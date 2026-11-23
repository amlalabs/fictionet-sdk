import CodecMeaning.Crc
import LinkWire
import PzProofs

/-! # The FCS of IEEE 802.3 clause 3.2.9 and `checksum::Crc32`

`Link.Eth.crcBits` is the clause's definition: the bits of the frame, the
first 32 complemented, times x^32, divided by G(x) one bit at a time
(`Link.Eth.divStep`), the remainder complemented. `Crc32` keeps a reflected
register instead: each byte is added to its low end, then the register
takes eight steps (`CodecMeaning.Crc.crcStep`), starting from all ones and
complemented when read.

The register in reflected order is the remainder with x^31 first
(`regBits`): one step of long division is `augStep` (`regBits_aug`). The
register algorithm adds each message bit at the top before its step
(`dirStep`); long division of a message followed by 32 zero bits is the
register algorithm on the message (`aug_dir`), both being linear over
GF(2). Complementing the first 32 bits is the same as starting the register
at all ones (`dir_aug`, `aug_ones`). So the clause's CRC is the complement
of the register `Crc32` ends with (`crcBits_eq`), for every frame of at
least 32 bits. -/

open Aeneas Aeneas.Std Result
open CodecMeaning.Crc

namespace LinkEthCrc

/-- The register as the list of its coefficients, x^31 first: bit 0 first. -/
def regBits (s : BitVec 32) : List Bool := (List.range 32).map s.getLsbD

/-- The IEEE polynomial, reflected. -/
def ieee : BitVec 32 := 0xEDB88320#32

/-- One step of long division: the next message bit shifted in at x^0. -/
def augStep (s : BitVec 32) (m : Bool) : BitVec 32 :=
  let sh := (s >>> 1) ^^^ (if m then 0x80000000#32 else 0#32)
  if s.getLsbD 0 then sh ^^^ ieee else sh

theorem generator_bits (i : Nat) (h : i < 32) :
    Link.Eth.generatorLow[i]'(by simp [Link.Eth.generatorLow]; exact h) = ieee.getLsbD i := by
  simp only [Link.Eth.generatorLow, List.getElem_map, List.getElem_range]
  revert i
  decide

theorem regBits_head (s : BitVec 32) : (regBits s).headD false = s.getLsbD 0 := by
  simp [regBits, List.range_succ_eq_map]

theorem high_bit_low (m : Bool) (i : Nat) (hi : i < 31) :
    (if m then 0x80000000#32 else 0#32).getLsbD i = false := by
  cases m
  · simp
  · simp only [↓reduceIte]
    revert i
    decide

theorem shifted_bit (s : BitVec 32) (m : Bool) (i : Nat) (h : i < 32) :
    ((s >>> 1) ^^^ (if m then 0x80000000#32 else 0#32)).getLsbD i =
      ((regBits s).tail ++ [m])[i]'(by simp [regBits]; omega) := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 31
  · rw [List.getElem_append_left (by simp [regBits]; omega)]
    simp only [regBits, List.getElem_tail, List.getElem_map, List.getElem_range]
    rw [high_bit_low m i hi, Bool.xor_false, Nat.add_comm]
  · have hi' : i = 31 := by omega
    subst hi'
    rw [List.getElem_append_right (by simp [regBits])]
    cases m
    · simp
    · simp

theorem divStep_reg (s : BitVec 32) (m : Bool) : Link.Eth.divStep (regBits s) m =
    if s.getLsbD 0 then List.zipWith (fun a g => a != g) ((regBits s).tail ++ [m]) Link.Eth.generatorLow
    else (regBits s).tail ++ [m] := by
  simp only [Link.Eth.divStep, regBits_head]

theorem regBits_get (s : BitVec 32) (i : Nat) (h : i < (regBits s).length) :
    (regBits s)[i] = s.getLsbD i := by
  simp [regBits]

theorem regBits_aug (s : BitVec 32) (m : Bool) : regBits (augStep s m) = Link.Eth.divStep (regBits s) m := by
  rw [divStep_reg]
  have hlen : (regBits (augStep s m)).length = 32 := by simp [regBits]
  by_cases hs : s.getLsbD 0 = true
  · rw [ite_eq_left hs]
    apply List.ext_getElem
    · simp [regBits, Link.Eth.generatorLow]
    · intro i h1 h2
      rw [regBits_get, List.getElem_zipWith]
      simp only [augStep, hs, ↓reduceIte, BitVec.getLsbD_xor]
      rw [← BitVec.getLsbD_xor, shifted_bit s m i (by omega), generator_bits i (by omega)]
  · rw [ite_eq_right hs]
    apply List.ext_getElem
    · simp [regBits]
    · intro i h1 h2
      rw [regBits_get]
      simp only [augStep, hs, Bool.false_eq_true, ↓reduceIte]
      exact shifted_bit s m i (by omega)

/-- One step of the register as the table code runs it: the message bit
added at the low end, then a reflected step. -/
def dirStep (s : BitVec 32) (m : Bool) : BitVec 32 :=
  reflectedBit ieee (s ^^^ (if m then 1#32 else 0#32))

theorem augStep_xor (a b : BitVec 32) (x y : Bool) :
    augStep (a ^^^ b) (x ^^ y) = augStep a x ^^^ augStep b y := by
  simp only [augStep, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases x <;> cases y <;>
    simp [BitVec.xor_assoc, BitVec.xor_comm, bv_xor_left_comm, bv_xor_cancel_left]

theorem dirStep_eq (s : BitVec 32) (m : Bool) :
    dirStep s m = augStep s false ^^^ (if m then ieee else 0#32) := by
  have h1 : reflectedBit ieee 1#32 = ieee := by decide
  have h0 : reflectedBit ieee 0#32 = 0#32 := by decide
  simp only [dirStep, augStep, reflectedBit_xor]
  have hr : reflectedBit ieee s = if s.getLsbD 0 then s >>> 1 ^^^ ieee else s >>> 1 := by
    simp only [reflectedBit, and_one_eq_zero]
    cases s.getLsbD 0 <;> simp [BitVec.xor_comm]
  rw [hr]
  cases m <;> simp [h0, h1]

theorem fold_lin (f : BitVec 32 → Bool → BitVec 32)
    (hf : ∀ a b x y, f (a ^^^ b) (x ^^ y) = f a x ^^^ f b y) :
    ∀ (u v : List Bool) (a b : BitVec 32), u.length = v.length →
      (List.zipWith (· ^^ ·) u v).foldl f (a ^^^ b) = u.foldl f a ^^^ v.foldl f b
  | [], [], _, _, _ => rfl
  | x :: u, y :: v, a, b, h => by
    simp only [List.zipWith_cons_cons, List.foldl_cons, hf]
    exact fold_lin f hf u v _ _ (by simpa using h)

def zeros : List Bool := List.replicate 32 false

theorem zipWith_zeros : List.zipWith (· ^^ ·) zeros zeros = zeros := by decide +kernel

theorem aug_zeros_xor (a b : BitVec 32) :
    zeros.foldl augStep (a ^^^ b) = zeros.foldl augStep a ^^^ zeros.foldl augStep b := by
  rw [← fold_lin augStep augStep_xor zeros zeros a b rfl, zipWith_zeros]

theorem aug_top : zeros.foldl augStep 0x80000000#32 = ieee := by decide +kernel

theorem aug_ones : (List.replicate 32 true).foldl augStep 0#32 = BitVec.allOnes 32 := by
  decide +kernel

theorem aug_zero : zeros.foldl augStep 0#32 = 0#32 := by decide +kernel

theorem zeros_cons : false :: zeros = zeros ++ [false] := by decide

theorem aug_step_zeros (r : BitVec 32) (m : Bool) :
    zeros.foldl augStep (augStep r m) = dirStep (zeros.foldl augStep r) m := by
  have hsplit : augStep r m = augStep r false ^^^ augStep 0#32 m := by
    rw [← augStep_xor, BitVec.xor_zero, Bool.false_xor]
  have hshift : zeros.foldl augStep (augStep r false) = augStep (zeros.foldl augStep r) false := by
    rw [← List.foldl_cons, zeros_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hsplit, aug_zeros_xor, hshift, dirStep_eq]
  cases m
  · rw [show augStep 0#32 false = 0#32 by decide, aug_zero]
    rfl
  · rw [show augStep 0#32 true = 0x80000000#32 by decide, aug_top]
    rfl

/-- Long division of the message followed by 32 zeros is the register
algorithm on the message from the remainder of 32 zeros. -/
theorem aug_dir (w : List Bool) (r : BitVec 32) :
    (w ++ zeros).foldl augStep r = w.foldl dirStep (zeros.foldl augStep r) := by
  induction w generalizing r with
  | nil => rfl
  | cons m w ih =>
    rw [List.cons_append, List.foldl_cons, ih, List.foldl_cons, aug_step_zeros]

theorem dirStep_xor (a b : BitVec 32) (x y : Bool) :
    dirStep (a ^^^ b) (x ^^ y) = dirStep a x ^^^ dirStep b y := by
  simp only [dirStep, ← reflectedBit_xor]
  congr 1
  cases x <;> cases y <;> simp [BitVec.xor_comm, bv_xor_left_comm]

theorem dirStep_false (t : BitVec 32) : dirStep t false = augStep t false := by
  rw [dirStep_eq]
  exact BitVec.xor_zero

theorem dir_false : ∀ (l : List Bool) (_ : ∀ x ∈ l, x = false) (t : BitVec 32),
    l.foldl dirStep t = l.foldl augStep t
  | [], _, _ => by simp only [List.foldl_nil]
  | x :: l, hl, t => by
    have hx : x = false := hl x List.mem_cons_self
    have ih := dir_false l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [List.foldl_cons, hx, dirStep_false, ih]

theorem dir_zeros (s : BitVec 32) : zeros.foldl dirStep s = zeros.foldl augStep s :=
  dir_false zeros (fun _ hx => List.eq_of_mem_replicate hx) s

theorem zipWith_zeros_left (w : List Bool) (h : w.length = 32) :
    List.zipWith (· ^^ ·) zeros w = w := by
  apply List.ext_getElem
  · simp [zeros, h]
  · intro i h1 h2
    simp only [zeros, List.getElem_zipWith, List.getElem_replicate, Bool.false_xor]

/-- 32 bits through the register algorithm are long division of them
added to the register. -/
theorem dir_aug (w : List Bool) (hw : w.length = 32) (s : BitVec 32) :
    w.foldl dirStep s = zeros.foldl augStep (s ^^^ w.foldl augStep 0#32) := by
  have h1 : w.foldl dirStep s = zeros.foldl dirStep s ^^^ w.foldl dirStep 0#32 := by
    rw [← fold_lin dirStep dirStep_xor zeros w s 0#32 (by simp [zeros, hw]),
      zipWith_zeros_left w hw, BitVec.xor_zero]
  have h2 : w.foldl dirStep 0#32 = zeros.foldl augStep (w.foldl augStep 0#32) := by
    rw [show w.foldl dirStep 0#32 = w.foldl dirStep (zeros.foldl augStep 0#32) by rw [aug_zero],
      ← aug_dir, List.foldl_append]
  rw [h1, dir_zeros, h2, aug_zeros_xor]

theorem ofNat_shr (n : Nat) (h : n < 2 ^ 32) :
    BitVec.ofNat 32 n >>> 1 = BitVec.ofNat 32 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_one]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem bit_step (s : BitVec 32) (n : Nat) (h : n < 2 ^ 32) :
    reflectedBit ieee (s ^^^ BitVec.ofNat 32 n) =
      dirStep s (n.testBit 0) ^^^ BitVec.ofNat 32 (n / 2) := by
  have hl : (s ^^^ BitVec.ofNat 32 n).getLsbD 0 =
      (s ^^^ (if n.testBit 0 then 1#32 else 0#32)).getLsbD 0 := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    cases n.testBit 0 <;> simp
  have hr : (s ^^^ BitVec.ofNat 32 n) >>> 1 =
      ((s ^^^ (if n.testBit 0 then 1#32 else 0#32)) >>> 1) ^^^ BitVec.ofNat 32 (n / 2) := by
    rw [BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib, ofNat_shr n h]
    have he : (if n.testBit 0 then 1#32 else 0#32) >>> 1 = 0#32 := by
      cases n.testBit 0 <;> decide
    rw [he, BitVec.xor_zero]
  unfold dirStep reflectedBit
  simp only [and_one_eq_zero, hl, hr]
  generalize (s ^^^ if n.testBit 0 = true then 1#32 else 0#32).getLsbD 0 = c
  cases c <;> simp only [↓reduceIte, Bool.true_eq_false, BitVec.xor_assoc]

/-- `k` message bits, least significant first, through the register
algorithm are `k` steps of the register with them added. -/
theorem bits_fold (k : Nat) (hk : k ≤ 32) (s : BitVec 32) (n : Nat) (hn : n < 2 ^ k) :
    ((List.range k).map n.testBit).foldl dirStep s = reflectedBits ieee k (s ^^^ BitVec.ofNat 32 n) := by
  induction k generalizing s n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this
    simp only [List.range_zero, List.map_nil, List.foldl_nil, reflectedBits]
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.xor_zero]
  | succ k ih =>
    have hn32 : n < 2 ^ 32 :=
      Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hk)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have hmap : (n.testBit ∘ Nat.succ) = (n / 2).testBit := by
      funext i
      simp [Function.comp, Nat.testBit_succ]
    rw [hmap, ih (by omega) _ _ (by rw [Nat.pow_succ] at hn; omega), reflectedBits, bit_step s n hn32]

def octetStep (s : BitVec 32) (x : UInt8) : BitVec 32 := crcStep ieee s x.toNat

theorem octet_fold (s : BitVec 32) (x : UInt8) : (Link.Eth.octetBits x).foldl dirStep s = octetStep s x := by
  rw [Link.Eth.octetBits, bits_fold 8 (by decide) s x.toNat x.toNat_lt]
  rfl

theorem bitsOf_fold (b : List UInt8) (s : BitVec 32) :
    (Link.Eth.bitsOf b).foldl dirStep s = b.foldl octetStep s := by
  induction b generalizing s with
  | nil => simp only [Link.Eth.bitsOf, List.flatMap_nil, List.foldl_nil]
  | cons x b ih =>
    rw [Link.Eth.bitsOf, List.flatMap_cons, List.foldl_append, ← Link.Eth.bitsOf, octet_fold, ih,
      List.foldl_cons]

theorem reg_fold (l : List Bool) (s : BitVec 32) :
    l.foldl Link.Eth.divStep (regBits s) = regBits (l.foldl augStep s) := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil]
  | cons m l ih => rw [List.foldl_cons, List.foldl_cons, ← regBits_aug, ih]

theorem regBits_zero : regBits 0#32 = List.replicate 32 false := by decide

theorem regBits_not (s : BitVec 32) : (regBits s).map (! ·) = regBits (~~~ s) := by
  simp only [regBits, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp, BitVec.getLsbD_not]
  simp at hi
  simp [hi]

theorem length_bitsOf (b : List UInt8) : (Link.Eth.bitsOf b).length = 8 * b.length := by
  induction b with
  | nil => simp [Link.Eth.bitsOf]
  | cons x b ih =>
    rw [Link.Eth.bitsOf, List.flatMap_cons, List.length_append, ← Link.Eth.bitsOf, ih]
    simp [Link.Eth.octetBits]
    omega

theorem not_eq_zipWith (f : List Bool) (h : f.length = 32) :
    f.map (! ·) = List.zipWith (· ^^ ·) (List.replicate 32 true) f := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_replicate, Bool.true_xor]

theorem polyRem_eq (l : List Bool) : Link.Eth.polyRem l = regBits (l.foldl augStep 0#32) := by
  rw [Link.Eth.polyRem, ← regBits_zero, reg_fold]

/-- The CRC of IEEE 802.3 clause 3.2.9 is the register the table code
keeps, started at all ones, complemented. -/
theorem crcBits_eq (b : List UInt8) (hb : 4 ≤ b.length) :
    Link.Eth.crcBits b = regBits (~~~ (b.foldl octetStep (BitVec.allOnes 32))) := by
  have hlen : 32 ≤ (Link.Eth.bitsOf b).length := by rw [length_bitsOf]; omega
  have hf : ((Link.Eth.bitsOf b).take 32).length = 32 := by simp; omega
  simp only [Link.Eth.crcBits]
  rw [polyRem_eq, regBits_not, List.append_assoc, List.foldl_append,
    show List.replicate 32 false = zeros from rfl, aug_dir]
  have hc : (((Link.Eth.bitsOf b).take 32).map (! ·)).foldl augStep 0#32 =
      BitVec.allOnes 32 ^^^ ((Link.Eth.bitsOf b).take 32).foldl augStep 0#32 := by
    rw [not_eq_zipWith _ hf, ← BitVec.xor_zero (x := 0#32),
      fold_lin augStep augStep_xor _ _ _ _ (by simp [hf]), aug_ones, BitVec.xor_zero]
  rw [hc, ← dir_aug _ hf, ← List.foldl_append, List.take_append_drop, bitsOf_fold]

/-- The four octets of a 32-bit value, least significant first. -/
def leOctets (v : BitVec 32) : Link.Bytes :=
  (List.range 4).map fun k => UInt8.ofNat (v.toNat / 256 ^ k % 256)

theorem testBit_octet (n k i : Nat) (hi : i < 8) :
    (UInt8.ofNat (n / 256 ^ k % 256)).toNat.testBit i = n.testBit (8 * k + i) := by
  have h1 : (UInt8.ofNat (n / 256 ^ k % 256)).toNat = n / 256 ^ k % 256 := by
    simp
  rw [h1, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, ← Nat.pow_mul,
    Nat.testBit_div_two_pow]
  simp [hi, Nat.add_comm]

theorem tb_mod (n i : Nat) : (n % 256).testBit i = (decide (i < 8) && n.testBit i) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]

theorem tb_div (n i k : Nat) : (n / 2 ^ k).testBit i = n.testBit (k + i) := by
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

theorem tb_div1 (n i : Nat) : (n / 256).testBit i = n.testBit (8 + i) := tb_div n i 8
theorem tb_div2 (n i : Nat) : (n / 65536).testBit i = n.testBit (16 + i) := tb_div n i 16
theorem tb_div3 (n i : Nat) : (n / 16777216).testBit i = n.testBit (24 + i) := tb_div n i 24

theorem tb_low1 (n : Nat) : decide (n / 256 % 2 = 1) = n.testBit 8 := by
  rw [← Nat.testBit_zero, tb_div1]
theorem tb_low2 (n : Nat) : decide (n / 65536 % 2 = 1) = n.testBit 16 := by
  rw [← Nat.testBit_zero, tb_div2]
theorem tb_low3 (n : Nat) : decide (n / 16777216 % 2 = 1) = n.testBit 24 := by
  rw [← Nat.testBit_zero, tb_div3]

/-- The bits of a value's four octets, each least significant bit first, are
the value's bits from bit 0. -/
theorem bitsOf_leOctets (v : BitVec 32) : Link.Eth.bitsOf (leOctets v) = regBits v := by
  apply List.ext_getElem
  · simp [Link.Eth.bitsOf, Link.Eth.octetBits, leOctets, regBits, List.range_succ]
  · intro j h1 h2
    have hj : j < 32 := by simpa [regBits] using h2
    rw [regBits_get, BitVec.getLsbD]
    simp only [Link.Eth.bitsOf, leOctets, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Link.Eth.octetBits, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    interval_cases j <;> simp [tb_mod, tb_div1, tb_div2, tb_div3, tb_low1, tb_low2, tb_low3]

theorem regBits_getD (v : BitVec 32) (j : Nat) : (regBits v).getD j false = v.getLsbD j := by
  by_cases hj : j < 32
  · rw [List.getD_eq_getElem _ _ (by simp [regBits]; exact hj), regBits_get]
  · rw [List.getD_eq_default _ _ (by simp [regBits]; omega)]
    simp [BitVec.getLsbD_of_ge v j (by omega)]

theorem octet_sum (x : Nat) : ∀ m, (List.range m).foldl
    (fun acc i => acc + if x.testBit i then 2 ^ i else 0) 0 = x % 2 ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, octet_sum x m, List.foldl_cons, List.foldl_nil,
      Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h | h <;> simp [h]

/-- The four FCS octets of clause 3.2.9 are the complemented register's
value, least significant octet first. -/
theorem fcsOctets_eq (b : Link.Bytes) (hb : 4 ≤ b.length) :
    Link.Eth.fcsOctets b = leOctets (~~~ (b.foldl octetStep (BitVec.allOnes 32))) := by
  simp only [Link.Eth.fcsOctets, crcBits_eq b hb, leOctets]
  apply List.map_congr_left
  intro k _
  congr 1
  have hf : (fun acc i => acc + if (regBits (~~~ (b.foldl octetStep (BitVec.allOnes 32)))).getD
      (8 * k + i) false then 2 ^ i else 0) = (fun acc i => acc + if
      ((~~~ (b.foldl octetStep (BitVec.allOnes 32))).toNat / 2 ^ (8 * k)).testBit i
      then 2 ^ i else 0) := by
    funext acc i
    rw [regBits_getD, BitVec.getLsbD, Nat.testBit_div_two_pow, Nat.add_comm i (8 * k)]
  rw [hf, octet_sum, Nat.pow_mul]
  rfl

theorem fold_ofWire (l : List U8) (s : BitVec 32) :
    (l.map Link.ofWire).foldl octetStep s = crcFold ieee s l := by
  rw [List.foldl_map, crcFold]
  rfl

theorem regBits_inj {a b : BitVec 32} (h : regBits a = regBits b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun l => l.getD i false) h
  simpa only [regBits_getD] using this

end LinkEthCrc
