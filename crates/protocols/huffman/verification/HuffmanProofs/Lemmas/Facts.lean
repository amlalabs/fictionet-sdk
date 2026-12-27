module

public import Huffman.Facts.ProtoSpec

@[expose] public section

/-! # Facts about the Huffman spec alone

Lemmas about `spec/HuffmanProtoSpec.lean` (RFC 7541 Section 5.2 and
Appendix B) that the refinement proofs in `HuffmanRefines/` use. This file
imports nothing from the translation.

The decoder's states are the 256 incomplete codes (the internal nodes of the
code tree). `statePrefix` lists, for each state, its bits as `(value,
length)`. The table is data: the facts below check it against Appendix B by
evaluation, and `HuffmanRefines.Table` checks the Rust transition table
against it.
-/

namespace Fictionet.Spec.Huffman.Facts

open Fictionet.Spec.Huffman

/-! ## Reading bits as whole codes -/

theorem symsBits_nil : symsBits [] = [] := rfl

theorem symsBits_cons (s : Sym) (ss : List Sym) :
    symsBits (s :: ss) = symBits s ++ symsBits ss := by
  simp [symsBits]

theorem symsBits_append (a b : List Sym) : symsBits (a ++ b) = symsBits a ++ symsBits b := by
  simp [symsBits]

theorem huffBits_append (a b : List Byte) : huffBits (a ++ b) = huffBits a ++ huffBits b := by
  simp [huffBits, symsBits]

theorem octetsBits_append (a b : List Byte) :
    octetsBits (a ++ b) = octetsBits a ++ octetsBits b := by
  simp [octetsBits]

theorem octetsBits_cons (b : Byte) (bs : List Byte) :
    octetsBits (b :: bs) = byteBits b ++ octetsBits bs := by
  simp [octetsBits]

/-- Two codes at the head of one bit string are the same code. -/
theorem head_code {a b : Sym} {x y : Bits} (h : symBits a ++ x = symBits b ++ y) :
    a = b ∧ x = y := by
  have hab : a = b := by
    rcases Nat.le_total (symBits a).length (symBits b).length with hl | hl
    · exact prefix_free a b (List.prefix_of_prefix_length_le
        (List.prefix_append _ _) (by rw [h]; exact List.prefix_append _ _) hl)
    · exact (prefix_free b a (List.prefix_of_prefix_length_le
        (List.prefix_append _ _) (by rw [← h]; exact List.prefix_append _ _) hl)).symm
  subst hab
  exact ⟨rfl, List.append_cancel_left h⟩

/-- A code followed by more bits is never an incomplete code. -/
theorem code_not_incomplete (a : Sym) (r : Bits) : ¬ IncompleteCode (symBits a ++ r) := by
  rintro ⟨s, hp, hl⟩
  have hs : a = s := prefix_free a s ((List.prefix_append _ _).trans hp)
  subst hs
  have := List.length_append (as := symBits a) (bs := r)
  omega

/-- Whole codes then an incomplete code: both parts are fixed by the bits
(the code is prefix-free). -/
theorem segment_unique : ∀ (a b : List Sym) (p q : Bits), IncompleteCode p → IncompleteCode q →
    symsBits a ++ p = symsBits b ++ q → a = b ∧ p = q
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], y :: b, p, q, hp, _, h => by
      rw [symsBits_nil, List.nil_append, symsBits_cons, List.append_assoc] at h
      exact absurd (h ▸ hp) (code_not_incomplete _ _)
  | x :: a, [], p, q, _, hq, h => by
      rw [symsBits_nil, List.nil_append, symsBits_cons, List.append_assoc] at h
      exact absurd (h.symm ▸ hq) (code_not_incomplete _ _)
  | x :: a, y :: b, p, q, hp, hq, h => by
      rw [symsBits_cons, symsBits_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := head_code h
      obtain ⟨rfl, rfl⟩ := segment_unique a b p q hp hq h'
      exact ⟨rfl, rfl⟩

/-- Bits that hold EOS as a whole code never read as octet codes followed by
an incomplete code. -/
theorem eos_not_octets : ∀ (a t : List Sym) (r p : Bits), eos ∉ t → IncompleteCode p →
    symsBits a ++ (symBits eos ++ r) ≠ symsBits t ++ p
  | [], [], r, p, _, hp, h => by
      rw [symsBits_nil, List.nil_append, List.nil_append] at h
      exact code_not_incomplete eos r (h ▸ hp)
  | x :: a, [], r, p, _, hp, h => by
      rw [symsBits_nil, List.nil_append, symsBits_cons, List.append_assoc] at h
      exact code_not_incomplete x _ (h ▸ hp)
  | [], y :: t, r, p, ht, _, h => by
      rw [symsBits_nil, List.nil_append, symsBits_cons, List.append_assoc] at h
      obtain ⟨rfl, _⟩ := head_code h
      exact ht (List.mem_cons_self ..)
  | x :: a, y :: t, r, p, ht, hp, h => by
      rw [symsBits_cons, symsBits_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := head_code h
      exact eos_not_octets a t r p (fun hm => ht (List.mem_cons_of_mem _ hm)) hp h'

/-- Valid padding is an incomplete code (a proper prefix of EOS). -/
theorem padding_incomplete {p : Bits} (h : ValidPadding p) : IncompleteCode p := by
  refine ⟨eos, h.2, ?_⟩
  have : (symBits eos).length = 30 := by decide +kernel
  have := h.1
  omega

theorem octetSym_ne_eos (b : Byte) : octetSym b ≠ eos := by
  intro h
  have := congrArg Fin.val h
  simp [octetSym, eos] at this
  have := b.toNat_lt
  omega

theorem eos_not_mem_octets (s : List Byte) : eos ∉ s.map octetSym := by
  simp only [List.mem_map, not_exists, not_and]
  exact fun b _ h => octetSym_ne_eos b h

/-! ## Bit strings of numbers -/

theorem bitsOf_add (v a b : Nat) : bitsOf v (a + b) = bitsOf (v / 2 ^ b) a ++ bitsOf v b := by
  simp only [bitsOf]
  rw [Nat.add_comm a b, List.range_add, List.reverse_append, List.map_append]
  congr 1
  simp only [List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_div_two_pow, Nat.add_comm]

theorem bitsOf_mod (v n : Nat) : bitsOf (v % 2 ^ n) n = bitsOf v n := by
  simp only [bitsOf]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

/-- Appending `l` bits of `c` to the bits of `p` is shifting `c` in. -/
theorem bitsOf_join (p c n l : Nat) (hc : c < 2 ^ l) :
    bitsOf (p * 2 ^ l + c) (n + l) = bitsOf p n ++ bitsOf c l := by
  rw [bitsOf_add, ← bitsOf_mod (p * 2 ^ l + c) l]
  have h1 : (p * 2 ^ l + c) / 2 ^ l = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt hc, Nat.add_zero]
  have h2 : (p * 2 ^ l + c) % 2 ^ l = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [h1, h2]

theorem huffBits_take_succ (s : List Byte) (t : Nat) (ht : t < s.length) :
    huffBits (s.take (t + 1)) = huffBits (s.take t) ++ symBits (octetSym s[t]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, huffBits_append]
  simp [huffBits, symsBits]

theorem code_length_le (s : Sym) : (code s).2 ≤ 30 := by
  have h : (List.finRange 257).all (fun s => decide ((code s).2 ≤ 30)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h s

/-- Every code has at most 30 bits (Appendix B). -/
theorem huffBits_length_le (s : List Byte) : (huffBits s).length ≤ 30 * s.length := by
  induction s with
  | nil => simp [huffBits, symsBits]
  | cons b bs ih =>
    have hb : (symBits (octetSym b)).length ≤ 30 := by
      simpa only [symBits, length_bitsOf] using code_length_le (octetSym b)
    have : huffBits (b :: bs) = symBits (octetSym b) ++ huffBits bs := by simp [huffBits, symsBits]
    rw [this, List.length_append, List.length_cons]
    omega

theorem huffBits_eq_nil (s : List Byte) (h : huffBits s = []) : s = [] := by
  cases s with
  | nil => rfl
  | cons b bs =>
    have positive : ∀ i : Fin 256, 0 < (codeTable.getD i.val (0, 0)).2 := by decide +kernel
    have hp : 0 < (symBits (octetSym b)).length := by
      simpa only [symBits, length_bitsOf, code, octetSym] using positive ⟨b.toNat, b.toNat_lt⟩
    have hl := congrArg List.length h
    simp only [huffBits, List.map_cons, symsBits_cons, List.length_append, List.length_nil] at hl
    omega

/-- The codewords followed by the leading bits of EOS to an octet boundary. -/
def target (s : List UInt8) : Bits :=
  huffBits s ++ (symBits eos).take (padLen (huffBits s).length)


theorem bits_mod_le (p n k : Nat) (h : n ≤ k) : bitsOf (p % 2 ^ k) n = bitsOf p n := by
  simp only [bitsOf]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, show i < k by omega]


theorem word_bits (w : Nat) :
    bitsOf w 32 = bitsOf (w / 2 ^ 24 % 256) 8 ++ bitsOf (w / 2 ^ 16 % 256) 8 ++
      bitsOf (w / 2 ^ 8 % 256) 8 ++ bitsOf (w % 256) 8 := by
  have e : ∀ v, bitsOf (v % 256) 8 = bitsOf v 8 := fun v => bitsOf_mod v 8
  rw [e, e, e, e]
  rw [show (32 : Nat) = 8 + 24 from rfl, bitsOf_add,
    show (24 : Nat) = 8 + 16 from rfl, bitsOf_add,
    show (16 : Nat) = 8 + 8 from rfl, bitsOf_add]
  simp [List.append_assoc]


theorem eos_take (k : Nat) (hk : k ≤ 8) :
    (symBits eos).take k = bitsOf (2 ^ k - 1) k := by
  have h : ∀ i : Fin 9, (symBits eos).take i.val = bitsOf (2 ^ i.val - 1) i.val := by
    decide +kernel
  exact h ⟨k, by omega⟩

theorem ones_shift (n : Nat) (hn : n < 8) : 255 >>> n = 2 ^ (8 - n) - 1 := by
  have h : ∀ i : Fin 8, 255 >>> i.val = 2 ^ (8 - i.val) - 1 := by decide +kernel
  exact h ⟨n, hn⟩


theorem target_length (s : List UInt8) :
    (target s).length = ((huffBits s).length + 7) / 8 * 8 := by
  have heos : (symBits eos).length = 30 := by decide +kernel
  simp only [target, List.length_append, List.length_take, heos]
  unfold padLen
  omega

/-! ## The decoder's states -/

/-- The bits of each decoder state, `(value, length)`: states 0 to 14 are the
incomplete codes of at most three bits (0 to 3 are zero to three one bits),
15 to 18 are four to seven one bits, then the other incomplete codes by length
and value. -/
def statePrefix : List (Nat × Nat) := [
  (0, 0),
  (1, 1),
  (3, 2),
  (7, 3),
  (0, 1),
  (0, 2),
  (1, 2),
  (2, 2),
  (0, 3),
  (1, 3),
  (2, 3),
  (3, 3),
  (4, 3),
  (5, 3),
  (6, 3),
  (15, 4),
  (31, 5),
  (63, 6),
  (127, 7),
  (0, 4),
  (1, 4),
  (2, 4),
  (3, 4),
  (4, 4),
  (5, 4),
  (6, 4),
  (7, 4),
  (8, 4),
  (9, 4),
  (10, 4),
  (11, 4),
  (12, 4),
  (13, 4),
  (14, 4),
  (10, 5),
  (11, 5),
  (12, 5),
  (13, 5),
  (14, 5),
  (15, 5),
  (16, 5),
  (17, 5),
  (18, 5),
  (19, 5),
  (20, 5),
  (21, 5),
  (22, 5),
  (23, 5),
  (24, 5),
  (25, 5),
  (26, 5),
  (27, 5),
  (28, 5),
  (29, 5),
  (30, 5),
  (46, 6),
  (47, 6),
  (48, 6),
  (49, 6),
  (50, 6),
  (51, 6),
  (52, 6),
  (53, 6),
  (54, 6),
  (55, 6),
  (56, 6),
  (57, 6),
  (58, 6),
  (59, 6),
  (60, 6),
  (61, 6),
  (62, 6),
  (124, 7),
  (125, 7),
  (126, 7),
  (254, 8),
  (255, 8),
  (508, 9),
  (509, 9),
  (510, 9),
  (511, 9),
  (1021, 10),
  (1022, 10),
  (1023, 10),
  (2045, 11),
  (2046, 11),
  (2047, 11),
  (4092, 12),
  (4093, 12),
  (4094, 12),
  (4095, 12),
  (8190, 13),
  (8191, 13),
  (16382, 14),
  (16383, 14),
  (32767, 15),
  (65534, 16),
  (65535, 16),
  (131068, 17),
  (131069, 17),
  (131070, 17),
  (131071, 17),
  (262136, 18),
  (262137, 18),
  (262138, 18),
  (262139, 18),
  (262140, 18),
  (262141, 18),
  (262142, 18),
  (262143, 18),
  (524275, 19),
  (524276, 19),
  (524277, 19),
  (524278, 19),
  (524279, 19),
  (524280, 19),
  (524281, 19),
  (524282, 19),
  (524283, 19),
  (524284, 19),
  (524285, 19),
  (524286, 19),
  (524287, 19),
  (1048558, 20),
  (1048559, 20),
  (1048560, 20),
  (1048561, 20),
  (1048562, 20),
  (1048563, 20),
  (1048564, 20),
  (1048565, 20),
  (1048566, 20),
  (1048567, 20),
  (1048568, 20),
  (1048569, 20),
  (1048570, 20),
  (1048571, 20),
  (1048572, 20),
  (1048573, 20),
  (1048574, 20),
  (1048575, 20),
  (2097129, 21),
  (2097130, 21),
  (2097131, 21),
  (2097132, 21),
  (2097133, 21),
  (2097134, 21),
  (2097135, 21),
  (2097136, 21),
  (2097137, 21),
  (2097138, 21),
  (2097139, 21),
  (2097140, 21),
  (2097141, 21),
  (2097142, 21),
  (2097143, 21),
  (2097144, 21),
  (2097145, 21),
  (2097146, 21),
  (2097147, 21),
  (2097148, 21),
  (2097149, 21),
  (2097150, 21),
  (2097151, 21),
  (4194284, 22),
  (4194285, 22),
  (4194286, 22),
  (4194287, 22),
  (4194288, 22),
  (4194289, 22),
  (4194290, 22),
  (4194291, 22),
  (4194292, 22),
  (4194293, 22),
  (4194294, 22),
  (4194295, 22),
  (4194296, 22),
  (4194297, 22),
  (4194298, 22),
  (4194299, 22),
  (4194300, 22),
  (4194301, 22),
  (4194302, 22),
  (4194303, 22),
  (8388597, 23),
  (8388598, 23),
  (8388599, 23),
  (8388600, 23),
  (8388601, 23),
  (8388602, 23),
  (8388603, 23),
  (8388604, 23),
  (8388605, 23),
  (8388606, 23),
  (8388607, 23),
  (16777206, 24),
  (16777207, 24),
  (16777208, 24),
  (16777209, 24),
  (16777210, 24),
  (16777211, 24),
  (16777212, 24),
  (16777213, 24),
  (16777214, 24),
  (16777215, 24),
  (33554416, 25),
  (33554417, 25),
  (33554418, 25),
  (33554419, 25),
  (33554420, 25),
  (33554421, 25),
  (33554422, 25),
  (33554423, 25),
  (33554424, 25),
  (33554425, 25),
  (33554426, 25),
  (33554427, 25),
  (33554428, 25),
  (33554429, 25),
  (33554430, 25),
  (33554431, 25),
  (67108847, 26),
  (67108848, 26),
  (67108849, 26),
  (67108850, 26),
  (67108851, 26),
  (67108852, 26),
  (67108853, 26),
  (67108854, 26),
  (67108855, 26),
  (67108856, 26),
  (67108857, 26),
  (67108858, 26),
  (67108859, 26),
  (67108860, 26),
  (67108861, 26),
  (67108862, 26),
  (67108863, 26),
  (134217713, 27),
  (134217714, 27),
  (134217715, 27),
  (134217716, 27),
  (134217717, 27),
  (134217718, 27),
  (134217719, 27),
  (134217720, 27),
  (134217721, 27),
  (134217722, 27),
  (134217723, 27),
  (134217724, 27),
  (134217725, 27),
  (134217726, 27),
  (134217727, 27),
  (268435455, 28),
  (536870910, 29),
  (536870911, 29)
]

/-- The bits of state `s`. -/
def pre (s : Nat) : Bits := bitsOf (statePrefix.getD s (0, 0)).1 (statePrefix.getD s (0, 0)).2

def incompleteCheck : Bool :=
  (List.range 256).all fun s =>
    (List.finRange 257).any fun k =>
      (pre s).isPrefixOf (symBits k) && decide ((pre s).length < (symBits k).length)

theorem incompleteCheck_true : incompleteCheck = true := by decide +kernel

/-- Every state's bits are an incomplete code. -/
theorem pre_incomplete (s : Nat) (hs : s < 256) : IncompleteCode (pre s) := by
  have h := incompleteCheck_true
  simp only [incompleteCheck, List.all_eq_true, List.mem_range, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, List.isPrefixOf_iff_prefix,
    decide_eq_true_eq] at h
  obtain ⟨k, hk, hl⟩ := h s hs
  exact ⟨k, hk, hl⟩

/-- The padded states: zero to seven one bits (Rust `padded`). -/
def Padded (s : Nat) : Prop := s < 4 ∨ (15 ≤ s ∧ s < 19)

instance (s : Nat) : Decidable (Padded s) := inferInstanceAs (Decidable (_ ∨ _))

def paddedCheck : Bool :=
  (List.range 256).all fun s =>
    decide (Padded s) == (decide ((pre s).length ≤ 7) && (pre s).isPrefixOf (symBits eos))

def shortCheck : Bool :=
  (List.range 256).all fun s => decide (s < 15) == decide ((pre s).length ≤ 3)

theorem shortCheck_true : shortCheck = true := by decide +kernel

/-- The states below 15 are those with at most three bits. -/
theorem pre_short (s : Nat) (hs : s < 256) : s < 15 ↔ (pre s).length ≤ 3 := by
  have h := shortCheck_true
  simp only [shortCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact decide_eq_decide.mp (h s hs)

theorem paddedCheck_true : paddedCheck = true := by decide +kernel

/-- The padded states are exactly those whose bits are valid padding. -/
theorem pre_padding (s : Nat) (hs : s < 256) : Padded s ↔ ValidPadding (pre s) := by
  have h := paddedCheck_true
  simp only [paddedCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h := h s hs
  unfold ValidPadding
  rw [← List.isPrefixOf_iff_prefix]
  constructor
  · intro hl
    have : decide (Padded s) = true := decide_eq_true hl
    rw [this] at h
    simpa using h.symm
  · intro ⟨h1, h2⟩
    have : (decide ((pre s).length ≤ 7) && (pre s).isPrefixOf (symBits eos)) = true := by
      simp [h1, h2]
    rw [this] at h
    simpa using h

theorem pre_zero : pre 0 = [] := by decide +kernel

def longCheck : Bool :=
  (List.range 256).all fun s => decide (75 ≤ s) == decide (7 < (pre s).length)

theorem longCheck_true : longCheck = true := by decide +kernel

/-- The states from 75 on are those with more than seven bits. -/
theorem pre_long (s : Nat) (hs : s < 256) : 75 ≤ s ↔ 7 < (pre s).length := by
  have h := longCheck_true
  simp only [longCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact decide_eq_decide.mp (h s hs)

/-! ## The decoder's invariant and what it gives -/

/-- After the octets `data`, the decoder holds the symbols `out` and is in
state `s`: the bits of `data` are the codes of `out` and then the bits of
`s`. -/
def Holds (data out : List Byte) (s : Nat) : Prop :=
  s < 256 ∧ octetsBits data = huffBits out ++ pre s

theorem holds_nil : Holds [] [] 0 := ⟨by decide, by rw [pre_zero]; rfl⟩

/-- At the end, a padded state means the data decodes to the symbols. -/
theorem holds_accept {data out : List Byte} {s : Nat} (h : Holds data out s) (hs : Padded s) :
    HuffmanDecodesTo data out :=
  ⟨pre s, h.2, (pre_padding s h.1).1 hs⟩

theorem map_inj {f : Byte → Sym} (hf : Function.Injective f) :
    ∀ {a b : List Byte}, a.map f = b.map f → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, map_inj hf h.2]

/-- Data that decodes to `t` leaves the decoder holding exactly `t` in a
padded state. -/
theorem holds_decodes {data out t : List Byte} {s : Nat} (h : Holds data out s)
    (ht : HuffmanDecodesTo data t) : out = t ∧ Padded s := by
  obtain ⟨p, hp, hv⟩ := ht
  have := segment_unique (out.map octetSym) (t.map octetSym) (pre s) p
    (pre_incomplete s h.1) (padding_incomplete hv) (h.2.symm.trans hp)
  refine ⟨?_, (pre_padding s h.1).2 (this.2 ▸ hv)⟩
  have hinj : Function.Injective octetSym := by
    intro x y hxy
    have := congrArg Fin.val hxy
    simp [octetSym] at this
    exact UInt8.toNat_inj.mp this
  exact map_inj hinj this.1

/-- An unpadded state from 75 on at the end: the padding is longer than
seven bits. -/
theorem holds_reject_long {data out : List Byte} {s : Nat} (h : Holds data out s)
    (hl : 75 ≤ s) : HuffmanErrorApplies data .paddingTooLong := by
  exists out.map octetSym, pre s
  exact ⟨h.2, pre_incomplete s h.1, (pre_long s h.1).1 hl⟩

/-- An unpadded state below 75 at the end: the padding is at most seven bits
and not the most significant bits of EOS. -/
theorem holds_reject_short {data out : List Byte} {s : Nat} (h : Holds data out s)
    (hs : ¬ Padded s) (hl : s < 75) : HuffmanErrorApplies data .paddingNotEos := by
  have hnv : ¬ ValidPadding (pre s) := fun hv => hs ((pre_padding s h.1).2 hv)
  have hshort : (pre s).length ≤ 7 := by
    have := (not_congr (pre_long s h.1)).1 (by omega)
    omega
  exists out.map octetSym, pre s
  exact ⟨h.2, pre_incomplete s h.1, fun hp => hnv ⟨hshort, hp⟩⟩

/-- EOS among the bits: the EOS error applies to the data and to anything
after it, and the data decodes to nothing. -/
theorem eos_applies {data out : List Byte} (r more : Bits)
    (h : octetsBits data = huffBits out ++ (symBits eos ++ r) ++ more) :
    HuffmanErrorApplies data .eosSymbol :=
  ⟨out.map octetSym, r ++ more, by rw [h]; simp [huffBits, List.append_assoc]⟩

theorem eos_not_decodes {data out t : List Byte} (r more : Bits)
    (h : octetsBits data = huffBits out ++ (symBits eos ++ r) ++ more) :
    ¬ HuffmanDecodesTo data t := by
  rintro ⟨p, hp, hv⟩
  apply eos_not_octets (out.map octetSym) (t.map octetSym) (r ++ more) p
    (eos_not_mem_octets t) (padding_incomplete hv)
  have e := h.symm.trans hp
  simp only [huffBits, List.append_assoc] at e
  exact e

end Fictionet.Spec.Huffman.Facts
