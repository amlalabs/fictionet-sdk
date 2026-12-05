module

public import HuffmanProofs.Lemmas.Facts

@[expose] public section

set_option autoImplicit false

/-! List visits and scalar operations of the shared Huffman reference
decoder. The code table is complete: each bit either completes a symbol or
leaves one of its 256 internal prefixes. Consequently its accumulator is
never longer than 29 bits. The finite check establishes this for both bit
values at every internal prefix, including malformed input and EOS.
-/

namespace Fictionet.Spec.Huffman.Work

open Facts


def closed : Bool :=
  (List.range 256).all fun state => [false, true].all fun bit =>
    (matchCode (pre state ++ [bit])).isSome ||
      (List.range 256).any fun next => pre next == pre state ++ [bit]

/-- A check over `List.range' 0 (k * b)` holds when it holds on each block of `b`. -/
theorem closed_true_blocks (f : Nat → Bool) (b : Nat) :
    ∀ k, (∀ j < k, (List.range' (j * b) b).all f = true) → (List.range' 0 (k * b)).all f = true
  | 0, _ => by simp
  | k + 1, h => by
    rw [Nat.succ_mul, ← List.range'_append_1, List.all_append,
      closed_true_blocks f b k (fun j hj => h j (by omega)), Nat.zero_add, h k (by omega),
      Bool.and_self]

/-- The same, for a list of `n = k * b` entries. -/
theorem closed_true_blocks_of (f : Nat → Bool) (b k n : Nat) (size : k * b = n)
    (blocks : ∀ j < k, (List.range' (j * b) b).all f = true) : (List.range' 0 n).all f = true := by
  subst size
  exact closed_true_blocks f b k blocks

/-- States 0 to 15. -/
theorem closed_true_part0 :
    (List.range' (0 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 16 to 31. -/
theorem closed_true_part1 :
    (List.range' (1 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 32 to 47. -/
theorem closed_true_part2 :
    (List.range' (2 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 48 to 63. -/
theorem closed_true_part3 :
    (List.range' (3 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 64 to 79. -/
theorem closed_true_part4 :
    (List.range' (4 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 80 to 95. -/
theorem closed_true_part5 :
    (List.range' (5 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 96 to 111. -/
theorem closed_true_part6 :
    (List.range' (6 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 112 to 127. -/
theorem closed_true_part7 :
    (List.range' (7 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 128 to 143. -/
theorem closed_true_part8 :
    (List.range' (8 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 144 to 159. -/
theorem closed_true_part9 :
    (List.range' (9 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 160 to 175. -/
theorem closed_true_part10 :
    (List.range' (10 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 176 to 191. -/
theorem closed_true_part11 :
    (List.range' (11 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 192 to 207. -/
theorem closed_true_part12 :
    (List.range' (12 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 208 to 223. -/
theorem closed_true_part13 :
    (List.range' (13 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 224 to 239. -/
theorem closed_true_part14 :
    (List.range' (14 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- States 240 to 255. -/
theorem closed_true_part15 :
    (List.range' (15 * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true := by
  decide +kernel

/-- Each block of 16 states passes. -/
theorem closed_true_parts :
    ∀ j < 16, (List.range' (j * 16) 16).all (fun state => [false, true].all fun bit =>
      (matchCode (pre state ++ [bit])).isSome ||
        (List.range 256).any fun next => pre next == pre state ++ [bit]) = true
  | 0, _ => closed_true_part0
  | 1, _ => closed_true_part1
  | 2, _ => closed_true_part2
  | 3, _ => closed_true_part3
  | 4, _ => closed_true_part4
  | 5, _ => closed_true_part5
  | 6, _ => closed_true_part6
  | 7, _ => closed_true_part7
  | 8, _ => closed_true_part8
  | 9, _ => closed_true_part9
  | 10, _ => closed_true_part10
  | 11, _ => closed_true_part11
  | 12, _ => closed_true_part12
  | 13, _ => closed_true_part13
  | 14, _ => closed_true_part14
  | 15, _ => closed_true_part15
  | _ + 16, h => absurd h (by omega)

theorem closed_true : closed = true := by
  have blocks := closed_true_blocks_of _ 16 16 256 rfl closed_true_parts
  rw [← List.range_eq_range'] at blocks
  exact blocks

theorem prefix_length (state : Nat) (valid : state < 256) : (pre state).length ≤ 29 := by
  have table : ((List.range 256).all fun state => decide ((pre state).length ≤ 29)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at table
  exact table state valid

theorem next_prefix (state : Nat) (valid : state < 256) (bit : Bool)
    (incomplete : matchCode (pre state ++ [bit]) = none) :
    ∃ next, next < 256 ∧ pre next = pre state ++ [bit] := by
  have check := closed_true
  simp only [closed, List.all_eq_true, List.mem_range] at check
  have one := check state valid bit (by cases bit <;> simp)
  rw [incomplete] at one
  simpa only [Option.isSome_none, Bool.false_or, List.any_eq_true, List.mem_range,
    beq_iff_eq] using one

/-- One candidate charges table indexing and the accumulator's value and
length scans. Searching stops at the same symbol as `matchCode`. -/
def search : List Sym → Bits → Nat
  | [], _ => 1
  | symbol :: rest, acc =>
      symbol.val + 4 * acc.length + 4 +
        if code symbol == (bitsVal acc, acc.length) then 1 else search rest acc

theorem search_bound (symbols : List Sym) (acc : Bits) (bounded : acc.length ≤ 30) :
    search symbols acc ≤ 381 * symbols.length + 1 := by
  induction symbols with
  | nil => simp [search]
  | cons symbol rest ih =>
      have := symbol.isLt
      simp only [search, List.length_cons]
      split <;> omega

def segment : Bits → Bits → Nat → Nat
  | _, [], count => count + 1
  | acc, bit :: rest, count =>
      2 * acc.length + 4 + search (List.finRange 257) (acc ++ [bit]) +
        match matchCode (acc ++ [bit]) with
        | some _ => segment [] rest (count + 1)
        | none => segment (acc ++ [bit]) rest count

theorem segment_bound (state : Nat) (valid : state < 256) (bits : Bits) (count : Nat) :
    segment (pre state) bits count ≤ 100100 * bits.length + count + 1 := by
  induction bits generalizing state count with
  | nil => simp [segment]
  | cons bit rest ih =>
      have short := prefix_length state valid
      have scan := search_bound (List.finRange 257) (pre state ++ [bit]) (by simp; omega)
      simp only [List.length_finRange] at scan
      simp only [segment]
      cases found : matchCode (pre state ++ [bit]) with
      | some symbol =>
          have tail := ih 0 (by decide) (count + 1)
          have empty : pre 0 = [] := rfl
          rw [empty] at tail
          simp only [List.length_cons]
          omega
      | none =>
          obtain ⟨next, nextValid, prefixEq⟩ := next_prefix state valid bit found
          have tail := ih next nextValid count
          rw [prefixEq] at tail
          simp only [List.length_cons]
          omega

/-- Read all octets into bits, segment once, and make the final EOS,
padding and octet-output passes. Each completed symbol consumes at least
one bit; the final reversed symbol list is already charged by `segment`. -/
def decode (data : List Byte) : Nat :=
  20 * data.length + segment [] (octetsBits data) 0 + 20 * (octetsBits data).length + 100

theorem decode_bound (data : List Byte) : decode data ≤ 801000 * data.length + 101 := by
  have work := segment_bound 0 (by decide) (octetsBits data) 0
  have empty : pre 0 = [] := rfl
  rw [empty] at work
  have bits : (octetsBits data).length = 8 * data.length := by
    simp [octetsBits, byteBits, bitsOf, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  unfold decode
  rw [bits] at work ⊢
  omega

def Transition (input : List Byte) (output : Except HuffmanError (List Byte)) (work : Nat) : Prop :=
  decodeHuffman input = output ∧ work = decode input

theorem transition_bound {input : List Byte} {output : Except HuffmanError (List Byte)} {work : Nat}
    (transition : Transition input output work) : work ≤ 801000 * input.length + 101 := by
  rw [transition.2]
  exact decode_bound input

#print axioms closed_true
#print axioms transition_bound

end Fictionet.Spec.Huffman.Work
