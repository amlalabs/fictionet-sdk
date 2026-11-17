module

public import HuffmanFacts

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

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def closed : Bool :=
  (List.range 256).all fun state => [false, true].all fun bit =>
    (matchCode (pre state ++ [bit])).isSome ||
      (List.range 256).any fun next => pre next == pre state ++ [bit]

theorem closed_true : closed = true := by decide +kernel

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
