module

public import HuffmanProofs.Lemmas.DecodeCodec

@[expose] public section

set_option autoImplicit false

/-! Source-operation work of the translated Huffman decoder's concrete
codec. Each byte makes two fixed-table nibble transitions; 10000 includes
both 1024-cell table indexing costs even in the list representation of the
translation. Draining has explicit fuel three, and output is reversed once.
No previous output prefix is traversed during a byte transition.
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman
open Fictionet.Spec.Huffman

namespace HuffmanRefines.Work

noncomputable def drain : Nat → huffman.Decode → Nat
  | 0, _ => 1
  | fuel + 1, d =>
      6 + match (huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next d).match with
        | .ok (some (.Ok _), next) => drain fuel next
        | _ => 1

theorem drain_bound (fuel : Nat) (d : huffman.Decode) : drain fuel d ≤ 6 * fuel + 1 := by
  induction fuel generalizing d with
  | zero => simp [drain]
  | succ fuel ih =>
      simp only [drain]
      split
      · rename_i symbol next step
        have := ih next
        omega
      · omega

theorem drain_output_length (fuel : Nat) (d after : huffman.Decode) (acc out : List UInt8)
    (result : drainReversed fuel d acc = .ok (out, after)) : out.length ≤ acc.length + fuel := by
  induction fuel generalizing d after acc out with
  | zero => cases result; omega
  | succ fuel ih =>
      simp only [drainReversed] at result
      split at result
      · rename_i symbol next step
        have tail := ih next after (oct symbol :: acc) out result
        simp only [List.length_cons] at tail
        omega
      · cases result
      · cases result; omega
      · cases result; omega

noncomputable def feed : List UInt8 → huffman.Decode → List UInt8 → Nat
  | [], _, _ => 1
  | byte :: rest, d, acc =>
      10000 + match (huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d (nativeByte byte)).match with
        | .ok next => drain 3 next +
            match drainReversed 3 next acc with
            | .ok (out, after) => feed rest after out
            | .error _ => 1
        | _ => 1

theorem feed_bound (input : List UInt8) (d : huffman.Decode) (acc : List UInt8) :
    feed input d acc ≤ 10030 * input.length + 1 := by
  induction input generalizing d acc with
  | nil => simp [feed]
  | cons byte rest ih =>
      simp only [feed]
      split
      · rename_i next step
        have drained := drain_bound 3 next
        split
        · rename_i out after result
          have := ih after out
          change 10000 + (drain 3 next + feed rest after out) ≤ 10030 * (rest.length + 1) + 1
          rw [← Nat.add_assoc]
          omega
        · change 10000 + (drain 3 next + 1) ≤ 10030 * (rest.length + 1) + 1
          rw [← Nat.add_assoc]
          omega
      · simp only [List.length_cons]; omega

theorem feed_output_length (input : List UInt8) (d after : huffman.Decode) (acc out : List UInt8)
    (result : feedReversed input d acc = .ok (out, after)) :
    out.length ≤ acc.length + 3 * input.length := by
  induction input generalizing d after acc out with
  | nil => cases result; simp
  | cons byte rest ih =>
      simp only [feedReversed] at result
      split at result
      · rename_i next step
        split at result
        · rename_i drained middle drains
          have prefixBound := drain_output_length 3 next middle acc drained drains
          have tail := ih middle after drained out result
          simp only [List.length_cons]
          omega
        · cases result
      · cases result; simp

noncomputable def decode (input : List UInt8) : Nat :=
  100 + match huffman.Decode.new.match with
    | .ok d => feed input d [] +
        match feedReversed input d [] with
        | .ok (out, _) => out.length + 20
        | .error _ => 1
    | _ => 1

theorem decode_bound (input : List UInt8) : decode input ≤ 10033 * input.length + 121 := by
  unfold decode
  split
  · rename_i d construction
    have work := feed_bound input d []
    split
    · rename_i out after result
      have output := feed_output_length input d after [] out result
      simp only [List.length_nil] at output
      change 100 + (feed input d [] + (out.length + 20)) ≤ 10033 * input.length + 121
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      omega
    · omega
  · omega

/-- The optimized concrete codec retains the original wire obligations and
has linear source-operation work for success and every decoding error. -/
theorem decode_with_work (input : List UInt8) :
    (∀ output, decodeWith input = .ok output ↔ HuffmanDecodesTo input output) ∧
      decode input ≤ 10033 * input.length + 121 :=
  ⟨decode_obligation input, decode_bound input⟩

#print axioms decode_with_work

end HuffmanRefines.Work
