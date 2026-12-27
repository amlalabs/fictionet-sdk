module

public import HpackProofs.Effect.ParserWork

@[expose] public section

set_option autoImplicit false

/-! The only data-dependent inner loop in the concrete HPACK wire parser
drains the Huffman decoder. Its count is a machine U8, and every successful
symbol removes one. This proof covers arbitrary machine states, rather than
assuming successful input validation in order to establish a work bound.

The loop characterization `Drain` and `translated_drain_bound` live in
`HpackProofs.Effect.ParserWork` and are re-exported here. -/

open Aeneas Aeneas.Std Result Library
open fictionet_proto_hpack
open fictionet_proto_huffman

namespace HpackParserWork

/-- The parser's explicit comparison with a machine length limit makes the
following cast exact on both supported platform widths. It is the bridge
used where a wire u64 length meets a native slice length. -/
theorem checked_length_cast (length : U64) (limit : Usize)
    (fits : length ≤ UScalar.cast .U64 limit) : (UScalar.cast .Usize length).val = length.val := by
  have widened : (UScalar.cast .U64 limit).val = limit.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  have permitted : length.val ≤ Usize.max := by
    have guard := (UScalar.le_equiv _ _).mp fits
    rw [widened] at guard
    have maximum := limit.hmax
    scalar_tac
  have exactCast := UScalar.cast_inBounds_spec .Usize length
    (by rw [UScalar.max_USize_eq]; exact permitted)
  simpa [lift] using exactCast

/-- A byte outside the coded body performs only scalar record operations
and a prefix-integer step. A coded body additionally performs two fixed-table
nibble transitions and the proved drain. Two hundred pays for the position,
length, finish, output and error branches on every path. -/
noncomputable def literal (state : hpack.LiteralParser) (byte : U8) : Nat :=
  200 + match state.state with
    | .Start | .Length => PrefixIntRefines.Work.byte state.length byte
    | .Body =>
        if state.coded then
          10000 + match (huffman.Decode.Insts.Fictionet_codecParseBytewise.byte state.decode byte).match with
            | .ok decoded => 20 * (decoded.count.val + 2)
            | _ => 1
        else 1
    | .Given => 1

theorem literal_bound (state : hpack.LiteralParser) (byte : U8) : literal state byte ≤ 15400 := by
  have integer := PrefixIntRefines.Work.byte_bound state.length byte
  cases phase : state.state <;> simp only [literal, phase]
  · omega
  · omega
  · split
    · split
      · rename_i decoded step
        have count := HuffmanRefines.u8_lt decoded.count
        change 200 + (10000 + 20 * (decoded.count.val + 2)) ≤ 15400
        rw [← Nat.add_assoc]
        omega
      · norm_num
    · omega
  · omega

/-- Representation dispatch performs a fixed amount of scalar work. The
charge includes both potential child readers even though only one receives
the byte in an actual dispatch. -/
noncomputable def representation (state : hpack.Representations) (byte : U8) : Nat :=
  200 + PrefixIntRefines.Work.byte state.number byte + literal state.strings byte

theorem representation_bound (state : hpack.Representations) (byte : U8) :
    representation state byte ≤ 16000 := by
  have integer := PrefixIntRefines.Work.byte_bound state.number byte
  have string := literal_bound state.strings byte
  unfold representation
  omega

/-- Cost-labelled actual translated byte transition. The only inner loop
is covered by `translated_drain_bound`, including malformed Huffman and
arbitrary machine counts. Dynamic-table processing is an engine duty. -/
def Transition (before : hpack.Representations) (byte : U8)
    (after : hpack.Representations) (work : Nat) : Prop :=
  hpack.Representations.Insts.Fictionet_codecParseBytewise.byte before byte = ok after ∧
    work = representation before byte

theorem transition_bound {before after : hpack.Representations} {byte : U8} {work : Nat}
    (transition : Transition before byte after work) : work ≤ 16000 := by
  rw [transition.2]
  exact representation_bound before byte

inductive Run : hpack.Representations → List U8 → hpack.Representations → Nat → Prop
  | nil (state : hpack.Representations) : Run state [] state 0
  | cons {before middle after : hpack.Representations} {byte : U8} {rest : List U8}
      {headWork tailWork : Nat} :
      Transition before byte middle headWork → Run middle rest after tailWork →
      Run before (byte :: rest) after (headWork + tailWork)

theorem run_bound {before after : hpack.Representations} {input : List U8} {work : Nat}
    (trace : Run before input after work) : work ≤ 16000 * input.length := by
  induction trace with
  | nil => simp
  | cons step rest ih =>
      have head := transition_bound step
      simp only [List.length_cons]
      omega

#print axioms checked_length_cast
#print axioms translated_drain_bound
#print axioms transition_bound
#print axioms run_bound

end HpackParserWork
