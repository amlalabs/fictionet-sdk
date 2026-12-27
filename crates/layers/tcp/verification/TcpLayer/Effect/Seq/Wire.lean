module

public import FictionetLayerTcp
public import Library
import all FictionetLayerTcp.Groups.seq_wire

/-! # `seq::wire`, the one place proofs read it

`wire` answers the 32-bit sequence number a position goes on the wire as:
its low 32 bits. `wire_eq` is the only proof that unfolds `seq.wire`;
`wire_val` reads the answer as a number off a run, and `wire_exists` gives
the run with its number.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The effect lemma of `seq::wire`. -/
theorem wire_eq (position : U64) :
    seq.wire position = ok (UScalar.cast .U32 (position &&& 4294967295#u64)) := by
  simp only [seq.wire, lift, bind_ok]

/-- The low 32 bits of a position, as a number. -/
theorem low32_val (position : U64) :
    (UScalar.cast .U32 (position &&& 4294967295#u64)).val = position.val % 4294967296 := by
  rw [UScalar.cast_val_eq, UScalar.val_and]
  have mask : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := rfl
  rw [mask, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- A run of `wire` answers the position modulo `2^32`. -/
theorem wire_val {position : U64} {w : U32} (run : seq.wire position = ok w) :
    w.val = position.val % 4294967296 := by
  rw [wire_eq] at run
  rw [← Library.ok_inj run]
  exact low32_val position

/-- `wire` always answers, with the position modulo `2^32`. -/
theorem wire_exists (position : U64) :
    ∃ w, seq.wire position = ok w ∧ w.val = position.val % 4294967296 :=
  ⟨_, wire_eq position, low32_val position⟩

end TcpEffect

end
