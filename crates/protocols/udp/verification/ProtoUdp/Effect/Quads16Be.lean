module

public import FictionetProtoUdp.Groups.datagram_quad_be
public import ProtoUdp.Effect.QuadBe
import Library
import PzProofs
public import FictionetProtoUdp.Groups.datagram_quads16_be
import all FictionetProtoUdp.Groups.datagram_quads16_be

/-! # `datagram::quads16_be`, the one place proofs read it

`quads16_be` splits sixteen octets into four four-byte big-endian words via
`quad_be` and adds the four widened 64-bit values together.

`quads16_be_eq` gives its exact answer as `quads16BeValue`. This is the only
file that unfolds `datagram.quads16_be`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The four octets of a 16-byte address starting at index `k`. -/
def quadSlice (b : Std.Array U8 16#usize) (k : Nat) : Std.Array U8 4#usize :=
  Std.Array.make 4#usize [b.val[k]!, b.val[k + 1]!, b.val[k + 2]!, b.val[k + 3]!]

/-- The 64-bit sum `datagram::quads16_be` returns for sixteen octets. -/
def quads16BeValue (b : Std.Array U8 16#usize) : U64 :=
  UScalar.ofNatCore
    ((quadBeValue (quadSlice b 0)).val + (quadBeValue (quadSlice b 4)).val +
      (quadBeValue (quadSlice b 8)).val + (quadBeValue (quadSlice b 12)).val)
    (by
      have h0 := quadBeValue_lt (quadSlice b 0)
      have h1 := quadBeValue_lt (quadSlice b 4)
      have h2 := quadBeValue_lt (quadSlice b 8)
      have h3 := quadBeValue_lt (quadSlice b 12)
      change _ < 2 ^ 64
      omega)

/-- The numeric value of `quads16BeValue`. -/
theorem quads16BeValue_val (b : Std.Array U8 16#usize) :
    (quads16BeValue b).val =
      (quadBeValue (quadSlice b 0)).val + (quadBeValue (quadSlice b 4)).val +
        (quadBeValue (quadSlice b 8)).val + (quadBeValue (quadSlice b 12)).val := by
  simp only [quads16BeValue, UScalar.ofNatCore_val_eq]

private theorem quads16_index_reduce (b : Std.Array U8 16#usize) :
    datagram.quads16_be b = (do
      let q0 ← datagram.quad_be (quadSlice b 0)
      let q1 ← datagram.quad_be (quadSlice b 4)
      let s1 ← q0 + q1
      let q2 ← datagram.quad_be (quadSlice b 8)
      let s2 ← s1 + q2
      let q3 ← datagram.quad_be (quadSlice b 12)
      s2 + q3) := by
  unfold datagram.quads16_be quadSlice
  rw [Pz.arr_index b 0#usize (by decide), bind_ok,
    Pz.arr_index b 1#usize (by decide), bind_ok,
    Pz.arr_index b 2#usize (by decide), bind_ok,
    Pz.arr_index b 3#usize (by decide), bind_ok]
  simp only [UScalar.ofNatCore_val_eq]
  congr 1; funext q0
  rw [Pz.arr_index b 4#usize (by decide), bind_ok,
    Pz.arr_index b 5#usize (by decide), bind_ok,
    Pz.arr_index b 6#usize (by decide), bind_ok,
    Pz.arr_index b 7#usize (by decide), bind_ok]
  simp only [UScalar.ofNatCore_val_eq]
  congr 1; funext q1
  congr 1; funext s1
  rw [Pz.arr_index b 8#usize (by decide), bind_ok,
    Pz.arr_index b 9#usize (by decide), bind_ok,
    Pz.arr_index b 10#usize (by decide), bind_ok,
    Pz.arr_index b 11#usize (by decide), bind_ok]
  simp only [UScalar.ofNatCore_val_eq]
  congr 1; funext q2
  congr 1; funext s2
  rw [Pz.arr_index b 12#usize (by decide), bind_ok,
    Pz.arr_index b 13#usize (by decide), bind_ok,
    Pz.arr_index b 14#usize (by decide), bind_ok,
    Pz.arr_index b 15#usize (by decide), bind_ok]
  simp only [UScalar.ofNatCore_val_eq]

/-- `datagram::quads16_be` returns `quads16BeValue b`. -/
theorem quads16_be_eq (b : Std.Array U8 16#usize) :
    datagram.quads16_be b = ok (quads16BeValue b) := by
  have h0 := quadBeValue_lt (quadSlice b 0)
  have h1 := quadBeValue_lt (quadSlice b 4)
  have h2 := quadBeValue_lt (quadSlice b 8)
  have h3 := quadBeValue_lt (quadSlice b 12)
  rw [quads16_index_reduce, quad_be_eq, bind_ok, quad_be_eq, bind_ok]
  obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := quadBeValue (quadSlice b 0)) (y := quadBeValue (quadSlice b 4))
      (by scalar_tac))
  rw [hs1, bind_ok, quad_be_eq, bind_ok]
  obtain ⟨s2, hs2, hs2v⟩ := Library.ok_of_spec
    (U64.add_spec (x := s1) (y := quadBeValue (quadSlice b 8)) (by scalar_tac))
  rw [hs2, bind_ok, quad_be_eq, bind_ok]
  obtain ⟨s3, hs3, hs3v⟩ := Library.ok_of_spec
    (U64.add_spec (x := s2) (y := quadBeValue (quadSlice b 12)) (by scalar_tac))
  rw [hs3]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [quads16BeValue_val]
  omega

end ProtoUdpEffect
