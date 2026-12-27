module

public import FictionetProtoUdp.Groups.datagram_quad_be
import all FictionetProtoUdp.Groups.datagram_quad_be

/-! # `datagram::quad_be`, the one place proofs read it

`quad_be` reads four octets as a big-endian 32-bit integer and widens it to 64
bits.

`quad_be_eq` gives its exact answer as `quadBeValue`. This is the only file
that unfolds `datagram.quad_be`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The 64-bit value `datagram::quad_be` returns for four octets. -/
def quadBeValue (b : Std.Array U8 4#usize) : U64 :=
  UScalar.cast .U64 (core.num.U32.from_be_bytes b)

/-- `quadBeValue` fits in 32 bits. -/
theorem quadBeValue_lt (b : Std.Array U8 4#usize) : (quadBeValue b).val < 4294967296 := by
  unfold quadBeValue
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  scalar_tac

/-- `datagram::quad_be` returns the big-endian 32-bit value widened to 64 bits. -/
theorem quad_be_eq (b : Std.Array U8 4#usize) :
    datagram.quad_be b = ok (quadBeValue b) := by
  unfold datagram.quad_be quadBeValue
  simp only [lift, bind_ok]

end ProtoUdpEffect
