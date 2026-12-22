module

public import FictionetPz.Groups.byteorder_U16
public import PzAttr
import all FictionetPz.Groups.byteorder_U16

/-! # `U16::from_wire`, the one place proofs read it

`from_wire` wraps two wire octets as a big-endian `U16` value without changing
the octets.

`u16_from_wire_eq` gives its exact answer. This is the only file that unfolds
`byteorder.U16.Insts.Fictionet_pzFromWire2.from_wire`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_pz

set_option autoImplicit false

namespace PzEffect

/-- `U16::from_wire` returns its two wire octets unchanged. -/
@[pz_wire] theorem u16_from_wire_eq (octets : Std.Array U8 2#usize) :
    byteorder.U16.Insts.Fictionet_pzFromWire2.from_wire octets = ok octets := by
  unfold byteorder.U16.Insts.Fictionet_pzFromWire2.from_wire
  rfl

end PzEffect
