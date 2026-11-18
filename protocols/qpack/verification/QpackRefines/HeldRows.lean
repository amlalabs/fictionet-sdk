module

public import FictionetProtoQpack

@[expose] public section

set_option autoImplicit false

/-! # The decoder's held rows

The sections a decoder holds on blocked streams are the first `held_count`
rows of `held`, oldest first. -/

open Aeneas Aeneas.Std
open fictionet_proto_qpack

namespace QpackRefines

/-- The live held sections, oldest first. -/
def rows (d : decoder.Decoder) : List decoder.Held := d.held.val.take d.held_count.val

/-- The held storage is consistent. -/
def HeldOk (d : decoder.Decoder) : Prop := d.held_count.val ≤ d.held.length

end QpackRefines
