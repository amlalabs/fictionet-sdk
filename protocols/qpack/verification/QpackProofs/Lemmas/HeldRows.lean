module

public import FictionetProtoQpack
public import HpackProofs.Lemmas.Store

@[expose] public section

set_option autoImplicit false

/-! # The decoder's held rows

The sections a decoder holds on blocked streams are the first `held_count`
rows of `held`, oldest first. -/

open Aeneas Aeneas.Std
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]
set_option linter.unusedSectionVars false

/-- The live held sections, oldest first. -/
def rows (d : decoder.Decoder O R S H) : List decoder.Held := (sh.view d.held).val.take d.held_count.val

/-- The held storage is consistent. -/
def HeldOk (d : decoder.Decoder O R S H) : Prop := d.held_count.val ≤ (sh.view d.held).length

end QpackRefines
