import FictionetBlock.Groups.block_Block_Insts_CoreConvertAsMutSlice

/-! # A block is storage as a vector is -/

open Aeneas Aeneas.Std Result
open fictionet_block.block

namespace BlockProofs

/-- A `Block` is written to as a `Vec` is. -/
theorem block_as_mut (T A : Type) :
    Block.Insts.CoreConvertAsMutSlice T A = alloc.vec.Vec.Insts.CoreConvertAsMutSlice T := by
  refine congrArg core.convert.AsMut.mk (funext fun values => ?_)
  unfold Block.Insts.CoreConvertAsMutSlice.as_mut
  exact Std.bind_ok _ _

end BlockProofs
