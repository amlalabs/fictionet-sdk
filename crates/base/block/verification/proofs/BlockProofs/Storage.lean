import FictionetBlock.Groups.block_Block_Insts_CoreConvertAsMutSlice
import FictionetBlock.Groups.boxed_Boxed_Insts_CoreConvertAsMut
import FictionetBlock.Groups.boxed_Boxed_Insts_CoreConvertAsRef

/-! # A block is storage as a vector is, and a boxed value as the value is -/

open Aeneas Aeneas.Std Result
open fictionet_block.block

namespace BlockProofs

/-- A `Block` is written to as a `Vec` is. -/
theorem block_as_mut (T A : Type) :
    Block.Insts.CoreConvertAsMutSlice T A = alloc.vec.Vec.Insts.CoreConvertAsMutSlice T := by
  refine congrArg core.convert.AsMut.mk (funext fun values => ?_)
  unfold Block.Insts.CoreConvertAsMutSlice.as_mut
  exact Std.bind_ok _ _

/-- A `Boxed` value is read as the value is. -/
theorem boxed_as_ref {U T : Type} (A : Type) (inst : core.convert.AsRef T U) :
    fictionet_block.boxed.Boxed.Insts.CoreConvertAsRef A inst = inst := by
  refine congrArg core.convert.AsRef.mk (funext fun value => ?_)
  unfold fictionet_block.boxed.Boxed.Insts.CoreConvertAsRef.as_ref
  exact Std.bind_ok _ _

/-- And written to. -/
theorem boxed_as_mut {U T : Type} (A : Type) (inst : core.convert.AsMut T U) :
    fictionet_block.boxed.Boxed.Insts.CoreConvertAsMut A inst = inst := by
  refine congrArg core.convert.AsMut.mk (funext fun value => ?_)
  unfold fictionet_block.boxed.Boxed.Insts.CoreConvertAsMut.as_mut
  exact (Std.bind_ok _ _).trans (bind_pure (inst.as_mut value))

end BlockProofs
