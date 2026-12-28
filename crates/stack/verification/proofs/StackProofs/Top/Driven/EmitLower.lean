import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_Stack_emit_link
import FictionetStack.Groups.tx_Stack_emit_lower

/-! # The stack's lower emission and the full four-layer `Chain` emission -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

theorem entire_frame (input output : Slice U8)
    (same : output.length = input.length) :
    ∃ put, core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) input
      { «end» := input.len } = ok (input, put) ∧ put output = output := by
  let put := fun bytes : Slice U8 => input.setSlice! 0 bytes.val
  refine ⟨put, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    rw [ite_eq_left (by simp)]
    congr 2
    apply Slice.ext
    simp
  · apply Slice.ext
    change output.val.length = input.val.length at same
    simp [put, Slice.setSlice!, List.setSlice!, same]

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

theorem tail_frame (input : Slice U8) (start : Usize) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
      { start, «end» := input.len } =
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      input { start } := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
  simp [Slice.drop, List.slice]
  have h : (input.val.drop start.val).take (input.val.length - start.val) = input.val.drop start.val :=
    List.take_of_length_le (by simp)
  simp only [h]

end StackDriven.Prepare

#print axioms StackDriven.Prepare.entire_frame
#print axioms StackDriven.Prepare.tail_frame
