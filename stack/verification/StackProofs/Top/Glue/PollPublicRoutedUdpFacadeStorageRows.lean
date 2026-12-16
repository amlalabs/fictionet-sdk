import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps
import StackProofs.Top.Glue.PollRowsReadInjective

/-! The owned and borrowed UDP storage dictionaries as checked instances of
row tables determined by their reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Equal non-row fields and row reads give physical UDP equality on storage
determined by its reads. -/
theorem UdpRowsExtEq.eq_of_readInjective {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr}
    (injective : RowsReadInjective mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : Udp UM U P Rows Addr} (same : UdpRowsExtEq mem before after) :
    after = before := by
  rw [same.sameFields, injective _ _ same.countEq same.rowEq]

theorem vecUdp_rowsReadInjective (boot : Bootstrap) :
    RowsReadInjective (vecUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst := by
  refine rowsReadInjective_blanket (sliceLawful_vec _) ?_
  rintro ⟨a⟩ ⟨b⟩ s ha hb
  obtain rfl := Library.ok_inj ha
  obtain rfl := Library.ok_inj hb
  rfl

theorem borrowUdp_rowsReadInjective (boot : Bootstrap) :
    RowsReadInjective (borrowUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst :=
  rowsReadInjective_blanket (sliceLawful_mutSlice _) fun _ _ _ ha hb =>
    (Library.ok_inj ha).trans (Library.ok_inj hb).symm

/-- Equal reads of two owned UDP states are physical equality. -/
theorem udpRowsExtEq_eq_vec {boot : Bootstrap}
    {before after : Udp Unit (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8))) UdpAddresses}
    (same : UdpRowsExtEq (vecUdpMemory boot) before after) : after = before :=
  same.eq_of_readInjective (vecUdp_rowsReadInjective boot)

/-- Equal reads of two borrowed UDP states are physical equality. -/
theorem udpRowsExtEq_eq_borrow {boot : Bootstrap}
    {before after : Udp Unit (Slice Meta) (Slice U8)
      (Slice (Socket (Slice Meta) (Slice U8))) UdpAddresses}
    (same : UdpRowsExtEq (borrowUdpMemory boot) before after) : after = before :=
  same.eq_of_readInjective (borrowUdp_rowsReadInjective boot)

#print axioms UdpRowsExtEq.eq_of_readInjective
#print axioms udpRowsExtEq_eq_vec
#print axioms udpRowsExtEq_eq_borrow

end StackGlue.Poll
