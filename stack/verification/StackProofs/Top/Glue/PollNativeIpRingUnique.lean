import StackProofs.Top.Glue.PollNativeIpAdmissionStages

/-! A ring holds one list of messages. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- One ring in one memory holds one list of messages. -/
theorem Owes.unique {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {first second : List StackBoundary.Frame} (one : Owes mem ring first) (two : Owes mem ring second) :
    first = second := by
  obtain ⟨ms, bs, held⟩ := one.slices
  obtain ⟨ms', bs', held'⟩ := two.slices
  cases Library.ok_inj (held.queue_ref.symm.trans held'.queue_ref)
  cases Library.ok_inj (held.bytes_ref.symm.trans held'.bytes_ref)
  refine List.ext_getElem (one.frames_len.trans two.frames_len.symm) fun i left right => ?_
  obtain ⟨_, found, _, is⟩ := held.slots i left
  obtain ⟨_, found', _, is'⟩ := held'.slots i right
  cases Option.some.inj (found.symm.trans found')
  exact is.trans is'.symm

variable {R MB : Usize} {host after : StackDifftest.StackHost R MB}

#print axioms Owes.unique

end StackGlue.Poll
