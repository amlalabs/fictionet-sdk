import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback

/-! # No IP call the stack makes outside a group call and `set_any_ip` writes what the program set of IP

Each case reads it off `SameSettled`, proved of the same call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What the program set of IP is `set`. -/
def ProgramSetIs (set : List U32 × List U128 × (Nat × Nat) × Bool)
    (ip : StackEffect.StackIp im) : Prop :=
  programSet ip.host = set

theorem SameSettled.keeps_program_set {set} {a b : StackEffect.StackIp im}
    (same : SameSettled a b) : IpKept (ProgramSetIs set) a b := fun held => same.programSet_eq.trans held

/-- Every IP call outside a configuration leaves what the program set. -/
theorem programSetKeeper (set) : IpKeeper (ProgramSetIs (im := im) set) where
  arrive ran := ((SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  unblocked ran := ((SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads ran).settled).keeps_program_set
  lower_progress ran := ((SameFitted.of (IpLayerTop.lower_progress_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  set_acquiring4 ran := ((SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  emit ran := ((SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  unsent ran := ((SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  want ran := ((SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  wrap ran := ((SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws ran).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled).keeps_program_set
  prepare ran := ((SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  path_too_big ran := ((SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  refused ran := (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws ran)).keeps_program_set
  release ran := (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws ran)).keeps_program_set
  expire ran := ((SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)).settled).keeps_program_set
  take_failed_v6 ran := fun held => (congrArg programSet (ip_take_failed_v6_keeps_now ran) :).trans held
  path_mtu_clock ran := (SameFitted.of (IpLayerTop.path_mtu_clock_reads StackDriven.ipMem_laws ran)).settled.keeps_program_set

#print axioms programSetKeeper

end StackGlue.Poll
