import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback

/-! # No IP call the stack makes outside a group call and `set_any_ip` writes what the program set of IP

What every one of them keeps is read off `SameSettled`, proved of the same call. -/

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

/-- What follows IP's settings, every IP call outside a configuration keeps. -/
theorem IpKeeper.of_settled {P : StackEffect.StackIp im → Prop} (settled : ∀ {a b}, SameSettled a b → IpKept P a b) :
    IpKeeper P where
  arrive ran := settled (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ran)).settled
  unblocked ran := settled (SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads ran).settled
  lower_progress ran := settled (SameFitted.of (IpLayerTop.lower_progress_reads StackDriven.ipMem_laws ran)).settled
  set_acquiring4 ran := settled (SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws ran)).settled
  emit ran := settled (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws ran)).settled
  unsent ran := settled (SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws ran)).settled
  want ran := settled (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws ran)).settled
  wrap ran := settled (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws ran).mono fun _ _ =>
      IpLayerTop.Wrapped.fitted)).settled
  inside call := settled (.of (IpLayerTop.local_reads StackDriven.ipMem_laws call))
  prepare ran := settled (SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws ran)).settled
  path_too_big ran := settled (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws ran)).settled
  refused ran := settled (.of (IpLayerTop.refused_reads StackDriven.ipMem_laws ran))
  release ran := settled (.of (IpLayerTop.release_reads StackDriven.ipMem_laws ran))
  expire ran := settled (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)).settled
  take_failed_v6 ran := settled (SameFitted.of_host (ip_take_failed_v6_keeps_now ran)).settled
  path_mtu_clock ran := settled (SameFitted.of (IpLayerTop.path_mtu_clock_reads StackDriven.ipMem_laws ran)).settled

/-- Every IP call outside a configuration leaves what the program set. -/
theorem programSetKeeper (set) : IpKeeper (ProgramSetIs (im := im) set) := .of_settled SameSettled.keeps_program_set

#print axioms programSetKeeper

end StackGlue.Poll
