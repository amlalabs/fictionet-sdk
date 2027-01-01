import IpLayer.Effect.Ip.Unblocked
import Library

/-! # IP waits for nothing once it is told it may go on -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- After `unblocked` nothing is deferred. -/
theorem nothing_deferred {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked mem before = ok after) :
    after.deferred_at = core.num.U64.MAX := by
  rw [IpEffect.ip_unblocked_effect] at run
  exact (congrArg (·.deferred_at) (Library.ok_inj run)).symm

#print axioms nothing_deferred

end IpLayerTop
