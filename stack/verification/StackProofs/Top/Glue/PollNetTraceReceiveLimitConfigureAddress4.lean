import LinkLayer.Top.Address4
import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressArp

/-! An IPv4 address taken or withdrawn: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.address4` does not read the receive limit and returns the one it got. -/
theorem address4_kept (request : fictionet_interface_packets.Address4Request) :
    KeptBy withLimit (fun s : ArrayLink => Link.address4 Mem s request) := by
  intro before answer run
  have run : Link.address4 Mem before request = ok answer := run
  have frame := LinkAddress4.address4_frame Mem run
  constructor
  · intro limit
    obtain ⟨due, again, same⟩ :=
      LinkAddress4.address4_reads (s := before) (t := withLimit limit before) rfl rfl rfl rfl rfl run
    cases same rfl rfl
    have limited := congrArg (fun link : ArrayLink => (ok (withLimit limit link) : Result ArrayLink)) frame.symm
    exact again.trans limited
  · have own : before.receive_limit = answer.receive_limit := by rw [frame]
    rw [own]
    rfl

end ReceiveLimit

/-- The same call on the comparison Link returns the comparison of the actual Link,
which keeps its limit. -/
theorem unboundedReceive_address4 {before after : ArrayLink} {request : fictionet_interface_packets.Address4Request}
    (run : Link.address4 Mem before request = ok after) :
    Link.address4 Mem (unboundedReceive before) request = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.address4_kept request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.address4_kept
#print axioms unboundedReceive_address4

end StackGlue.Poll
