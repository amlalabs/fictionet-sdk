import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! # `InterfaceOf.configure` and the deferred entry under any receive limit -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

def unboundedInterface (interface : ifaceOn! lm R MB) : ifaceOn! lm R MB :=
  { interface with stack := unboundedStack interface.stack }

/-- The explicit call, accepted or refused. -/
theorem interface_configure_unbounded {before after : ifaceOn! lm R MB} {requested : iface.Addressing}
    {accepted : Bool} (run : iface.InterfaceOf.configure lm.mem before requested = ok (accepted, after)) :
    iface.InterfaceOf.configure lm.mem (unboundedInterface before) requested = ok (accepted, unboundedInterface after) ∧
      after.stack.link.receive_limit = before.stack.link.receive_limit := by
  unfold iface.InterfaceOf.configure at run ⊢
  obtain ⟨⟨answer, stack⟩, configured, run⟩ := Library.bind_ok_inv run
  obtain ⟨same, kept⟩ := stack_configure_unbounded configured
  erw [same]
  rw [Std.bind_ok]
  cases answer with
  | false =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, kept⟩
  | true =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, kept⟩

/-- The deferred call, which a poll makes when addresses were set. -/
theorem interface_routes_due_unbounded {before after : ifaceOn! lm R MB}
    (run : iface.InterfaceOf.routes_due lm.mem before = ok after) :
    iface.InterfaceOf.routes_due lm.mem (unboundedInterface before) = ok (unboundedInterface after) ∧
      after.stack.link.receive_limit = before.stack.link.receive_limit := by
  unfold iface.InterfaceOf.routes_due at run ⊢
  obtain ⟨⟨answer, stack⟩, configured, run⟩ := Library.bind_ok_inv run
  obtain ⟨same, kept⟩ := stack_configure_unbounded configured
  obtain rfl := (Library.ok_inj run).symm
  erw [same]
  rw [Std.bind_ok]
  exact ⟨rfl, kept⟩

/-- Both entries as the native run already used: the same answer, and the same fields
kept or replaced. -/
theorem NativeInterfaceConfigureRun.unbounded {before after : ifaceOn! lm R MB}
    {requested : iface.Addressing} {deferred accepted : Bool}
    (step : NativeInterfaceConfigureRun before after requested deferred accepted) :
    NativeInterfaceConfigureRun (unboundedInterface before) (unboundedInterface after) requested deferred accepted ∧
      after.stack.link.receive_limit = before.stack.link.receive_limit := by
  obtain ⟨same, kept⟩ := stack_configure_unbounded step.native
  refine ⟨⟨same, ?_⟩, kept⟩
  have returned := congrArg unboundedInterface step.returned
  refine returned.trans ?_
  cases accepted <;> cases deferred <;> rfl

#print axioms interface_configure_unbounded
#print axioms interface_routes_due_unbounded
#print axioms NativeInterfaceConfigureRun.unbounded

end StackGlue.Poll
