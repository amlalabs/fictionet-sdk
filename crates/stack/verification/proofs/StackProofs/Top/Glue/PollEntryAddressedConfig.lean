import FictionetStack.Groups.iface_InterfaceOf_set_addressing
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollUdpTransportChoice
import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.ConfigGen

/-! Entry replay under the same configuration and transport API as egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem advance_time_keeps_context
    {before after : ifaceOn! lm im} {timestamp effective : time.Instant}
    (run : iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (effective, after)) :
    after.cx = before.cx := by
  unfold iface.InterfaceOf.advance_time at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2
    rfl
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    rfl

theorem routes_due_keeps_context {before after : ifaceOn! lm im}
    (run : iface.InterfaceOf.routes_due lm.mem im.mem before = ok after) : after.cx = before.cx := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- After the routes that came due, no setting is left to apply. -/
theorem due_routes_settle {timed configured : ifaceOn! lm im}
    (run : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok configured) :
    configured.changed = false := by
  split at run
  next =>
    unfold iface.InterfaceOf.routes_due at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  next still => cases Library.ok_inj run; exact Bool.eq_false_iff.mpr still

end StackGlue.Poll
