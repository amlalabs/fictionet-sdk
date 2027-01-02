import StackProofs.Effect.Iface.ClampedStack
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollRankUdp
import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Iface.RoutesDue

/-! Entry replay under the same configuration and transport API as egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem advance_time_keeps_context
    {before after : ifaceOn! lm im} {timestamp effective : fictionet_core.Time}
    (run : iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (effective, after)) :
    after.cx = before.cx := by
  rw [StackEffect.advance_time_ran run]

theorem routes_due_keeps_context {before after : ifaceOn! lm im}
    (run : iface.InterfaceOf.routes_due lm.mem im.mem before = ok after) : after.cx = before.cx := by
  rw [StackEffect.routes_due_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- After the routes that came due, no setting is left to apply. -/
theorem due_routes_settle {timed configured : ifaceOn! lm im}
    (run : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok configured) :
    configured.changed = false := by
  split at run
  next =>
    rw [StackEffect.routes_due_eq] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  next still => cases Library.ok_inj run; exact Bool.eq_false_iff.mpr still

end StackGlue.Poll
