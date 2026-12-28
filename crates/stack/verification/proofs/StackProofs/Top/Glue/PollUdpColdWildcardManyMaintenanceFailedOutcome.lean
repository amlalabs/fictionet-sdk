import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFrame
import UdpLayer.Effect.ResolutionFailure

/-! # What native UDP `failed_v6` does with any number of queued cold wildcards

`Layer.failed_v6` marks every socket that waits for `token`, then, if no SEND
error is owed, drops the head of the first such row and owes its report. A
tracked wildcard has no IPv6 lookup yet, so the dropped head is always an
ordinary packet, and a wildcard behind it moves down by one.

When a SEND error is owed the marked heads stay queued. If that error is a
wildcard's local refusal, the ordinary run holds a failed packet and no error,
which `ColdWildcardManyTableState.slotSound` excludes. `ColdWildcardManyOwingState`
is the table state with that clause asked for only when no error is owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyFailedOutcome

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
/-- `ColdWildcardManyTableState` in which failed heads may still be queued while
a SEND error is owed. -/
structure ColdWildcardManyOwingState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h))
    n tagged tracked refusal
  slotSound : u.send_error = none → q.res.ReportSlotSound

/-- The notice that the IPv6 lookup `token` failed, as an event of the ordinary run. -/
abbrev retainedFailedV6 (token : U128) : RetainedUdpEvent :=
  .configured (.pull (.base (.notice (.failed token.val))))

/-- A queued ordinary packet after that notice. -/
abbrev pendingAfterFailedV6 (token : U128) (entry : Usize × Udp.Host.PendingSend) :
    Usize × Udp.Host.PendingSend :=
  (entry.1, { entry.2 with resolution := entry.2.resolution.recordFailure token.val })

end ColdWildcardManyFailedOutcome

end StackGlue.Poll
