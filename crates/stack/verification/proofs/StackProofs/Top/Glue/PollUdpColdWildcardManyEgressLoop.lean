import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import UdpLayer.Top.PullSelect

/-! # Ordered indexed UDP evidence through native egress

The step laws apply to successful native round and retry-pull equations. The
final TCP sweep requires no UDP step laws. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Ordered additions to the ordinary run, native pulls and wildcard events. -/
structure ColdWildcardEgressEvents where
  ordinary : List RetainedUdpEvent
  pulls : List UdpPullHistoryItem
  wildcards : List ColdWildcardEvent

def ColdWildcardEgressEvents.empty : ColdWildcardEgressEvents := ⟨[], [], []⟩

def ColdWildcardEgressEvents.append (left right : ColdWildcardEgressEvents) :
    ColdWildcardEgressEvents :=
  ⟨left.ordinary ++ right.ordinary, left.pulls ++ right.pulls,
    left.wildcards ++ right.wildcards⟩

@[simp] theorem ColdWildcardEgressEvents.append_empty (events : ColdWildcardEgressEvents) :
    events.append .empty = events := by
  cases events
  simp [append, empty]

theorem ColdWildcardEgressEvents.append_assoc (a b c : ColdWildcardEgressEvents) :
    (a.append b).append c = a.append (b.append c) := by
  cases a
  cases b
  cases c
  simp [append, List.append_assoc]

/-- The current tracker and refusal at a native state, with all three histories. -/
structure ColdWildcardEgressHistory where
  events : ColdWildcardEgressEvents
  tracked : List ColdWildcardTracked
  refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)

end StackGlue.Poll
