import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEntry
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue

/-! # A queued public SEND after a native source check -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry after a native source check at `s4`, `s6` and the addresses `a`. -/
def ExplicitUdpTracked.rechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (t : ExplicitUdpTracked) :
    ExplicitUdpTracked :=
  { t with check := recheckOf t.occ.source t.check (UdpEffect.checkOf s4 s6 a t.occ.source) }

/-- A late entry after a native source check: an ordinary one again. -/
def PublicSourceOccurrence.lateRechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (pos : Nat) :
    PublicSourceOccurrence → PublicSourceEntry
  | .wildcard occ => .wildcard (ColdWildcardTracked.rechecked s4 s6 ⟨occ, pos, .syncedHeld⟩)
  | .named occ => .named (ExplicitUdpTracked.rechecked s4 s6 a ⟨occ, pos, .Held⟩)
  | .bootstrap occ => .late (.bootstrap occ) pos

def PublicSourceEntry.rechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) :
    PublicSourceEntry → PublicSourceEntry
  | .wildcard t => .wildcard (t.rechecked s4 s6)
  | .named t => .named (t.rechecked s4 s6 a)
  | .bootstrap t => .bootstrap t
  | .late occ pos => occ.lateRechecked s4 s6 a pos

end StackGlue.Poll
