import IpLayer.Lemmas.UnresolvedHop
import RfcFormIpReading
import FictionetLayerLink

/-! # The kinds of notice the link queues for IP

What each queued link notice does to the RFC host's state when IP takes it
without reconfiguring (`afterNotice`): an unreachable notice drops the owed
messages to its next hop and what the host routes through it, a parameter
notice moves the IPv6 link MTU. `KeepsSix`: the notice leaves IP's IPv6 addresses and
router as they are. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackDifftest

open FictionetSpec.Ip.Host in
/-- The RFC host after a queued notice that keeps its IPv6 addresses and router. -/
def afterNotice (mtu : Nat) (q : Whole.State) : fictionet_layer_link.OwedUp → Whole.State
  | .Unreachable hop _ => IpLayerDropTo.hopLost (.V6 (core.num.U128.to_be_bytes hop)) q
  | .Unreachable4 hop => IpLayerDropTo.hopLost (.V4 (core.num.U32.to_be_bytes hop)) q
  | .Parameters p => { q with linkMtu6 := linkMtuAfter mtu q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p) }
  | .Address _ => q

/-- A queued link notice IP takes without changing its IPv6 addresses or
router: an unreachable notice, or a parameter notice naming the router IP
has. An address report can assign or withdraw an address. -/
def KeepsSix (router : U128) : fictionet_layer_link.OwedUp → Prop
  | .Parameters p => p.router = router
  | .Address _ => False
  | .Unreachable _ _ => True
  | .Unreachable4 _ => True

end StackDifftest
