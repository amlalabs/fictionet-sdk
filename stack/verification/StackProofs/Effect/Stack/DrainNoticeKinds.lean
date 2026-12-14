import IpLayer.Lemmas.DropTo
import RfcFormIpReading
import FictionetLayerLink

/-! # The kinds of notice the link queues for IP

What each queued link notice does to the RFC host's state when IP takes it
without reconfiguring: an unreachable notice drops the owed messages to its
next hop (`keepQueuedNotice`), a parameter notice moves the IPv6 link MTU
(`queuedLinkMtu`). `KeepsSix`: the notice leaves IP's IPv6 addresses and
router as they are. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackDifftest

/-- The owed messages a queued notice keeps: an unreachable notice drops
those to its next hop; any other keeps them all. -/
def keepQueuedNotice (item : fictionet_layer_link.OwedUp) : StackBoundary.Frame → Bool :=
  match item with
  | .Unreachable hop _ => IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
  | .Unreachable4 hop => IpLayerDropTo.Keep (.V4 (core.num.U32.to_be_bytes hop))
  | _ => fun _ => true

open FictionetSpec.Ip FictionetSpec.Ip.Host in
/-- The IPv6 link MTU after a queued notice: a parameter notice sets it as
`linkMtuAfter` does; any other keeps it. -/
def queuedLinkMtu (mtu : Nat) (current : Option Nat) (item : fictionet_layer_link.OwedUp) : Option Nat :=
  match item with
  | .Parameters p => linkMtuAfter mtu current (RfcFormIpReading.ipLinkParametersOf p)
  | _ => current

/-- A queued link notice IP takes without changing its IPv6 addresses or
router: an unreachable notice, or a parameter notice naming the router IP
has. An address report can assign or withdraw an address. -/
def KeepsSix (router : U128) : fictionet_layer_link.OwedUp → Prop
  | .Parameters p => p.router = router
  | .Address _ => False
  | .Unreachable _ _ => True
  | .Unreachable4 _ => True

end StackDifftest
