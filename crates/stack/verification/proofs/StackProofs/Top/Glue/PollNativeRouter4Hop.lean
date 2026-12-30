import IpLayer.Top.Admission.Named4
import IpLayer.Top.Routed.OrderedHop4

/-! # The messages an IPv4 event makes owed go by their own paths -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- Each of these messages is an IPv4 datagram, and goes to a first hop of its own path at `now`, by the host `cfg` with
`address` among its own. -/
def RoutedOwe4 (cfg : HostConfig) (address : TakenAddress) (r4 : List routes.Route4) (r6 : List routes.Route6) (paths : HostPaths)
    (now : Nat) (owe : List StackBoundary.Frame) : Prop :=
  ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧ address.OnlySelf4 f.bytes ∧
    OrderedFirstHopWithStatic (hostConfigTaking cfg address) r4 r6 paths now (Whole.key4 f.bytes) f.nextHop

theorem RoutedOwe4.nil {cfg : HostConfig} {address : TakenAddress} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths : HostPaths} {now : Nat} : RoutedOwe4 cfg address r4 r6 paths now [] := fun _ no => nomatch no

end StackGlue.Poll
