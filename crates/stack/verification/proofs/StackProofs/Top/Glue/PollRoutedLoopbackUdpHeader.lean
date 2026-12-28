import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
import StackProofs.Top.Glue.PollBareIpLoopbackUdpPrepare
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Lemmas.Host.IsDirect4
import AddressOctets
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: UDP prepare, IPv4 header and transmit plan

The routed versions of `PollBareIpLoopbackUdpPrepare` and
`PollBareIpLoopbackIpv4Header`: one queued datagram from the loopback address
`192.0.2.1` to the peer `198.51.100.7`. Native UDP prepare hands IP the exact
request; `Host.header_for` admits it through the next hop the installed route
rows give, and the bare-IP transmit plan takes the twenty-byte header. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem linkMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private abbrev ipm := ipMem R0 MB0
/-- The routed host as the poll's send sees it: the loopback address, the
standard configuration with the default gateway, installed routes, no cached
route, no redirect, no path MTU, and the native next hop `hop` for the peer. -/
structure RoutedHostReady (h : StackHost R0 MB0) (hop : U32) : Prop where
  addressCount : h.v4_len = 1#usize
  address : h.v4.val[0]? = some bareIpLoopbackCidr
  config : h.config = { initStackIpConfig 1500#usize true h.config.ipv4_id_key with gateway4 := routedDefault4 }
  lastRoute : h.last4 = (0#u32, none)
  noRedirect : h.redirect4_set = false
  routesOn : h.routes4_len = 2#usize
  noPmtu : h.has_pmtu4 = false
  payloadLimit : h.payload_max.1 = 1480#u32
  route : fictionet_layer_ip.Host.next_hop4_for_at ipm h bareIpLoopbackCidr.address routedPeer4 0#u8 h.now = ok (some hop)

end StackGlue.Poll
