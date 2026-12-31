import IpLayer.Top.HostReading
import IpLayer.Top.Form.InHost

/-! # The longest packet that a destination takes

Inside the host it is what the host receives, and on the link what its path takes whole. -/

open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- The octets of the longest packet that the host in `st` receives (`receives4`, `receives6`). -/
def hostTakes (c : fictionet_layer_ip.Config) (st : IpEvolvedState) (v6 : Bool) : Nat :=
  if v6 then receives6 (st.hostConfig c) st.q else receives4 (st.hostConfig c) st.q

/-- The octets of the longest packet that goes whole on `path` from the host in `st`. What the host learned of an IPv4 path is in a
cache of its own (`MaxSizesWithPmtu4`). An IPv6 path takes no more than the link does now, which a router may have lowered
since: the path MTU is "the minimum link MTU of all the links in a path" (RFC 8201 2). -/
def pathTakes (c : fictionet_layer_ip.Config) (st : IpEvolvedState) (path : Host.PathKey) : Nat :=
  let host := st.q.cfg6 (st.hostConfig c)
  let limit := st.q.paths.sendLimit host path
  if path.ipv6 then min host.mtu6 limit else st.q.pmtu4.limit limit (Host.addr4 path.destination)

end StackAccept
