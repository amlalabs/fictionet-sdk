import NetProofs.Lemmas.TopCore

/-! # The stack as `net` configures it at the start: the names

`net` builds its stack with `Stack::new` at time 0 (`NetTopCore.netStackNew`)
and then calls `Stack::configure` once with its IPv4 and IPv6 addresses and
default gateways, no static route. After that call IP holds the addresses
in its own tables (`held4`, `held6`): every IPv4 address `Host::add4`
took, and on a bare IP link of MTU at least 1280 every IPv6 address the
link assigned at once (on Ethernet the addresses are tentative, so none).
The link holds the directed broadcasts of the IPv4 addresses IP took
(`Directed`), at most four. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- The IPv4 addresses IP holds, in order. -/
def held4 (st : Stack) : List fictionet_layer_ip.Cidr4 :=
  st.ip.host.v4.val.take st.ip.host.v4_len.val

/-- The IPv6 addresses IP holds, in order. -/
def held6 (st : Stack) : List fictionet_layer_ip.Cidr6 :=
  st.ip.host.v6.val.take st.ip.host.v6_len.val

/-- IP's configuration as `net` builds it: `Config::new(mtu)` with the
loopback flag and the two default gateways. -/
def stackIpConfigWith (mtu : Usize) (loopback : Bool) (gateway4 : U32) (gateway6 : U128) :
    fictionet_layer_ip.Config :=
  { NetTopCore.stackIpConfig mtu loopback with gateway4 := gateway4, gateway6 := gateway6 }

/-- `bs` are the directed broadcasts of the IPv4 addresses `cs`, in order:
`address | !mask` of each address whose prefix is shorter than /31
(`Stack::configure`, RFC 919, RFC 922). -/
inductive Directed : List fictionet_layer_ip.Cidr4 → List U32 → Prop
  | nil : Directed [] []
  | short {c : fictionet_layer_ip.Cidr4} {cs : List fictionet_layer_ip.Cidr4} {bs : List U32} {m : U32}
      (prefixShort : c.prefix.val < 31) (mask : fictionet_layer_ip.mask4 c.prefix = ok m)
      (rest : Directed cs bs) :
      Directed (c :: cs) ((c.address ||| ~~~m) :: bs)
  | long {c : fictionet_layer_ip.Cidr4} {cs : List fictionet_layer_ip.Cidr4} {bs : List U32}
      (prefixLong : 31 ≤ c.prefix.val) (rest : Directed cs bs) :
      Directed (c :: cs) bs

end NetConfigured
