import IpLayer.Top.Form.AdmissionView
import IpLayer.Lemmas.Host.RedirOf

/-! # What a caller can know of an IP value between two calls

`IpHostView` is IP as its caller knows it: what an owed message is checked against (`IpAdmissionView`:
the caller's settings, the addresses, the static routes, the learned Redirect and the clock), and
beside it how many routes are installed, how many addresses and routes IP keeps at most, how many
IPv6 addresses it configured for itself, the groups joined, what is left of the rate limit of IPv4
error messages, whether an IPv4 address is being acquired, and the IPv6 next hop last chosen. Every
field is a plain value. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- IP as its caller knows it. -/
structure IpHostView extends IpAdmissionView where
  /-- How many static routes are installed: IPv4, IPv6. -/
  routeCount : Nat × Nat
  /-- The most static routes IP keeps: IPv4, IPv6. -/
  routeRoom : Nat × Nat
  /-- The most addresses IP keeps: IPv4, IPv6. -/
  addressRoom : Nat × Nat
  /-- How many IPv6 addresses IP configured for itself (RFC 4862). -/
  configured6 : Nat
  /-- The IPv4 groups joined (RFC 1112). -/
  groups4 : List U32
  /-- The IPv6 groups joined (RFC 4291 2.7). -/
  groups6 : List U128
  /-- How many groups are joined: IPv4, IPv6. -/
  groupCount : Nat × Nat
  /-- What is left of the rate limit of IPv4 error messages (RFC 1812 4.3.2.8): the messages that may
  still go, and the time they were last counted at. -/
  errors4 : Nat × Nat
  /-- Whether an IPv4 address is being acquired on the link (RFC 3927 2.1). -/
  acquiring4 : Bool
  /-- The IPv6 next hop last chosen: the source, the destination and the hop, and until when it holds. -/
  lastHop6 : (U128 × U128 × Option U128) × U64

/-- The reading of a host whose tables of addresses and of static routes read as the four slices given. -/
def tablesView {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses4 : Slice Cidr4) (addresses6 : Slice Cidr6) (routes4 : Slice routes.Route4)
    (routes6 : Slice routes.Route6) : IpHostView where
  config := host.config
  stored := host.now
  redirect4 := redirOf host
  router4 := host.redirect4_router
  addresses4 := addresses4.val.take host.v4_len.val
  addresses6 := ⟨addresses6.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
  routes4 := routes4.val.take host.routes4_len.val
  routes6 := routes6.val.take host.routes6_len.val
  default4 := host.default4.val
  default6 := host.default6.val
  routeCount := (host.routes4_len.val, host.routes6_len.val)
  routeRoom := (host.route_limits.1.val, host.route_limits.2.val)
  addressRoom := (host.address_limits.1.val, host.address_limits.2.val)
  configured6 := host.six.len.val
  groups4 := host.groups4.val.take host.groups4_len.val
  groups6 := host.groups6.val.take host.groups6_len.val
  groupCount := (host.groups4_len.val, host.groups6_len.val)
  errors4 := (host.limit4.tokens.val, host.limit4.last.val)
  acquiring4 := match host.acquiring4 with
    | .OnLink => true
    | .No => false
  lastHop6 := (host.last6, host.last6_until)

/-- `after` has what `view` has of all that only a configuration and the setters decide: the static routes
and how many are installed, the most routes and addresses IP keeps, how many IPv6 addresses it configured
for itself, the link MTU, `any_ip`, the groups joined and how many they are. -/
structure IpHostView.Settled (view after : IpHostView) : Prop where
  routes4 : after.routes4 = view.routes4
  routes6 : after.routes6 = view.routes6
  routeCount : after.routeCount = view.routeCount
  routeRoom : after.routeRoom = view.routeRoom
  addressRoom : after.addressRoom = view.addressRoom
  configured6 : after.configured6 = view.configured6
  mtu : after.config.mtu = view.config.mtu
  anyIp : after.config.any_ip = view.config.any_ip
  groups4 : after.groups4 = view.groups4
  groups6 : after.groups6 = view.groups6
  groupCount : after.groupCount = view.groupCount

theorem IpHostView.Settled.refl (view : IpHostView) : view.Settled view :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IpHostView.Settled.trans {a b c : IpHostView} (first : a.Settled b) (second : b.Settled c) : a.Settled c :=
  ⟨second.routes4.trans first.routes4, second.routes6.trans first.routes6, second.routeCount.trans first.routeCount,
    second.routeRoom.trans first.routeRoom, second.addressRoom.trans first.addressRoom,
    second.configured6.trans first.configured6, second.mtu.trans first.mtu, second.anyIp.trans first.anyIp,
    second.groups4.trans first.groups4, second.groups6.trans first.groups6,
    second.groupCount.trans first.groupCount⟩

/-- `Settled`, and the same left of the rate limit of IPv4 error messages. -/
structure IpHostView.Fitted (view after : IpHostView) : Prop where
  settled : view.Settled after
  errors4 : after.errors4 = view.errors4

theorem IpHostView.Fitted.refl (view : IpHostView) : view.Fitted view := ⟨.refl view, rfl⟩

theorem IpHostView.Fitted.trans {a b c : IpHostView} (first : a.Fitted b) (second : b.Fitted c) : a.Fitted c :=
  ⟨first.settled.trans second.settled, second.errors4.trans first.errors4⟩

end IpLayerTop
