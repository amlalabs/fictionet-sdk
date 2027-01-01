import FictionetLayerIp.Groups.Acquiring

/-! What the choice of a route or a source address reads of the host. Each function of it says so
beside its own spec (`holds4_reads` and the others), so a proof that changes another field, the
ICMP queue for one, needs no body to know the choice stays. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The configured addresses of the native table `six`, the first `len`. -/
def configuredCidrs (six : Configured6) : List Cidr6 := six.addresses.val.take six.len.val

/-- The configured addresses the native table `six` marks as duplicates. -/
def duplicateCidrs (six : Configured6) : List U128 :=
  ((six.addresses.val.zip six.duplicate.val).take six.len.val).filterMap fun p =>
    if p.2 then some p.1.address else none

/-- Whether the native table `six` marks `address` as a duplicate. -/
def isDuplicate (six : Configured6) (address : U128) : Bool :=
  (duplicateCidrs six).any fun a => decide (a = address)

/-- Two hosts agree on every field the choice of a route or a source reads: the configuration, the
addresses, the routes and where the choice of a default route begins, the redirect, the configured IPv6 addresses,
the duplicate IPv6 addresses, and the clock. -/
structure SameRouting (a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  config : a.config = b.config
  now : a.now = b.now
  v4 : a.v4 = b.v4
  v4_len : a.v4_len = b.v4_len
  v6 : a.v6 = b.v6
  v6_len : a.v6_len = b.v6_len
  routes4 : a.routes4 = b.routes4
  routes4_len : a.routes4_len = b.routes4_len
  routes6 : a.routes6 = b.routes6
  routes6_len : a.routes6_len = b.routes6_len
  default4 : a.default4 = b.default4
  default6 : a.default6 = b.default6
  redirect4_set : a.redirect4_set = b.redirect4_set
  redirect4_src : a.redirect4_src = b.redirect4_src
  redirect4_dst : a.redirect4_dst = b.redirect4_dst
  redirect4_tos : a.redirect4_tos = b.redirect4_tos
  redirect4_gw : a.redirect4_gw = b.redirect4_gw
  redirect4_router : a.redirect4_router = b.redirect4_router
  networks : configuredCidrs a.six = configuredCidrs b.six
  duplicates : duplicateCidrs a.six = duplicateCidrs b.six

/-- The ICMP queue is not one of them. -/
theorem SameRouting.queue (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : SameRouting { host with icmp := ring } host := by
  constructor <;> rfl

end IpLayerHost
