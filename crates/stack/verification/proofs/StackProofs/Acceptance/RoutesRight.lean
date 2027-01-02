import StackProofs.Acceptance.NextHop

/-! # The router a network uses, by the routes the program gave

`RoutesRight routes table` says of the routing table `table` what the program knows from its own list `routes`, for every
destination of either family and at every time. The router that the table gives is the one of a route of the list that leads
there now, and of the longest prefix among those ("Longest Match", RFC 1812 5.2.4.3). Of several with that prefix it is the
first in the list. The table gives no router only when no route of the list leads there.

A route leads to the destinations of its prefix until it expires (`LeadsTo`). One of one family through a router of the other,
or through 0.0.0.0, leads nowhere.

When a default router did not answer, the network goes on to the next default route, and `tried` is the place in the table
from which it looks for one. It is 0 when routes are set. With another place, any default route of the list may be the one in
use, and all else is the same. Which one it is, IP's rules say (`rfc/ip/DEVIATIONS.md`).

This is said of the lookup in the table, not of the frames that go out. For IPv4 the frames are judged by the same list, by
`StationsRight` of `NextHop.lean`, whose rule `Leads` is this one (`leadsTo_v4`): `goesRight_of_goesBy4` proves that the
router of the lookup is the hop it asks for, or one that Redirects lead to from there, and `CallRan.stationsRight` proves it
of the calls. For IPv6 `RoutedOwn` says that the messages of the host itself (ICMP) go to the router of the table, and
`StationsRight6` of `NextHop6.lean` judges the packets of UDP and TCP by `ByTheList`.

Not asked: whether the destination needs a router at all, a Redirect (`GoesBy` of `NextHop.lean` asks of it), and a router
that is a broadcast address, which IP does not use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_layer_ip.given

set_option autoImplicit false

namespace StackAccept

/-- The route leads to `dst` at the time `clock`. Its expiry counts in whole milliseconds, as `Route` says. -/
def LeadsTo (clock : Int) (dst : addresses.Address) (r : GivenRoute) : Prop :=
  isV6 r.cidr.address = isV6 dst ∧ isV6 r.via_router = isV6 dst ∧ valueOf r.via_router ≠ 0 ∧
  r.cidr.length.val ≤ widthOf (isV6 dst) ∧
  (∀ t, r.expires_at = some t → clock.toNat / 1000 ≤ t.micros.val / 1000) ∧
  Shares (isV6 dst) (valueOf r.cidr.address, r.cidr.length.val) (valueOf dst)

/-- For an IPv4 destination it is `Leads`, the rule by which the frames are judged. -/
theorem leadsTo_v4 {clock : Int} {dst : addresses.Address} (v4 : isV6 dst = false) (r : GivenRoute) :
    LeadsTo clock dst r ↔ Leads clock (valueOf dst) r := by
  simp only [LeadsTo, Leads, v4, widthOf, Bool.false_eq_true, ↓reduceIte]

/-- The router that the table gives for `dst`: the one of the row that IP's lookup finds, else the default gateway. -/
def routerOf (table : Routing) (tried : Usize) (dst : addresses.Address) (now : U64) : Result (Option Nat) :=
  match dst with
  | .V4 octets => do
    let row ← routes.lookup4 table.routes4.to_slice table.routes4_len tried (core.num.U32.from_be_bytes octets) now
    ok ((row <|> if table.gateway4 = 0#u32 then none else some table.gateway4).map (·.val))
  | .V6 octets => do
    let row ← routes.lookup6 table.routes6.to_slice table.routes6_len tried (core.num.U128.from_be_bytes octets) now
    ok ((row <|> if table.gateway6 = 0#u128 then none else some table.gateway6).map (·.val))

/-- `router` is what the list has for `dst`. `moved`: a default router did not answer since the routes were set. -/
def ByTheList (list : List GivenRoute) (moved : Prop) (clock : Int) (dst : addresses.Address) : Option Nat → Prop
  | none => ∀ r ∈ list, ¬ LeadsTo clock dst r
  | some router => ∃ before r after, list = before ++ r :: after ∧ LeadsTo clock dst r ∧ router = valueOf r.via_router ∧
      (∀ other ∈ list, LeadsTo clock dst other → other.cidr.length.val ≤ r.cidr.length.val) ∧
      ((moved ∧ r.cidr.length.val = 0) ∨
        ∀ other ∈ before, LeadsTo clock dst other → other.cidr.length.val < r.cidr.length.val)

/-- The table gives for every destination, at every time, the router that the program's list has for it. -/
def RoutesRight (list : List GivenRoute) (table : Routing) : Prop :=
  ∀ (tried : Usize) (dst : addresses.Address) (clock : fictionet_core.Time) (now : U64), now.val = clock.micros.val / 1000 →
    ∃ router, routerOf table tried dst now = ok router ∧ ByTheList list (tried ≠ 0#usize) clock.micros.val dst router

end StackAccept
