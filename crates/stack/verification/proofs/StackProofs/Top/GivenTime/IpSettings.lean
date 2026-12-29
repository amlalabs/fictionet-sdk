import StackProofs.Acceptance.OnMemory
import FictionetStack
import StackProofs.Effect.Tx.Memory

/-! # The time a setting of the stack hands to IP

A setting gives no time. The stack hands IP the time on its own clock. Two of its functions do that:
`set_any_ip`, and `configure`, which `set_ip_addrs` and a poll that owes new routes call. The others
(`set_loopback`, `set_reassembly_timeout`, the four of the groups) hand IP no time.

`PassesClock` says it of IP itself: what the function makes of IP is what IP's own functions make of
it when each is called at the stack's clock. It holds of every stack, reached or not. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory}

/-- The host's part of IP, as the stack holds it. -/
abbrev IpHost (im : IpMemory) :=
  Host im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) im.Reassembly im.Messages
    im.MessageBytes (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- IP, as the stack holds it. -/
abbrev IpHeld (im : IpMemory) :=
  Ip im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) im.Reassembly im.Messages
    im.MessageBytes (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- The addresses given one by one to the host. -/
def addEach4 : List Cidr4 → IpHost im → Result (IpHost im)
  | [], host => ok host
  | cidr :: rest, host => do
      let (_, host) ← Host.add4 (ipMem im) host cidr
      addEach4 rest host

/-- IP's own functions for new addresses, routes and routers, in the order the stack calls them, each
that takes a time given `now`. Of the lists only the first `n4` and `n6` count, at most the eight there are.
Addresses that no host may have are refused, and nothing changes. -/
def configureAt (now : U64) (ip : IpHeld im) (addrs4 : Array Cidr4 8#usize) (n4 : Usize)
    (addrs6 : Array Cidr6 8#usize) (n6 : Usize) (routing : given.Routing) :
    Result (Bool × IpHeld im) := do
  let s4 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4))
    addrs4 { «end» := if n4.val < 8 then n4 else 8#usize }
  let s6 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6))
    addrs6 { «end» := if n6.val < 8 then n6 else 8#usize }
  let valid ← Ip.addrs_valid (ipMem im) s4 s6
  if valid then
    let host ← Host.set_now (ipMem im) ip.host now
    let (redirect, host) ← Host.take_redirect4 (ipMem im) host now
    let host ← addEach4 s4.val { host with v4_len := 0#usize }
    let host ← install_routes im.mem host now routing
    let ip ← Ip.configured (ipMem im) { ip with host := host }
    let ip ← Ip.set_gateway4 (ipMem im) ip now routing.gateway4 redirect
    let ip ← Ip.configure6 (ipMem im) ip now s6 routing.gateway6
    ok (true, ip)
  else ok (false, ip)

/-- The two functions of a stack that hand IP a time and are given none. -/
structure Setters (lm : _root_.Link.Calls.LinkMemory) where
  setAnyIp : ∀ {im : IpMemory}, stackOn! lm im → Bool → Result (stackOn! lm im)
  configure : ∀ {im : IpMemory}, stackOn! lm im → Array Cidr4 8#usize → Usize → Array Cidr6 8#usize → Usize →
    given.Routing → Result (Bool × stackOn! lm im)

/-- Those of the stack that ships. -/
def shippedSetters (lm : _root_.Link.Calls.LinkMemory) : Setters lm where
  setAnyIp {im} := Stack.set_any_ip lm.mem im.mem
  configure {im} := Stack.configure lm.mem im.mem

/-- Each hands IP the stack's clock, `last_now`. -/
structure PassesClock (setters : Setters lm) : Prop where
  anyIp : ∀ {im : IpMemory} {before after : stackOn! lm im} {on : Bool}, setters.setAnyIp before on = ok after →
    Ip.set_any_ip (ipMem im) before.ip before.last_now on = ok after.ip
  configure : ∀ {im : IpMemory} {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : given.Routing} {accepted : Bool},
    setters.configure before v4 n4 v6 n6 routing = ok (accepted, after) →
      configureAt before.last_now before.ip v4 n4 v6 n6 routing = ok (accepted, after.ip)

end StackAccept
