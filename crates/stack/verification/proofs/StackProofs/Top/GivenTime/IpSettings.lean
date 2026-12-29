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
open fictionet_core fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {R MB : Usize}

/-- The host's part of IP, as the stack holds it. -/
abbrev IpHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 16#usize)
    (Array U8 MB) (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- IP, as the stack holds it. -/
abbrev IpHeld (R MB : Usize) :=
  Ip (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 16#usize)
    (Array U8 MB) (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- The addresses given one by one to the host. -/
def addEach4 : List Cidr4 → IpHost R MB → Result (IpHost R MB)
  | [], host => ok host
  | cidr :: rest, host => do
      let (_, host) ← Host.add4 (ipMem R MB) host cidr
      addEach4 rest host

/-- IP's own functions for new addresses, routes and routers, in the order the stack calls them, each
that takes a time given `now`. Of the lists only the first `n4` and `n6` count, at most the eight there are.
Addresses that no host may have are refused, and nothing changes. -/
def configureAt (now : U64) (ip : IpHeld R MB) (addrs4 : Array Cidr4 8#usize) (n4 : Usize)
    (addrs6 : Array Cidr6 8#usize) (n6 : Usize) (routing : given.Routing) :
    Result (Bool × IpHeld R MB) := do
  let s4 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4))
    addrs4 { «end» := if n4.val < 8 then n4 else 8#usize }
  let s6 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6))
    addrs6 { «end» := if n6.val < 8 then n6 else 8#usize }
  let valid ← Ip.addrs_valid (ipMem R MB) s4 s6
  if valid then
    let host ← Host.set_now (ipMem R MB) ip.host now
    let (redirect, host) ← Host.take_redirect4 (ipMem R MB) host now
    let host ← addEach4 s4.val { host with v4_len := 0#usize }
    let host ← install_routes host now routing
    let ip ← Ip.configured (ipMem R MB) { ip with host := host }
    let ip ← Ip.set_gateway4 (ipMem R MB) ip now routing.gateway4 redirect
    let ip ← Ip.configure6 (ipMem R MB) ip now s6 routing.gateway6
    ok (true, ip)
  else ok (false, ip)

/-- The two functions of a stack that hand IP a time and are given none. -/
structure Setters (lm : _root_.Link.Calls.LinkMemory) where
  setAnyIp : ∀ {R MB : Usize}, stackOn! lm R MB → Bool → Result (stackOn! lm R MB)
  configure : ∀ {R MB : Usize}, stackOn! lm R MB → Array Cidr4 8#usize → Usize → Array Cidr6 8#usize → Usize →
    given.Routing → Result (Bool × stackOn! lm R MB)

/-- Those of the stack that ships. -/
def shippedSetters (lm : _root_.Link.Calls.LinkMemory) : Setters lm where
  setAnyIp := Stack.set_any_ip lm.mem
  configure := Stack.configure lm.mem

/-- Each hands IP the stack's clock, `last_now`. -/
structure PassesClock (setters : Setters lm) : Prop where
  anyIp : ∀ {R MB : Usize} {before after : stackOn! lm R MB} {on : Bool}, setters.setAnyIp before on = ok after →
    Ip.set_any_ip (ipMem R MB) before.ip before.last_now on = ok after.ip
  configure : ∀ {R MB : Usize} {before after : stackOn! lm R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : given.Routing} {accepted : Bool},
    setters.configure before v4 n4 v6 n6 routing = ok (accepted, after) →
      configureAt before.last_now before.ip v4 n4 v6 n6 routing = ok (accepted, after.ip)

end StackAccept
