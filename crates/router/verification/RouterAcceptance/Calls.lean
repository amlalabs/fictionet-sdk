import FictionetRouter

/-! # A router as its caller sees it

What a program does with a router (`Call`), and what the outside sees of each call (`Seen`): the frames each device
gave, the frames that went to each, and the packet the router's own `Net` got. `Router` is all the statements know of
a router, so that they can be asked of any. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterAccept

abbrev Octets := List U8
abbrev Instant := fictionet_stack.time.Instant
abbrev IpCidr := fictionet_core.addresses.Cidr

/-- What a port is made with: the facts of its device, the hardware address, randomness and addresses. -/
structure PortSet where
  device : fictionet_stack.device.DeviceCapabilities
  hardware : fictionet_net.address.HardwareAddress
  random : fictionet_router.interface.LinkSecrets
  addrs : List IpCidr

/-- A route with the number of the port it leaves by. -/
abbrev RouteBy := Usize × fictionet_net.iface.types.Route

variable (D R : Type)

/-- A port of a new router: its device with the rest, or not used. -/
abbrev NewPort := Option (D × PortSet)

/-- A call of a router whose devices are of type `D` and whose rule is of type `R`. -/
inductive Call where
  | setPort (port : Usize) (new : NewPort D)
  | setIpAddrs (port : Usize) (addrs : List IpCidr)
  | setRoutes (routes : List RouteBy)
  | setRule (rule : R)
  /-- The program changes the device of a port to `device`. -/
  | deviceMut (port : Usize) (device : D)
  | poll (now : Instant)
  /-- The router's `Net` asks for a packet. -/
  | receive (now : Instant)
  /-- The `Net` is done with the packet it got. -/
  | release
  /-- The `Net` asks for room as long as `packet`, and writes that there. -/
  | transmit (now : Instant) (packet : Octets)
  /-- The `Net` sends what it wrote last. -/
  | send
  | counts (port : Usize)
  /-- `Router::attach` asks for the addresses it gives the `Net`. The rest of it is two calls of the `Net`. -/
  | addresses

/-- What the outside sees of a call. -/
structure Seen where
  /-- Whether the router took the call: an error changes nothing. -/
  taken : Bool
  /-- The frames the device of each port gave. -/
  came : Nat → List Octets
  /-- The frames that went to the device of each port, each up to the length the router asked room for. -/
  went : Nat → List Octets
  /-- The packet the `Net` got. -/
  handed : Option Octets
  /-- Whether the `Net` got the room it asked for. -/
  room : Bool
  /-- Whether the device of each port took no frame when the router had one. -/
  refused : Nat → Bool
  /-- The steps the call took: function calls, rounds of loops, and calls of the rule and the devices. -/
  steps : Nat

/-- A router: its states; how one is made, or refused; what each call does; and when it asks to be polled. The
last number of `Made` and `PollAt` is the steps taken. What never returns, or panics, has no answer. -/
structure Router where
  State : Type
  /-- The program's containers can hold these ports and routes. -/
  Fits : List (NewPort D) → List RouteBy → Prop
  /-- They can hold what the call takes. -/
  Can : State → Call D R → Prop
  Made : List (NewPort D) → List RouteBy → R → Option State → Nat → Prop
  Does : State → Call D R → Seen → State → Prop
  PollAt : State → Instant → Option Instant → Nat → Prop

variable {D R}

/-- The calls of a program, one after the other, with what was seen of each. -/
inductive Runs (r : Router D R) : r.State → List (Call D R × Seen) → r.State → Prop where
  | none (s : r.State) : Runs r s [] s
  | next {s mid after : r.State} {call : Call D R} {seen : Seen} {rest : List (Call D R × Seen)}
      (does : r.Does s call seen mid) (runs : Runs r mid rest after) : Runs r s ((call, seen) :: rest) after

end RouterAccept
