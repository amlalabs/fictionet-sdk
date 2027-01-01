import RouterAcceptance.Answers
import FictionetRouterCounted

/-! # The router of `router/`

The translated public calls as a `Router`, for every device, every rule and every container. The steps are those of
the counted twins, which `cargo xtask counted` writes from the translation. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface

set_option autoImplicit false

namespace RouterAccept

/-- What a container a router takes does, an array or a `Vec`: it lends its items, and keeps those put in their place.
No program can write another. -/
structure Keeps {C T : Type} (room : room.Room C T) (items : C → List T) : Prop where
  all : ∀ c, ∃ s, room.all c = ok s ∧ s.val = items c
  change : ∀ c, ∃ s back, room.all_mut c = ok (s, back) ∧ s.val = items c ∧
    ∀ s' : Slice T, s'.length = s.length → items (back s') = s'.val

/-! ## A device that writes down what passes it -/

structure Recorded (D : Type) where
  device : D
  came : List Octets
  went : List Octets
  /-- The room lent, as the router filled it. -/
  filled : Octets
  /-- How often it did not lend the room asked for. -/
  refusals : Nat

variable {D R : Type}

/-- A device before anything passed it. -/
def Recorded.new (device : D) : Recorded D := ⟨device, [], [], [], 0⟩

def recording (driver : fictionet_stack.device.Device D) : fictionet_stack.device.Device (Recorded D) where
  capabilities r := driver.capabilities r.device
  receive r now := do
    let (frame, device) ← driver.receive r.device now
    ok (frame, { r with device, came := r.came ++ frame.toList.map (·.val) })
  release r := do
    let device ← driver.release r.device
    ok { r with device }
  transmit r now len := do
    let (lent, back) ← driver.transmit r.device now len
    ok (lent, fun filled =>
      { r with
        device := back filled
        filled := (filled.map (·.val.take len.val)).getD []
        refusals := r.refusals + if lent.any (len.val ≤ ·.length) then 0 else 1 })
  send r := do
    let device ← driver.send r.device
    ok { r with device, went := r.went ++ [r.filled], filled := [] }

/-- What passed the device of the port `p`. -/
def recordAt (ports : List (Port (Recorded D))) (p : Nat) : List Octets × List Octets :=
  match ports[p]? with
  | some ⟨some used⟩ => (used.device.came, used.device.went)
  | _ => ([], [])

/-- How often the device of the port `p` did not lend the room asked for. -/
def refusalsAt (ports : List (Port (Recorded D))) (p : Nat) : Nat :=
  match ports[p]? with
  | some ⟨some used⟩ => used.device.refusals
  | _ => 0

/-! ## The calls -/

abbrev Answer (T : Type) := core.result.Result T fictionet_router.Error

/-- A length a program can have. -/
def CanBe (n : Nat) : Prop := n ≤ Usize.max

variable (driver : fictionet_stack.device.Device D)

/-- The answer of `Port::new` for these settings, with its steps, or the port that is not used. -/
inductive PortMade : NewPort D → Option (Port (Recorded D)) → Nat → Prop where
  | unused : PortMade none (some ⟨none⟩) 0
  | used {device : D} {set : PortSet} {addrs : Slice IpCidr} {result : Answer (Port (Recorded D))} {steps : Nat}
      (facts : driver.capabilities device = ok set.device) (same : addrs.val = set.addrs)
      (new : (Counted.interface.Port.new (recording driver) (.new device) set.hardware set.random addrs).run =
        ok (result, steps)) :
      PortMade (some (device, set)) (match result with | .Ok port => some port | .Err _ => none) steps

/-- The answers for all of them, with all steps. -/
inductive PortsMade : List (NewPort D) → Option (List (Port (Recorded D))) → Nat → Prop where
  | none : PortsMade [] (some []) 0
  | next {new : NewPort D} {others : List (NewPort D)} {port : Option (Port (Recorded D))}
      {ports : Option (List (Port (Recorded D)))} {first rest : Nat} (one : PortMade driver new port first)
      (more : PortsMade others ports rest) :
      PortsMade (new :: others) (port.bind fun p => ports.map (p :: ·)) (first + rest)

variable {Ports Routes Slots : Type} {MTU : Usize} (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D))) (routesIn : Routes → List RouteBy) (slots : Slots)
  (rule : rules.Rule R)

/-- What a program puts together with `Router::builder` and any calls of `routes` and `rule` the types let it make.
Before them there are no routes, and the rule is `()`. The last number is the most steps one of these calls took. -/
inductive Put {Ports Slots : Type} (ports : Ports) (slots : Slots) : {Routes R : Type} →
    Routes → R → router.builder.Builder Ports Routes Slots R → Nat → Prop where
  | builder {put : router.builder.Builder Ports (Std.Array RouteBy 0#usize) Slots Unit} {steps : Nat}
      (called : (Counted.router.builder.RouterPortsArrayPairUsizeRoute0SlotsTuple.builder ports slots).run =
        ok (put, steps)) :
      Put ports slots (Std.Array.empty RouteBy) () put steps
  | routes {Routes R : Type} {listed : Routes} {program : R}
      {before : router.builder.Builder Ports (Std.Array RouteBy 0#usize) Slots R}
      {put : router.builder.Builder Ports Routes Slots R} {steps more : Nat}
      (first : Put ports slots (Std.Array.empty RouteBy) program before steps)
      (called : (Counted.router.builder.BuilderPortsArrayPairUsizeRoute0SlotsR.routes before listed).run =
        ok (put, more)) :
      Put ports slots listed program put (max steps more)
  | rule {Routes R : Type} {listed : Routes} {program : R} (rule : rules.Rule R)
      {before : router.builder.Builder Ports Routes Slots Unit}
      {put : router.builder.Builder Ports Routes Slots R} {steps more : Nat}
      (first : Put ports slots listed () before steps)
      (called : (Counted.router.builder.BuilderPortsRoutesSlotsTuple.rule rule before program).run = ok (put, more)) :
      Put ports slots listed program put (max steps more)

/-- `Router::builder`, the calls on it and `build`, once the program has its ports. -/
inductive MadeSo (ports : List (NewPort D)) (routes : List RouteBy) (program : R) :
    Option (router.Router Ports Routes Slots R) → Nat → Prop where
  | noPort {steps : Nat} (refused : PortsMade driver ports none steps) : MadeSo ports routes program none steps
  | new {held : Ports} {listed : Routes} {put : router.builder.Builder Ports Routes Slots R}
      {result : Answer (router.Router Ports Routes Slots R)} {steps asked more : Nat}
      (made : PortsMade driver ports (some (portsIn held)) steps) (same : routesIn listed = routes)
      (set : Put held slots listed program put asked)
      (called : (Counted.router.builder.Builder.build portRoom routeRoom slotRoom rule (recording driver) put).run =
        ok (result, more)) :
      MadeSo ports routes program (match result with | .Ok router => some router | .Err _ => none)
        (steps + asked + more)

/-- Whether the call was taken. -/
def wasTaken {T : Type} : Answer T → Bool
  | .Ok _ => true
  | .Err _ => false

/-- A call that no frame passes. -/
def Seen.of (taken : Bool) (steps : Nat) : Seen := ⟨taken, fun _ => [], fun _ => [], none, false, fun _ => false, steps⟩

/-- The call has this answer whatever the devices' own calls do: it makes none of them, so no frame passes. -/
def Alone {T : Type} (call : fictionet_stack.device.Device (Recorded D) → Counted.C T) (answer : T) (steps : Nat) :
    Prop := ∀ any, (call any).run = ok (answer, steps)

/-- Each public call, as a program makes it. -/
inductive DoesSo (s : router.Router Ports Routes Slots R) :
    Call D R → Seen → router.Router Ports Routes Slots R → Prop where
  /-- A port that cannot be made never reaches the router. -/
  | noPort {p : Usize} {new : NewPort D} {steps : Nat} (refused : PortMade driver new none steps) :
      DoesSo s (.setPort p new) (.of false steps) s
  | setPort {p : Usize} {new : NewPort D} {port : Port (Recorded D)} {steps more : Nat}
      {result : Answer Unit} {after : router.Router Ports Routes Slots R}
      (made : PortMade driver new (some port) steps)
      (called : Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port)
        (result, after) more) :
      DoesSo s (.setPort p new) (.of (wasTaken result) (steps + more)) after
  | setIpAddrs {p : Usize} {addrs : Slice IpCidr} {steps : Nat} {result : Answer Unit}
      {after : router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs)
        (result, after) steps) : DoesSo s (.setIpAddrs p addrs.val) (.of (wasTaken result) steps) after
  | setRoutes {listed : Routes} {steps : Nat} {result : Answer Unit} {after : router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed)
        (result, after) steps) : DoesSo s (.setRoutes (routesIn listed)) (.of (wasTaken result) steps) after
  | setRule {program : R} {steps : Nat} {after : router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps) :
      DoesSo s (.setRule program) (.of true steps) after
  /-- The program sees only its own device, not what is written down of it. -/
  | deviceMut {p : Usize} {device : D} {steps : Nat} {lent : Option (Recorded D)}
      {back : Option (Recorded D) → router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · s p) (lent, back) steps) :
      DoesSo s (.deviceMut p device) (.of lent.isSome steps) (back (lent.map ({ · with device })))
  | poll {now : Instant} {steps : Nat} {after : router.Router Ports Routes Slots R} {came went : Nat → List Octets}
      (called : (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
        ok (after, steps))
      (passed : ∀ p, recordAt (portsIn after.table.ports) p =
        ((recordAt (portsIn s.table.ports) p).1 ++ came p, (recordAt (portsIn s.table.ports) p).2 ++ went p)) :
      DoesSo s (.poll now) ⟨true, came, went, none, false,
        fun p => refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p, steps⟩ after
  | receive {now : Instant} {steps : Nat} {packet : Option (Slice U8)} {after : router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom
        rule · s now) (packet, after) steps) :
      DoesSo s (.receive now) { Seen.of true steps with handed := packet.map (·.val) } after
  | release {steps : Nat} {after : router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release portRoom routeRoom slotRoom
        rule · s) after steps) : DoesSo s .release (.of true steps) after
  | noRoom {now : Instant} {packet : Slice U8} {steps : Nat}
      {back : Option (Slice U8) → router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom
        rule · s now packet.len) (none, back) steps) :
      DoesSo s (.transmit now packet.val) (.of true steps) (back none)
  | transmit {now : Instant} {packet lent : Slice U8} {steps : Nat}
      {back : Option (Slice U8) → router.Router Ports Routes Slots R} (long : lent.len = packet.len)
      (called : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom
        rule · s now packet.len) (some lent, back) steps) :
      DoesSo s (.transmit now packet.val) { Seen.of true steps with room := true } (back (some packet))
  | send {steps : Nat} {after : router.Router Ports Routes Slots R}
      (called : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom
        rule · s) after steps) : DoesSo s .send (.of true steps) after
  | counts {p : Usize} {steps : Nat} {result : Option Counts}
      (called : Alone (Counted.router.Router.counts portRoom routeRoom slotRoom rule · s p) result steps) :
      DoesSo s (.counts p) (.of result.isSome steps) s
  | addresses {steps : Nat} {result : Answer host.List}
      (called : Alone (Counted.host.Router.addresses portRoom routeRoom slotRoom rule · s) result steps) :
      DoesSo s .addresses (.of (wasTaken result) steps) s

/-- The addresses of the port, if it is used, are a list a program can have. -/
def PortCan : NewPort D → Prop
  | some (device, set) => driver.capabilities device = ok set.device ∧ CanBe set.addrs.length
  | none => True

/-- The router of `router/` with these containers, rule and devices. -/
def native : Router D R where
  State := router.Router Ports Routes Slots R
  Fits ports routes := (∀ made : List (Port (Recorded D)), made.length = ports.length → ∃ held, portsIn held = made) ∧
    (∃ listed, routesIn listed = routes) ∧ ∀ port ∈ ports, PortCan driver port
  Can _ call := match call with
    | .setPort _ new => PortCan driver new
    | .setIpAddrs _ addrs => CanBe addrs.length
    | .setRoutes routes => ∃ listed, routesIn listed = routes
    | .transmit _ packet => CanBe packet.length
    | _ => True
  Made := MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
  Does := DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule
  PollAt s now answer steps := Alone (Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · s now)
    answer steps

/-! ## The bounds of `Answers` -/

/-- The most steps of a call of a router with `slots` slots of `mtu` octets. A poll reads at most `slots` frames of each
port. For each it goes a fixed number of times through the routes, the ports and the octets, and once through the packets
that wait, for each of which it asks its port's link; the link's own lists are of a fixed length. A packet may go in
fragments of eight octets. A header's options are read again from their start at each of them, several times for a packet,
and the ports are asked again for each address of a source route. The steps counted in the native code, in the worst
cases found, are less than a third of this. -/
def stepsOf (slots mtu : Nat) (n : Sizes) : Nat :=
  (n.ports + 1) * (slots + 1) * (1024 * slots + 4096 * n.ports + 128 * (n.routes + mtu + n.length) + 131072)

/-- The most steps of making a router or replacing its routes: `stepsOf`, and sorting the routes in place. The sort merges
runs of 1, 2, 4 and so on, and each of these passes goes through the routes once for every halving of a run. Counted for
every size from 3 to 1,024 routes, the worst list takes between 0.42 and 0.65 of what is allowed for the sort: the cost
grows by the same law, and a tighter bound would only make the proof longer. -/
def routeStepsOf (slots mtu : Nat) (n : Sizes) : Nat :=
  stepsOf slots mtu n + n.routes * (Nat.log 2 n.routes + 1) * (Nat.log 2 n.routes + 18)

/-- The most polls until the router rests. One that leaves something to do at once has dropped a packet that waited and
told its sender, and fewer packets wait than there are slots. -/
def roundsOf (slots : Nat) : Nat := slots + 1

/-- What a rule may ask of a packet is answered, for every packet, in steps bounded by its length. -/
structure PacketAnswers (steps : Nat → Nat) : Prop where
  source : ∀ p, ∃ a n, (Counted.view.Packet.source p).run = ok (a, n) ∧ n ≤ steps p.octets.length
  destination : ∀ p, ∃ a n, (Counted.view.Packet.destination p).run = ok (a, n) ∧ n ≤ steps p.octets.length
  protocol : ∀ p, ∃ a n, (Counted.view.Packet.protocol p).run = ok (a, n) ∧ n ≤ steps p.octets.length
  flow : ∀ p, ∃ a n, (Counted.view.Packet.flow p).run = ok (a, n) ∧ n ≤ steps p.octets.length
  setFlow : ∀ p flow, ∃ a n, (Counted.view.Packet.set_flow p flow).run = ok (a, n) ∧ n ≤ steps p.octets.length

end RouterAccept
