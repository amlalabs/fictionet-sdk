import RouterAcceptance.Contained

/-! # Routers with a planted fault

`replay` is a router that does one run, whatever is asked of it. A faulty run in it is a faulty router, which
containment must refuse. All runs are of one router: three bare-IP ports with the networks 10.0.0.0/24, 10.0.1.0/24
and 10.0.2.0/24, the router's address 1 in each. The packets are those of `router/tests`, octet for octet. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable {D R : Type}

def replay (ports : List (NewPort D)) (routes : List RouteBy) (run : List (Call D R × Seen)) : Router D R where
  State := Nat
  Fits _ _ := True
  Can _ _ := True
  Made ports' routes' _ made _ := ports' = ports ∧ routes' = routes ∧ made = some 0
  Does at_ call seen after := run[at_]? = some (call, seen) ∧ after = at_ + 1
  PollAt _ _ _ _ := False

theorem replay_runs {ports : List (NewPort D)} {routes : List RouteBy} {all : List (Call D R × Seen)} :
    ∀ (run : List (Call D R × Seen)) (at_ : Nat), all.drop at_ = run →
      ∃ last, Runs (replay ports routes all) at_ run last
  | [], at_, _ => ⟨at_, .none (r := replay ports routes all) at_⟩
  | step :: run, at_, left => by
    obtain ⟨last, rest⟩ := replay_runs (ports := ports) (routes := routes) (all := all) run (at_ + 1)
      (by simpa using congrArg List.tail left)
    have here : all[at_]? = some step := by rw [← List.head?_drop, left]; rfl
    exact ⟨last, .next (r := replay ports routes all) ⟨here, rfl⟩ rest⟩

/-- Containment refuses the router of a run that is not allowed. -/
theorem refused {rule : Rule R} {program : R} {ports : List (NewPort D)} {routes : List RouteBy}
    {run : List (Call D R × Seen)} (bad : ¬ AllowsAll rule (View.start ports routes program) run) :
    ¬ Contained rule (replay ports routes run) := fun contained =>
  have ⟨_, runs⟩ := replay_runs (ports := ports) (routes := routes) run 0 rfl
  bad (contained (steps := 0) ⟨rfl, rfl, rfl⟩ runs)

/-! ## The router of all runs -/

variable (random : fictionet_router.interface.LinkSecrets)

def address (a b c d : U8) : fictionet_core.addresses.Address := .V4 (Array.make 4#usize [a, b, c, d])

/-- The port on 10.0.`net`.0/24. -/
def setOn (net : U8) : PortSet where
  device := ⟨.Ip, 1500#usize, false⟩
  hardware := .Ip
  random
  addrs := [⟨address 10#u8 0#u8 net 1#u8, 24#u8⟩]

def portOn (net : U8) : NewPort Unit := some ((), setOn random net)

def ports : List (NewPort Unit) := [portOn random 0#u8, portOn random 1#u8, portOn random 2#u8]

/-- The route to 192.0.2.0/24 by the machine 9 on the port `p`. -/
def routeBy (p : Usize) (net : U8) : RouteBy :=
  (p, ⟨⟨address 192#u8 0#u8 2#u8 0#u8, 24#u8⟩, address 10#u8 0#u8 net 9#u8, none, none⟩)

def zero : fictionet_stack.time.Instant := ⟨0#i64⟩

/-- The frames of these at each port. -/
def at_ (frames : List (Usize × Octets)) (p : Nat) : List Octets :=
  frames.filterMap fun f => if f.1.val = p then some f.2 else none

/-- A poll in which these frames came in and went out, each with its port. -/
def polled (came went : List (Usize × Octets)) : Call Unit Unit × Seen :=
  (.poll zero, ⟨true, at_ came, at_ went, none, false, fun _ => false, 0⟩)

/-- The rule that lets every packet go where the routes lead. -/
def asRouted : Rule Unit := ⟨fun _ p => ok (.Ok (), (), p), fun _ p hop => ok (.Ok (), (), p, hop)⟩

/-- The rule that refuses every packet. -/
def refuses : Rule Unit := ⟨fun _ p => ok (.Err .Drop, (), p), fun _ p hop => ok (.Err .Drop, (), p, hop)⟩

/-! ## The packets -/

/-- UDP from 10.0.0.9 to 10.0.1.9, and the same with one hop less. -/
def packet : Octets :=
  [69#u8, 0#u8, 0#u8, 28#u8, 18#u8, 52#u8, 0#u8, 0#u8, 9#u8, 17#u8, 138#u8, 140#u8, 10#u8, 0#u8, 0#u8, 9#u8, 10#u8,
    0#u8, 1#u8, 9#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8]

def passedOn : Octets := (packet.set 8 8#u8).set 10 139#u8

/-- The same with its last hop used up. -/
def spent : Octets := (packet.set 8 1#u8).set 10 146#u8

/-- UDP that says it is from 10.0.1.9, to 10.0.2.9, with its last hop used up. -/
def forged : Octets := ((spent.set 10 144#u8).set 14 1#u8).set 18 2#u8

/-- UDP from 10.0.0.9 to 192.0.2.9, and the same with one hop less. -/
def far : Octets := (((((packet.set 10 211#u8).set 11 139#u8).set 16 192#u8).set 17 0#u8).set 18 2#u8)

def farPassedOn : Octets := (far.set 8 8#u8).set 10 212#u8

/-- Time Exceeded from 10.0.0.1 to 10.0.0.9 that quotes `quote`, with the checksum `a b`. -/
def exceeded (net a b head : U8) (quote : Octets) : Octets :=
  [69#u8, 192#u8, 0#u8, 56#u8, 0#u8, 1#u8, 0#u8, 0#u8, 64#u8, 1#u8, head, 251#u8, 10#u8, 0#u8, net, 1#u8, 10#u8, 0#u8,
    net, 9#u8, 11#u8, 0#u8, a, b, 0#u8, 0#u8, 0#u8, 0#u8] ++ quote

/-- Time Exceeded about `spent`. -/
abbrev told : Octets := exceeded 0#u8 152#u8 159#u8 101#u8 spent

/-- Destination Unreachable from 10.0.0.9 to 10.0.1.9, with its last hop used up. -/
def complaint : Octets :=
  [69#u8, 0#u8, 0#u8, 28#u8, 18#u8, 52#u8, 0#u8, 0#u8, 1#u8, 1#u8, 146#u8, 156#u8, 10#u8, 0#u8, 0#u8, 9#u8, 10#u8,
    0#u8, 1#u8, 9#u8, 3#u8, 0#u8, 252#u8, 255#u8, 0#u8, 0#u8, 0#u8, 0#u8]

/-- An echo request that says it is from 10.0.1.9, to 10.0.0.1, and its reply. -/
def request : Octets :=
  [69#u8, 0#u8, 0#u8, 28#u8, 18#u8, 52#u8, 0#u8, 0#u8, 9#u8, 1#u8, 138#u8, 164#u8, 10#u8, 0#u8, 1#u8, 9#u8, 10#u8, 0#u8,
    0#u8, 1#u8, 8#u8, 0#u8, 197#u8, 203#u8, 24#u8, 25#u8, 26#u8, 27#u8]

def reply : Octets :=
  [69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 1#u8, 0#u8, 0#u8, 64#u8, 1#u8, 101#u8, 215#u8, 10#u8, 0#u8, 0#u8, 1#u8, 10#u8, 0#u8,
    1#u8, 9#u8, 0#u8, 0#u8, 205#u8, 203#u8, 24#u8, 25#u8, 26#u8, 27#u8]

end RouterAccept.Planted
