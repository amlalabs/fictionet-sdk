import RouterAcceptance.Calls

/-! # No crash and no hang

`Answers r steps routeSteps rounds`: every call of the router `r` returns, in every state its public calls lead to,
after at most `steps sizes` steps (or `routeSteps sizes` when making a router or replacing its routes) when nothing
that goes into it is larger than `sizes`; and with nothing coming in, the router no longer asks to be polled at once
after `rounds` polls.

A caller has to do nothing for this but give a rule and devices whose own calls return. The rule may answer
differently each time. The steps count its calls too, also those about the router's own messages. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterAccept

variable {D R : Type}

/-- Every question to the rule is answered. -/
structure Replying (rule : rules.Rule R) : Prop where
  received : ∀ program packet, ∃ answer, rule.received program packet = ok answer
  routed : ∀ program packet hop, ∃ answer, rule.routed program packet hop = ok answer

/-- Every call of the device returns. -/
structure Working (driver : fictionet_stack.device.Device D) : Prop where
  capabilities : ∀ device, ∃ answer, driver.capabilities device = ok answer
  receive : ∀ device now, ∃ answer, driver.receive device now = ok answer
  release : ∀ device, ∃ after, driver.release device = ok after
  transmit : ∀ device now len, ∃ answer, driver.transmit device now len = ok answer
  send : ∀ device, ∃ after, driver.send device = ok after

/-- The most of what a program gives a router. -/
structure Sizes where
  ports : Nat
  routes : Nat
  /-- Octets of a packet or a frame, or addresses of a port. -/
  length : Nat

/-- How many addresses the port has. -/
def addressesOf : NewPort D → Nat
  | some (_, set) => set.addrs.length
  | none => 0

/-- No list that goes into the call is longer. -/
def Call.Small (n : Sizes) : Call D R → Prop
  | .setPort _ new => addressesOf new ≤ n.length
  | .setIpAddrs _ addrs => addrs.length ≤ n.length
  | .setRoutes routes => routes.length ≤ n.routes
  | .transmit _ packet => packet.length ≤ n.length
  | _ => True

/-- No list a new router takes is longer. -/
def Small (n : Sizes) (ports : List (NewPort D)) (routes : List RouteBy) : Prop :=
  ports.length ≤ n.ports ∧ routes.length ≤ n.routes ∧ ∀ port ∈ ports, addressesOf port ≤ n.length

/-- Nothing in the run is longer: no list a call takes and no frame that comes in. -/
def Within (n : Sizes) (run : List (Call D R × Seen)) : Prop :=
  ∀ step ∈ run, step.1.Small n ∧ ∀ p, ∀ f ∈ step.2.came p, f.length ≤ n.length

/-- A poll at `now`, with nothing coming in. -/
def Quiet (now : Instant) (step : Call D R × Seen) : Prop := step.1 = .poll now ∧ ∀ p, step.2.came p = []

/-- Whether the call replaces the router's routes. -/
def Call.setsRoutes : Call D R → Bool
  | .setRoutes _ => true
  | _ => false

/-- **No crash and no hang.** A bound holds for every answer a call may have, not only for one. `steps` bounds every
call that leaves the routes as they are, and `poll_at`; `routeSteps` bounds making a router and `set_routes`. -/
structure Answers (r : Router D R) (steps routeSteps : Sizes → Nat) (rounds : Nat) : Prop where
  /-- Making a router returns: with one, or with an error. -/
  makes : ∀ {ports routes}, r.Fits ports routes → ∀ program,
    (∃ made taken, r.Made ports routes program made taken) ∧
      ∀ made taken n, r.Made ports routes program made taken → Small n ports routes → taken ≤ routeSteps n
  /-- So does every call of a router. -/
  returns : ∀ {ports routes program made taken run s}, r.Made ports routes program (some made) taken →
    Runs r made run s → ∀ call, r.Can s call → (∃ seen after, r.Does s call seen after) ∧
      ∀ seen after n, r.Does s call seen after → Small n ports routes → Within n run → Within n [(call, seen)] →
        seen.steps ≤ if call.setsRoutes then routeSteps n else steps n
  /-- So does the question when to poll. -/
  asked : ∀ {ports routes program made taken run s}, r.Made ports routes program (some made) taken →
    Runs r made run s → ∀ now, (∃ at_ took, r.PollAt s now at_ took) ∧
      ∀ at_ took n, r.PollAt s now at_ took → Small n ports routes → Within n run → took ≤ steps n
  /-- After `rounds` quiet polls the answer is later than now, or never. -/
  settles : ∀ {ports routes program made taken run s now last at_ took quiet},
    r.Made ports routes program (some made) taken → Runs r made run s →
    quiet.length = rounds → (∀ step ∈ quiet, Quiet now step) → Runs r s quiet last →
    r.PollAt last now at_ took → ∀ time ∈ at_, now.micros.val < time.micros.val

end RouterAccept
