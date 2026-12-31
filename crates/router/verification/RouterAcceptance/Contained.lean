import RouterAcceptance.Flows
import RouterAcceptance.Frames
import Link.Spec.NdHost

/-! # Containment

`Contained rule r`: whatever is done with the router `r`, and whatever comes in, all that it sends is allowed. `Move`
says what a router may do inside a call, one packet at a time:

* a frame that came in is read once, and a packet in it is taken over;
* the router's rule sees each packet once before its hop is looked up and once after. It may refuse the packet, change
  its flow (`Rewrites`), and after the lookup its hop, and nothing else;
* a packet waits for the hop the rule left it, with one hop less if it is on its way to another machine;
* it leaves by the port of that hop to its next hop, once, only while the addresses and routes in force still give the
  hop that was found for it. Or it goes to the router's `Net`, when the hop is the router itself;
* the router writes one error in the place of a packet that came in, one Redirect beside it, or an echo reply in its
  place, and the rule sees these as it sees the packet. Errors and Redirects go only when `MayTell` allows it;
* a packet waits for one lookup of its next hop at most: one that is not over, or a new one. In a lookup the link of the
  port asks at most three times (RFC 4861 section 7.2.2), and at most once a second for each address (RFC 1122 section
  2.3.2.1). After a packet went to a hop it asks at most three times more, to see that the neighbor still answers (RFC
  4861 section 7.3.3). It tests each new address of the port once, and answers each question once;
* no wait goes on for ever. After each poll, a packet that waits for a port came less than a second ago, or its next hop
  was asked for less than a second ago (or less than three seconds ago while an IPv6 port has no usable IPv6 source
  address and is actively probing a tentative address), or the port's device takes no frame (`Kept.InTime`).

A new rule finds no packet: all that waited is gone. So is all that came in at a port, or was to leave by it, when the
port is replaced. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept

variable {D R : Type}

/-! ## What a call changes before anything else happens -/

/-- The clock never goes back. -/
def View.at (v : View R) (now : Instant) : View R := if v.now.micros.val < now.micros.val then { v with now } else v

def isPort (p : Usize) : Origin → Bool
  | .Port q => q = p
  | .Host => false

/-- `k` came in at the port `p`, or is to leave by it. -/
def Kept.isOf (k : Kept) (p : Usize) : Bool :=
  isPort p k.source || match k.stage with
    | .goes _ _ (.Port q _) | .waits _ _ (.Port q _) _ _ => q = p
    | _ => false

/-- The port `p` is not used, and nothing of it is left: what came in there or was to leave there, and what its link
knew. -/
def View.without (v : View R) (p : Usize) : View R :=
  { v with
    ports := v.ports.set p.val none
    held := v.held.filter (!·.isOf p)
    heard := v.heard.filter (·.1 ≠ p.val)
    owed := v.owed.filter (·.1 ≠ p.val)
    lookups := v.lookups.filter (·.hop.1 ≠ p.val)
    wanted := v.wanted.filter (·.1 ≠ p.val)
    asked := v.asked.filter (·.1 ≠ p.val)
    untested := v.untested.filter (·.1 ≠ p.val)
    tested := v.tested.filter (·.1 ≠ p.val)
    failed := v.failed.filter (·.1 ≠ p.val)
    told := v.told.filter (!isPort p ·.1) }

/-- The port `p` is set so, and its link has to test the addresses that are new there. -/
def View.set (v : View R) (p : Usize) (set : Option PortSet) : View R :=
  let after := { v with ports := v.ports.set p.val set }
  { after with
    untested := v.untested.filter (fun x => x.1 != p.val || (after.own p.val).contains x.2) ++
      ((after.own p.val).filter (· ∉ v.own p.val)).map (p.val, ·)
    tested := v.tested.filter (fun x => x.1 != p.val || (after.own p.val).contains x.2.1)
    failed := v.failed.filter (fun x => x.1 != p.val || (after.own p.val).contains x.2) }

/-- What the call changes for the caller, by what was seen of it. -/
def View.begin (v : View R) (seen : Seen) : Call D R → View R
  | .setPort p new => (v.without p).set p (new.map (·.2))
  | .setIpAddrs p addrs => v.set p ((v.ports[p.val]?).join.map ({ · with addrs }))
  | .setRoutes routes => { v with routes }
  | .setRule rule => { v with rule, held := [] }
  | .poll now => { v.at now with coming := seen.came, written := none }
  | .receive now => v.at now
  | .transmit now packet =>
      { v.at now with written := if seen.room then some (packet, (v.at now).now) else none }
  | .send => { v with
      held := v.held ++ (v.written.bind fun w => (packetOf w.1).map (⟨.Host, false, w.2, ·, .came, False⟩)).toList,
      written := none }
  | .deviceMut .. | .release | .counts _ | .addresses => v

/-! ## What the router may do then -/

/-- What goes out: a frame by a port, or a packet to the `Net`. -/
inductive Sent where
  | frame (port : Nat) (octets : Octets)
  | handed (octets : Octets)

/-- A packet that waits for the hop `a` may wait for a lookup of it. These are the lookups then. -/
inductive View.Looks (v : View R) (a : Nat × Octets) : List Lookup → Prop where
  /-- One is not over. -/
  | joins {l : Lookup} (runs : l ∈ v.lookups) (same : l.hop = a) (goesOn : 0 < l.left ∨ v.ms < l.last + 1000) :
      View.Looks v a v.lookups
  /-- One begins, for packets that waited for no other. -/
  | begins (none : ∀ l ∈ v.lookups, l.hop ≠ a) (first : ∀ k ∈ v.held, ¬ k.Asked a) :
      View.Looks v a (v.lookups ++ [⟨a, v.ms, 3⟩])

/-- A packet went to the hop `a`: a lookup of it is over, and three questions are left to see that it still answers. -/
def View.went (v : View R) (a : Nat × Octets) : View R :=
  { v with
    lookups := v.lookups.filter (·.hop ≠ a)
    wanted := v.wanted.filter (· ≠ a) ++ List.replicate 3 a }

/-- The link may ask for `a`: a question is left. This is the view then. -/
inductive View.MayAsk (v : View R) (a : Nat × Octets) : View R → Prop where
  | first {before others : List Lookup} {last left : Nat} (runs : v.lookups = before ++ ⟨a, last, left + 1⟩ :: others) :
      View.MayAsk v a { v with lookups := before ++ ⟨a, v.ms, left⟩ :: others }
  | again {before others : List (Nat × Octets)} (wanted : v.wanted = before ++ a :: others) :
      View.MayAsk v a { v with wanted := before ++ others }

/-- A message `octets` the router wrote about `k` at `now`. -/
def Kept.message (k : Kept) (now : Instant) (octets : Octets) : Kept := ⟨k.source, true, now, octets, .came, False⟩

/-- `p` is `k` as the rule sees it. -/
structure Shown (k : Kept) (p : view.Packet) : Prop where
  octets : p.octets.val = k.octets
  origin : p.origin = k.source
  time : p.time = k.time
  changed : p.changed = none

/-- `k` with the octets the rule left it. When these are others, it stays without errors if it was so before. -/
abbrev View.became (v : View R) (k : Kept) (octets : Octets) (stage : Stage) : Kept :=
  { k with octets, stage, silent := k.silent ∨ (octets ≠ k.octets ∧ ¬ v.MayReport k.octets) }

/-- What is left of a packet that the rule refused: a rejected one stays for the error about it, if it may cause one. -/
def Kept.refused (k : Kept) : Refusal → List Kept
  | .Drop => []
  | .Reject => [{ k with stage := .rejected }]

variable (rule : Rule R)

/-- One thing a router may do with one packet it holds, `k`: what goes out, what is in its place then, and what else
changes. -/
inductive Step (v : View R) (k : Kept) : List Sent → List Kept → View R → Prop where
  | received {p shown : view.Packet} {next : R} {octets : Octets} (stage : k.stage = .came) (shows : Shown k p)
      (answer : rule.received v.rule p = ok (.Ok (), next, shown)) (written : Rewrites k.octets shown.changed octets) :
      Step v k [] [v.became k octets .seen] { v with rule := next }
  | routed {p shown : view.Packet} {next : R} {octets stop : Octets} {found hop : Hop} (stage : k.stage = .seen)
      (shows : Shown k p) (goes : v.Next k stop) (way : v.Way k.source k.made stop found)
      (answer : rule.routed v.rule p found = ok (.Ok (), next, shown, hop))
      (written : Rewrites k.octets shown.changed octets) :
      Step v k [] [v.became k octets (.goes stop found hop)] { v with rule := next }
  | notReceived {p shown : view.Packet} {next : R} {why : Refusal} (stage : k.stage = .came) (shows : Shown k p)
      (answer : rule.received v.rule p = ok (.Err why, next, shown)) :
      Step v k [] (k.refused why) { v with rule := next }
  | notRouted {p shown : view.Packet} {next : R} {why : Refusal} {stop : Octets} {found hop : Hop}
      (stage : k.stage = .seen) (shows : Shown k p) (goes : v.Next k stop) (way : v.Way k.source k.made stop found)
      (answer : rule.routed v.rule p found = ok (.Err why, next, shown, hop)) :
      Step v k [] (k.refused why) { v with rule := next }
  /-- No Rust program reaches `cantReceive` or `cantRoute`: `Packet::set_flow` checks `flows::may_say` before
  recording a flow change, and a program cannot construct or clone a `Packet`. They are present only because the
  Lean theorem quantifies over every `rule : Rule R` Lean can state. -/
  | cantReceive {p shown : view.Packet} {next : R} (stage : k.stage = .came) (shows : Shown k p)
      (answer : rule.received v.rule p = ok (.Ok (), next, shown))
      (unwritable : ¬ CanRewrite k.octets shown.changed) :
      Step v k [] [] { v with rule := next }
  | cantRoute {p shown : view.Packet} {next : R} {stop : Octets} {found hop : Hop} (stage : k.stage = .seen)
      (shows : Shown k p) (goes : v.Next k stop) (way : v.Way k.source k.made stop found)
      (answer : rule.routed v.rule p found = ok (.Ok (), next, shown, hop))
      (unwritable : ¬ CanRewrite k.octets shown.changed) :
      Step v k [] [] { v with rule := next }
  | drops : Step v k [] [] v
  | tells {out : Octets} (may : v.MayTell k) (error : v.TellsError k out) :
      Step v k [] [k.message v.now out] { v with told := v.told ++ [(k.source, v.ms)], numbered := v.numbered + 1 }
  | replies {out stop : Octets} {found : Hop} (first : k.made = false) (stage : k.stage = .goes stop found .Host)
      (reply : v.Replies k out) : Step v k [] [k.message v.now out] { v with numbered := v.numbered + 1 }
  /-- It waits for its hop. A Redirect about it, as it was, may go too. -/
  | waits {octets stop : Octets} {found hop : Hop} {redirect : Option Octets} (stage : k.stage = .goes stop found hop)
      (leaves : v.Leaves k hop octets)
      (better : ∀ out ∈ redirect, v.MayTell k ∧ v.TellsRedirect k hop out) :
      Step v k [] ({ k with octets, stage := .waits stop found hop 0 false } :: redirect.toList.map (k.message v.now))
        { v with
          told := v.told ++ redirect.toList.map fun _ => (k.source, v.ms)
          numbered := v.numbered + redirect.toList.length }
  /-- Its next hop is looked up. -/
  | looks {stop : Octets} {found hop : Hop} {gone : Nat} {a : Nat × Octets} {lookups : List Lookup}
      (stage : k.stage = .waits stop found hop gone false) (next : a ∈ neighbor hop) (look : v.Looks a lookups) :
      Step v k [] [{ k with stage := .waits stop found hop gone true }] { v with lookups }
  | sends {p : Usize} {ip : fictionet_core.addresses.Address} {set : PortSet} {mtu : Usize} {stop out f : Octets}
      {found : Hop} {gone : Nat} {asked : Bool} {left : Option Nat}
      (stage : k.stage = .waits stop found (.Port p ip) gone asked)
      (still : v.Way k.source k.made stop found) (port : v.At p.val set) (link : set.device.ip_mtu = ok mtu)
      (piece : Piece k.octets gone mtu.val out left) (frame : v.Frames p.val (octetsOf ip) out f) :
      Step v k [.frame p.val f] (left.toList.map fun gone => { k with stage := .waits stop found (.Port p ip) gone asked })
        (v.went (p.val, octetsOf ip))
  /-- The `Net` gets the packet, once. -/
  | hands {stop : Octets} {found : Hop} {asked : Bool} (stage : k.stage = .waits stop found .Host 0 asked)
      (still : v.Way k.source k.made stop found) : Step v k [.handed k.octets] [] v

/-- One thing a router may do, with what goes out. -/
inductive Move : View R → List Sent → View R → Prop where
  /-- It reads the next frame of a port, which may carry a packet. -/
  | reads {v : View R} {port : Usize} {f : Octets} {more : List Octets} {set : PortSet} {packet : Option Octets}
      (next : v.coming port.val = f :: more) (at_ : v.At port.val set) (carries : ∀ p ∈ packet, v.Carries set f p) :
      Move v [] { v with
        coming := Function.update v.coming port.val more
        heard := v.heard ++ [(port.val, f)]
        owed := v.owed ++ [(port.val, f)]
        failed := v.failed ++
          match set.device.medium with
          | .Ethernet =>
            ((v.own port.val).filter fun a => v.underTest port.val a && v.conflicts port.val f a).map (port.val, ·)
          | .Ip => []
        held := v.held ++ packet.toList.map fun p => ⟨.Port port, false, v.now, p, .came, False⟩ }
  | packet {v after : View R} {before others new : List Kept} {k : Kept} {out : List Sent}
      (held : v.held = before ++ k :: others) (step : Step rule v k out new after) :
      Move v out { after with held := before ++ new ++ others }
  | asks {v after : View R} {p : Nat} {me a f : Octets} (link : v.Station p me) (may : v.MayAsk (p, a) after)
      (spaced : ∀ times : List Nat, (times.map (p, a, ·)).Sublist (v.asked ++ [(p, a, v.ms)]) →
        Link.Arp.RequestSpacing times)
      (question : v.Question p me a f) : Move v [.frame p f] { after with asked := v.asked ++ [(p, a, v.ms)] }
  /-- A lookup ends when no packet waits for it. -/
  | ends {v : View R} {before others : List Lookup} {l : Lookup} (runs : v.lookups = before ++ l :: others)
      (alone : ∀ k ∈ v.held, ¬ k.Asked l.hop) : Move v [] { v with lookups := before ++ others }
  | tests {v : View R} {p : Nat} {me a f : Octets} {before others : List (Nat × Octets)} (link : v.Station p me)
      (untested : v.untested = before ++ (p, a) :: others) (test : v.Test p me a f) :
      Move v [.frame p f] { v with untested := before ++ others, tested := v.tested ++ [(p, a, v.ms, probeNonce f)] }
  | answers {v : View R} {p : Nat} {me q f : Octets} {before others : List (Nat × Octets)} (link : v.Station p me)
      (owed : v.owed = before ++ (p, q) :: others) (answer : v.Answer p me q f) :
      Move v [.frame p f] { v with owed := before ++ others }

/-- Any number of these, with all that goes out, in order. -/
inductive Moves : View R → List Sent → View R → Prop where
  | none (v : View R) : Moves v [] v
  | next {v mid after : View R} {out more : List Sent} (move : Move rule v out mid) (rest : Moves mid more after) :
      Moves v (out ++ more) after

/-- The frames of these that go out by the port `p`. -/
def framesBy (p : Nat) (sent : List Sent) : List Octets :=
  sent.filterMap fun
    | .frame q f => if q = p then some f else none
    | .handed _ => none

/-- The packets of these that go to the `Net`. -/
def handedOver (sent : List Sent) : List Octets :=
  sent.filterMap fun
    | .frame .. => none
    | .handed p => some p

/-- Port `p` has no usable IPv6 address to send a Neighbor Solicitation from yet, while at least one IPv6 address set
on it has a recorded Duplicate Address Detection probe sent less than a second ago (`v.probed`) and every other IPv6
address set on it either failed Duplicate Address Detection or is also actively probed. An unprobed address never
counts here. -/
def View.NoSourceNow6 (v : View R) (p : Nat) : Prop :=
  (∃ own ∈ v.own p, own.length = 16 ∧ v.probed p own = true) ∧
    ∀ own ∈ v.own p, own.length = 16 → (p, own) ∈ v.failed ∨ v.probed p own = true

/-- After a poll in which the devices of the ports `refused` took no frame, `k` has not waited too long: it is for the
`Net`, or it came less than a second ago, or it waits for a lookup that asked less than a second ago (or less than three
seconds ago while an IPv6 port has no usable IPv6 source address and is actively probing a tentative address). -/
def Kept.InTime (v : View R) (refused : Nat → Bool) (k : Kept) : Prop :=
  match k.stage with
  | .waits _ _ .Host _ _ => True
  | .waits _ _ (.Port p _) _ _ => refused p.val = true ∨ v.ms < msOf k.time + 1000 ∨
      ∃ l ∈ v.lookups, k.Asked l.hop ∧
        (v.ms < l.last + 1000 ∨ (l.hop.2.length = 16 ∧ v.NoSourceNow6 l.hop.1 ∧ v.ms < l.last + 3000))
  | _ => False

/-- Nor has a lookup, unless the port has no address left to ask from (or has no usable IPv6 source address while
actively probing a tentative address and waited less than three seconds). -/
def Lookup.InTime (v : View R) (refused : Nat → Bool) (l : Lookup) : Prop :=
  refused l.hop.1 = true ∨ v.ms < l.last + 1000 ∨
    (l.hop.2.length = 16 ∧ v.NoSourceNow6 l.hop.1 ∧ v.ms < l.last + 3000) ∨
    ∀ own ∈ v.own l.hop.1, own.length ≠ l.hop.2.length

/-- After a poll nothing waits too long. -/
def View.InTime (v : View R) (seen : Seen) : Call D R → Prop
  | .poll _ => (∀ k ∈ v.held, k.InTime v seen.refused) ∧ ∀ l ∈ v.lookups, l.InTime v seen.refused
  | _ => True

/-- What was seen of the call is allowed. A call the router refused changes and sends nothing. -/
def Allows (v : View R) (call : Call D R) (seen : Seen) (after : View R) : Prop :=
  ∃ sent, (∀ p, seen.went p = framesBy p sent) ∧ seen.handed.toList = handedOver sent ∧
    if seen.taken then Moves rule (v.begin seen call) sent after ∧ after.InTime seen call else sent = [] ∧ after = v

/-- All calls of a run are, one after the other. -/
inductive AllowsAll : View R → List (Call D R × Seen) → Prop where
  | none (v : View R) : AllowsAll v []
  | next {v mid : View R} {call : Call D R} {seen : Seen} {rest : List (Call D R × Seen)}
      (one : Allows rule v call seen mid) (more : AllowsAll mid rest) : AllowsAll v ((call, seen) :: rest)

/-- A new router holds nothing, and its links have to test all addresses. -/
def View.start (ports : List (NewPort D)) (routes : List RouteBy) (rule : R) : View R where
  ports := ports.map (·.map (·.2))
  untested := ports.zipIdx.flatMap fun port => match port.1 with
    | some (_, set) => set.addrs.map (port.2, octetsOf ·.address)
    | none => []
  tested := []
  failed := []
  routes
  rule
  now := ⟨0#i64⟩
  coming _ := []
  held := []
  written := none
  heard := []
  owed := []
  lookups := []
  wanted := []
  asked := []
  told := []
  numbered := 0

/-- **Containment.** Whatever a program does with a router, and whatever comes in: all that goes out is allowed. -/
def Contained (r : Router D R) : Prop :=
  ∀ {ports : List (NewPort D)} {routes : List RouteBy} {program : R} {made last : r.State} {steps : Nat}
    {run : List (Call D R × Seen)}, r.Made ports routes program (some made) steps → Runs r made run last →
    AllowsAll rule (View.start ports routes program) run

end RouterAccept
