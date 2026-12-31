import StackProofs.Acceptance.RoutesRight
import StackProofs.Acceptance.Sent

/-! # The hardware address of an IPv6 frame, by the program's calls and the wire

`RightStation6` reads a frame that goes out over Ethernet with an IPv6 packet of UDP or TCP. For a group its hardware address is
the one RFC 2464 7 makes of it. Else it is one that a valid message of Neighbor Discovery gave for the next hop (`Names`). The next
hop (`NextHop6`) is

* the destination itself, if it is link-local or on the network of an address of the interface: "the next-hop address is the same
  as the packet's destination address" (RFC 4861 5.2). The source has no say in it, as it has for IPv4;
* else the router of the program's own routes, by the rule of `RoutesRight` (`ByTheList`). Of several default routes it is the
  first that leads there, or a later one when the router of each before it did not answer (`PassedOver`): "Once the link says that
  the router of the route in use did not answer, it uses the next live one, and after the last the first again"
  (`rfc/ip/DEVIATIONS.md`, "The host stays with the default router it moved to"). Three questions for such a router went out
  ("MAX_MULTICAST_SOLICIT 3 transmissions", RFC 4861 10), and Link's record says that none was answered;
* else, when no route leads there, a router on Link's Default Router List whose lifetime is not over (`Listed`): "A Lifetime of 0
  indicates that the router is not a default router" (RFC 4861 4.2), and one whose lifetime ran out leaves the list (6.3.5).

A fragment after the first goes where the one before it went (`GoesAlong6`), as for IPv4.

A Redirect changes no hop, since the host follows none. A host that follows them needs one more case here, with the checks of
RFC 4861 8.1: the Redirect came from "the current first-hop router for the specified ICMP Destination Address".

Not asked: which of two hardware addresses that came for one hop is the one in force (Link's rules judge it); that a host that
moved goes back to the first default route when addresses or routes are set; and the hop of a frame whose source the interface does
not hold now. The host stays where it moved when a router that failed answers later, so an answer from then on does not count. The
ICMP messages of the host itself have their hop from `RoutedOwn`.

What the text allows. A failure counts for good: once the router of the first default route failed, a packet may go by it or by the
next one, in any order. And the record is read at the end of the call for a failure, and at any time of it for a listed router. So
one that failed or came on the list later in a call than a frame of that call counts for the frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

/-- The address as a number. -/
def numberOf (a : _root_.Link.Nd.Ip6) : Nat := a.toList.foldl (fun n octet => n * 256 + octet.toNat) 0

/-- The frame brings the message `m` of Neighbor Discovery in a packet with the fields `ip`, and a host may act on it. -/
def BringsNd (frame : List U8) (ip : _root_.Link.Nd.IpFields) (m : _root_.Link.Nd.Message) : Prop :=
  ∃ receiver ether icmp, _root_.Link.Calls.CarriesNd (frame.map _root_.Link.ofWire) ether ip icmp ∧
    _root_.Link.Nd.Valid receiver ip icmp m

/-- A frame that came gives `station` for `hop`: an advertisement or a Redirect for its target, any other message for its sender. -/
def Names (came : List (List U8)) (hop : Nat) (station : List U8) : Prop :=
  ∃ frame ∈ came, ∃ ip m address mac, BringsNd frame ip m ∧ _root_.Link.Nd.ethLinkAddr address = some mac ∧
    mac.toList = station.map _root_.Link.ofWire ∧
    match m.body with
    | .na _ _ _ target | .redirect target _ => numberOf target = hop ∧ .targetLinkAddr address ∈ m.options
    | _ => numberOf ip.src = hop ∧ .sourceLinkAddr address ∈ m.options

/-- `dst` is on the link: in fe80::/10 (RFC 4291 2.5.6), or on the network of an address of the interface. -/
def Straight6 (held : List (Nat × Nat)) (dst : Nat) : Prop := dst / 2 ^ 118 = 0x3fa ∨ ∃ c ∈ held, Shares true c dst

open Classical in
/-- `router` did not answer: three questions for it are among the frames `sent`, and Link's record says that nobody answered
them. -/
def Failed (s : Settings) (r : Records) (sent : List (List U8)) (router : addresses.Address) : Prop :=
  let hop := (octetsOf router).map _root_.Link.ofWire
  3 ≤ (sent.filter fun frame => decide (AsksFor s.medium frame hop)).length ∧
    ∃ e ∈ r.linkLog, .unreachable hop true ∈ (linkRules s).up e

/-- `hop` is the router of a route to `dst`, and that of each route to `dst` before it in the list failed. -/
def PassedOver (routes : List GivenRoute) (failed : addresses.Address → Prop) (clock : Int) (dst : addresses.Address) (hop : Nat) :
    Prop :=
  ∃ before r after, routes = before ++ r :: after ∧ LeadsTo clock dst r ∧ hop = valueOf r.via_router ∧
    ∀ other ∈ before, LeadsTo clock dst other → failed other.via_router

/-- At some time of the call that adds `more` to `r`, the router `hop` is on Link's Default Router List with lifetime left. -/
def Listed (s : Settings) (r more : Records) (clock : Int) (hop : Nat) : Prop :=
  ∃ part, part <+: more.linkLog ∧ LinkNow s { r with linkLog := r.linkLog ++ part } fun q =>
    ∃ a till, numberOf a = hop ∧ q.state.nd.routers a = some till ∧ msOf clock < till

open Classical in
/-- `hop` is where a packet to the station `dst` goes first. `failed` are the routers that did not answer, and
`listed` the ones that advertised themselves. -/
def NextHop6 (held : List (Nat × Nat)) (routes : List GivenRoute) (failed : addresses.Address → Prop) (listed : Nat → Prop)
    (clock : Int) (dst : addresses.Address) (hop : Nat) : Prop :=
  if Straight6 held (valueOf dst) then hop = valueOf dst
  else ByTheList routes (PassedOver routes failed clock dst hop) clock dst (some hop) ∨
    (ByTheList routes False clock dst none ∧ listed hop)

/-- The upper-layer protocol of the packet: the Next Header, or the one behind a Fragment header (RFC 8200 4.5). -/
def upperOf (frame : List U8) : Nat := if octet frame 20 = 44 then octet frame 54 else octet frame 20

/-- The two frames carry fragments of one packet: "reassembled only from fragment packets that have the same Source Address,
Destination Address, and Fragment Identification" (RFC 8200 4.5). -/
def OfOnePacket (a b : List U8) : Prop :=
  word a 12 = 0x86dd ∧ word b 12 = 0x86dd ∧ octet a 20 = 44 ∧ octet b 20 = 44 ∧ long a 58 = long b 58 ∧
    (a.drop 22).take 32 = (b.drop 22).take 32

/-- `frame`, a fragment after the first, goes to the hop of the one before it: to the same station, or to another that came for the
same hop. -/
def GoesAlong6 (sent came : List (List U8)) (frame : List U8) : Prop :=
  ∃ before earlier after, sent = before ++ earlier :: after ∧ (∀ x ∈ after, ¬ OfOnePacket x frame) ∧ OfOnePacket earlier frame ∧
    word earlier 56 % 2 = 1 ∧
    (frame.take 6 = earlier.take 6 ∨ ∃ hop, Names came hop (earlier.take 6) ∧ Names came hop (frame.take 6))

open Classical in
/-- The frame with a packet to `dst` goes to the right station. `g` is what the program knew before the call, `r` the record before
it, `more` what the call adds, and `before` the frames that the call wrote before this one. -/
def RightStation6 (s : Settings) (g : Program) (r more : Records) (step : Step) (before : List (List U8)) (frame : List U8)
    (dst : addresses.Address) : Prop :=
  let sent := g.sent.map Prod.snd ++ before
  let came := g.got.map Prod.snd ++ step.read
  if octet frame 20 = 44 ∧ word frame 56 / 8 ≠ 0 then GoesAlong6 sent came frame
  else if valueOf dst / 2 ^ 120 = 255 then (frame.take 6).map (·.val) = [0x33, 0x33] ++ ((octetsOf dst).drop 12).map (·.val)
  else ∃ hop, Names came hop (frame.take 6) ∧
    NextHop6 (heldBy step.addressing true) g.routes (Failed s (r.and more) sent) (Listed s r more step.now) step.now dst hop

/-- Every IPv6 packet of UDP or TCP from an address of the interface goes to the right station. -/
def StationsRight6 (s : Settings) (g : Program) (r more : Records) (step : Step) : Prop :=
  s.medium = .Ethernet → ∀ before frame after, step.wrote = before ++ frame :: after → word frame 12 = 0x86dd →
    (upperOf frame = 6 ∨ upperOf frame = 17) →
      ∀ src dst : addresses.Address, isV6 src = true → isV6 dst = true → octetsOf src = (frame.drop 22).take 16 →
        octetsOf dst = (frame.drop 38).take 16 → valueOf src ∈ (heldBy step.addressing true).map Prod.fst →
          RightStation6 s g r more step before frame dst

end StackAccept
