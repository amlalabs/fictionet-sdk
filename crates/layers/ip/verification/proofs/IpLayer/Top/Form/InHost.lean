import IpLayer.Top.Form.EvolvedStep

/-! # A datagram the host sends to itself

"An incoming datagram is destined for the host if the datagram's destination address field is: (1) (one of) the host's IP
address(es)" (RFC 1122 3.2.1.3). A datagram that the host sends to such an address crosses no link: RFC 1122 3.3.1 chooses a first
hop on a connected network or a gateway, and has no word for this one. Linux (v6.12) finds the destination as a local route, takes
the loopback device and looks up no gateway (`ip_route_output_key_hash_rcu`, net/ipv4/route.c), so the next hop is the destination
(`rt_nexthop`, include/net/route.h). When it comes back it keeps the route it was sent by (`loopback_xmit`, drivers/net/loopback.c),
and its source is not checked as that of a datagram from a network is (`ip_rcv_finish_core`, net/ipv4/ip_input.c).

Each event of the host about such a datagram is one step (`IpEvolvedState.InsideStep`): the datagram leaves its sender, it arrives,
or the transport it went up to hands it back. The rules are those of `Whole.Step` for that event. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- `cfg` for a datagram that crosses no link: an address of the host may be its source, and every destination is reached directly.
So the 576 octets that RFC 1122 3.3.3 recommends for a destination off the connected networks are no bound here either. -/
def insideHost (cfg : HostConfig) : HostConfig :=
  { cfg with rejectOwnSource4 := false, masks4 := fun _ => [0#32], onLink6 := fun _ => true }

/-- EMTU_R, the longest packet of each version that the host receives (RFC 1122 3.3.2, RFC 8200 5). A host puts one number of octets
aside for the data of a packet that it reassembles, for both versions (`reassembly_data4`). An IPv6 packet is no longer than its
header and the 65,535 octets that Payload Length can say. -/
def receives4 (cfg : HostConfig) (q : Whole.State) : Nat := emtu4Of cfg q.reassembly_data4
def receives6 (cfg : HostConfig) (q : Whole.State) : Nat :=
  40 + min 65535 (max (q.reassembly_data4.getD (cfg.emtu6 - 40)) (cfg.mtu6 - 40))

/-- `cfg` for the event `ev` of the host in `q`: no link's MTU bounds a datagram that crosses none. A message that was owed is
as long as IP allows. One that a transport sends is as long as the host receives (`rfc/ip/DEVIATIONS.md`); a longer one is
refused or goes in fragments, as on a link. -/
def sizesInside (ev : Whole.Ev) (q : Whole.State) (cfg : HostConfig) : HostConfig :=
  match ev with
  | .out .. => { cfg with mtu4 := 65535, mtu6 := 40 + 65535 }
  | .send4 .. | .send4Refused .. | .send6 .. | .send6Refused .. => { cfg with mtu4 := receives4 cfg q, mtu6 := receives6 cfg q }
  | _ => cfg

/-- `frames`, one after the other among the messages owed, are the datagram `f`, which is no fragment: `f` itself, or all its
fragments. "Fragmentation of an internet datagram is necessary when it originates in a local net that allows a large packet size and
must traverse a local net that limits packets to a smaller size to reach its destination" (RFC 791 2.3). -/
def IsDatagram (cfg : HostConfig) (f : StackBoundary.Frame) (frames : List StackBoundary.Frame) : Prop :=
  (if (frameKey f).ipv6 then v6NextHeader f.bytes ≠ 44 else Whole4 f.bytes) ∧
    (frames = [f] ∨ (∃ limit d, Carries4 d f ∧ Carries4Reply limit d frames) ∨
      f.tos = trafficClass6 f.bytes ∧ ∃ limit ident, Carries6Reply cfg limit f.bytes frames ident)

/-- `address` is one of the host's at the time `now`: it holds the address, or takes it in by its routes. An address on a connected
network that it does not hold is a neighbour's, though the routes would give it to the host (RFC 1122 3.3.1.1 (b), RFC 4861 5.2). -/
def IpEvolvedState.ToSelf (c₀ : Config) (st : IpEvolvedState) (now : Nat) (address : List UInt8) : Prop :=
  let cfg := st.hostConfig c₀
  cfg.local4 address = true ∨ cfg.own6 address = true ∨ ∃ at_ : U64, at_.val = now ∧
    ((∃ own : U32, address = natBytes 4 own.val ∧ st.takes4 at_ own = true ∧
      cfg.onNet4 address = false ∧ linkLocal4 address = false) ∨
    ∃ own : U128, address = natBytes 16 own.val ∧ st.takes6 at_ own = true ∧ onLinkTo6 cfg address = false)

/-- The destination of the datagram the event sends, whole or in fragments, or refuses to send. -/
def sentTo : Whole.Ev → Option (List UInt8)
  | .send4 _ _ req _ _ _ | .send6 _ req _ _ => some req.destination
  | .send4Refused _ _ req _ | .send6Refused req _ => some req.destination
  | .out _ f => some (frameKey f).destination
  | _ => none

/-- The destination of the datagram the event takes in, completes or is handed back, when it came to one host. -/
def cameTo : Whole.Ev → Option (List UInt8)
  | .recv4 p .unicast _ | .icmp4 _ p .unicast .. | .frag4 _ p .unicast | .discardOverlap4 _ p .unicast
  | .completeReasm4 _ p .unicast _ | .completeReasmIcmp4 _ _ p .unicast .. | .handBack4 _ p .unicast .. => some (destination4 p)
  | .recv6 p false _ | .reject6 _ p false .. | .icmp6 _ p false .. | .frag6 _ p false .. | .completeReasm6 _ p false _
  | .completeReasmIcmp6 _ _ p false .. | .completeReasmFrag6 _ _ p false .. | .completeReasmReject6 _ _ p false ..
  | .handBack6 _ p .unicast .. => some (destination6 p)
  | .refused (.handedBack _ p .unicast _) _ => some (if byteAt p 0 / 16 = 6 then destination6 p else destination4 p)
  | _ => none

/-- `q` without the sizes the host learned: the MTU of a router (RFC 4861 6.3.4) and the estimates of paths. -/
def _root_.FictionetSpec.Ip.Host.Whole.State.withoutSizes (q : Whole.State) : Whole.State :=
  { q with linkMtu6 := none, pmtu4 := .empty q.pmtu4.count, paths := { q.paths with paths := [] } }

/-- `ev`, at `now`, starts from `q`: the records of the host, and of the messages owed the one that leaves alone, the others
`behind`. A message for the host itself waits for no neighbor, so it goes before older ones that are not for the host (Linux
delivers it at once). It has its own destination as next hop, whichever hop it had been given. A datagram that has begun to leave on
the link goes on there, also when its destination has become the host's: the next hop is chosen "for each datagram" (RFC 1122
3.3.1), and Linux chooses it before it cuts one into fragments.

No size that the host learned bounds what it sends to itself (`withoutSizes`): those speak of links, and it crosses none. An owed
message goes whole, though it was cut into fragments for the link when it was made. One that stands first may still be dropped when
the queue is full (`outTooBig`; `rfc/ip/DEVIATIONS.md`). -/
def IpEvolvedState.LeavesFirst (c₀ : Config) (st : IpEvolvedState) (now : Nat) (ev : Whole.Ev) (q : Whole.State)
    (behind : List StackBoundary.Frame) : Prop :=
  match ev with
  | .out .. => ∃ older f frames newer, st.q.owed = older ++ frames ++ newer ∧ IsDatagram (st.hostConfig c₀) f frames ∧
      (∀ g ∈ older.dropWhile laterFragment, ¬ st.ToSelf c₀ now (frameKey g).destination) ∧
      q = { st.q.withoutSizes with owed := [{ f with nextHop := (frameKey f).destination }] } ∧ behind = older ++ newer
  | _ => q = (if sentTo ev = none then st.q else st.q.withoutSizes) ∧ behind = []

/-- The event `ev`, at `now`, about a datagram to an address of the host. A send and an owed message go to the destination itself,
so none is refused because there is no route, and no route is remembered for it. What arrives, or is handed back, is judged with its
destination among the host's addresses, `taken` naming the one it only takes in; an ICMPv6 error goes from an address it holds
(RFC 4443 2.2 (b)). The sizes that the host learned stay on record, for what goes on the link. The rule for the IPv4
Identifications is asked of those the host drew (`RoutedDraws4`), as for every event. -/
def IpEvolvedState.InsideStep (c₀ : Config) (st : IpEvolvedState) (now : Nat) (ev : Whole.Ev) (taken : TakenAddress)
    (st' : IpEvolvedState) : Prop :=
  let own := sizesInside ev st.q (insideHost (hostConfigTaking (st.hostConfig c₀) taken))
  st.q.aged ≤ now ∧ (∀ t, ipEvolvedTime c₀ (.normal ev) = some t → t = now) ∧
  (∃ at_ : U64, at_.val = now ∧ st.Taking c₀ at_ taken none) ∧
  (∃ address, st.ToSelf c₀ now address ∧ (sentTo ev = some address ∨
    cameTo ev = some address ∧ (own.local4 address = true ∨ own.own6 address = true))) ∧
  ∃ q q' behind, st.LeavesFirst c₀ now ev q behind ∧ AnyIds4 (TakenStep own (sizesInside ev st.q (insideHost (st.hostConfig c₀)))
      ipChoices) q ev q' ∧
    (sentTo ev ≠ none → q'.paths = q.paths) ∧
    st' = { st with q := { q' with
      owed := q'.owed ++ behind
      linkMtu6 := st.q.linkMtu6
      pmtu4 := if sentTo ev = none then q'.pmtu4 else st.q.pmtu4
      paths := if sentTo ev = none then q'.paths else st.q.paths } }

end IpLayerTop
