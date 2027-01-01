import IpLayer.Top.Form.FirstHop
import IpLayer.Top.HostReading
import RfcFormLinkCalls.State
import StackProofs.Acceptance.ControlArrivals
import StackProofs.Acceptance.LeftOnly

/-! # Which control message is owed for which event

IP's rules (`ipNativeRoutedRfc`) say which ICMP, IGMP or MLD message an event makes the
host owe, and that a message leaves once, in order. They let four events go by with no
message and no reason: a datagram that TCP and UDP refused, over IPv4 and over IPv6, an
IPv6 reassembly whose time is over, and an IPv6 packet with a Next Header the host does not recognize.
`Explained` asks for the reason, from a closed list, and that a message lost to the memory was due.
`Arrived` says what the host may do with a packet that arrives.

No function of the stack is named here: only the rules of `rfc/ip` and `rfc/link`, and what
crossed the layers. -/

open Aeneas Aeneas.Std Result fictionet_core
open IpLayerWire IpLayerHost IpLayerTop IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- When the host owed an ICMPv4 error for a datagram from the link that TCP and UDP refused. One for a datagram that
crossed no link does not count: Linux limits none of those ("No rate limit on loopback", `icmpv4_xrlim_allow`,
net/ipv4/icmp.c, v6.12). -/
def errors4 (log : List IpNativeRoutedEv) : List Nat :=
  log.filterMap fun e => if insideOnly e then none else match wholeEvent e with
    | some (.handBack4 now _ _ _ (_ :: _)) => some now
    | _ => none

/-- The limit on the rate of errors is reached at `now`, `past` being when the ones before
were owed (RFC 4443 2.4 (f); the numbers are the host's choice). -/
def ErrorLimit (past : List Nat) (now : Nat) : Prop :=
  ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((past ++ [now]).map (· / ipChoices.tickMs))

/-- The only reasons for no Destination Unreachable about the refused IPv4 datagram `p`
(RFC 1122 3.2.2.1: "A host SHOULD generate Destination Unreachable messages"). RFC 1122
3.2.2 forbids one; the host no longer has the address it was sent to; or it came in a frame
to a link-layer group, which RFC 1122 does not name. Linux does not answer such frames
("No replies to physical multicast/broadcast" in `__icmp_send`, net/ipv4/icmp.c, v6.12).
The host's own: the
limit on the rate of errors, the ring of owed messages is full, there is no first hop to the
source, or the shortest such message is longer than the MTU. `cfg` is the host that took the datagram. -/
inductive QuietRefusal4 (c₀ : fictionet_layer_ip.Config) (cfg : HostConfig) (st : IpEvolvedState) (past : List Nat) (at_ : U64)
    (p : List UInt8) (link : StackBoundary.LinkCast) : Prop where
  | forbidden (h : Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
          ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩ ∨
        (errorContext4 cfg cfg.upper4).host.directedBroadcast (addr4 (destination4 p)))
  | gone (h : cfg.local4 (destination4 p) = false)
  | groupFrame (h : link = .multicast)
  | limit (h : ErrorLimit past at_.val)
  | ring (h : st.q.ring ≤ st.q.messages)
  | noHop (h : ¬ ∃ hop, OrderedFirstHopWithStatic cfg st.tried4 st.routes6 st.q.paths at_.val
      ⟨false, destination4 p, source4 p, 0⟩ hop)
  | tooLong (h : c₀.mtu.val < 28 + min (datagram4 p).length (v4HeaderLen p + 8))

/-- No ICMPv6 error may go about the packet `p`: RFC 4443 2.4 (e) forbids it, the limit on the rate of
errors (2.4 (f)), there is no first hop to the source, or the host `cfg` holds no address to send from. -/
inductive NoError6 (cfg : HostConfig) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (group : Bool) : Prop where
  | forbidden (h : Icmp6ErrorForbidden ⟨p, group, cfg.anycast6 (source6 p), false⟩ false)
  | limit (h : ErrorLimit st.q.errors6 now)
  | noHop (h : ¬ ∃ hop, OrderedFirstHopWithStatic cfg st.routes4 st.routes6 st.q.paths now
      ⟨true, destination6 p, source6 p, 0⟩ hop)
  | noAddress (h : ¬ ∃ a, (nodeAddresses cfg).ownUnicast a)

/-- The only reasons for no ICMPv6 error about the packet `p`: none may go, or the ring of owed
messages is full. -/
inductive QuietError6 (cfg : HostConfig) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (group : Bool) : Prop where
  | noError (h : NoError6 cfg st now p group)
  | ring (h : st.q.ring ≤ st.q.messages)

/-- The only reasons for no Time Exceeded when the IPv6 reassembly `r` ends (RFC 8200 4.5):
its first fragment did not come, fragments overlapped, or none may go (`NoError6`). A full ring is no
reason: the message waits (`Whole.State.waiting`). -/
inductive QuietEnd6 (c₀ : fictionet_layer_ip.Config) (st : IpEvolvedState) (now : Nat) (r : Reassembly) : Prop where
  | noFirst (h : r.zero = none)
  | overlap (h : r.abandoned = true)
  | noError (z : Zero) (first : r.zero = some z) (h : NoError6 (st.hostConfig c₀) st now z.invoking z.linkGroup)

/-- The version a packet's first octet names. -/
def version (p : List UInt8) : Nat := byteAt p 0 / 16

/-- The packet asks IP for a message. An IPv4 packet asks for one when it is an Echo Request. An IPv6 packet asks for one when it
is an Echo Request, or has an error that ends its processing. -/
def AsksForMessage (cfg : HostConfig) : Whole.Below → Prop
  | .input (.ipv4 p _) => byteAt (payload4 p) 0 = 8
  | .input (.ipv6 p _) => EchoRequest6 cfg p ∨ ∃ e, Stops6 cfg p e
  | _ => False

/-- A message that the host lost because its memory refused the octets was due. `cfg4` and `cfg6` are the hosts that took a
datagram of either version. For an error the host looks for room first, so what is not said is that it fits the MTU, and that the
limit on the rate would have let it go: with no error before it and the longest MTU it is due. Nor is it said that an IPv4 Time
Exceeded has a first hop. -/
def LossDue (c₀ : fictionet_layer_ip.Config) (cfg4 : List UInt8 → U64 → HostConfig) (cfg6 : HostConfig) (st : IpEvolvedState) :
    Whole.Lost → Prop
  | .answer b => AsksForMessage cfg6 b
  | .handedBack now p link _ =>
      if version p = 6 then ¬ QuietError6 cfg6 { st with q := { st.q with errors6 := [] } } now p (link != .unicast)
      else ∀ at_ : U64, at_.val = now → ¬ QuietRefusal4 { c₀ with mtu := 65535#usize } (cfg4 p at_) st [] at_ p link
  | .completed k => ∃ r n z body code, (k, r) ∈ st.q.reasm ∧ Finished r n z ∧ Reassembles r.fragments n body ∧
      ReassemblyEcn r.fragments code ∧
      if k matches .v6 .. then AsksForMessage cfg6 (.input (.ipv6 (rebuildEcn6 z body code) z.linkGroup))
      else v4Protocol (reassembledEcn4 z.header n code ++ body) = 1 ∧ byteAt body 0 = 8
  | .ended now k => ∀ r z, (k, r) ∈ st.q.reasm → r.zero = some z →
      if k matches .v6 .. then ¬ NoError6 cfg6 { st with q := { st.q with errors6 := [] } } now z.invoking z.linkGroup
      else ¬ zeroNoErrorAbout4 z ∧
        ¬ ((st.hostConfig c₀).rejectOwnSource4 = true ∧ (st.hostConfig c₀).local4 (source4 z.invoking) = true)

/-- A refused datagram is judged by the rules of its own version, and an event with no message has
its reason. IP's rules give the message of every other event, and the reason when it has none
(`Answer4`, `Answer6`, `Reject6`, `QuietEnd4`, `dropReasm4`, `dropReasm6`, and `Tables` and
`reportedLast` of a group call). Inside the host every source can be reached (`seenBy`), so there no hop is no reason. -/
def Explained (c₀ : fictionet_layer_ip.Config) (past : List Nat) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  match wholeEvent e with
  | some (.handBack4 now p link _ owe) => version p = 4 ∧
      (owe = [] → ∃ at_ : U64, at_.val = now ∧
        QuietRefusal4 c₀ (seenBy e (hostConfigTaking (st.hostConfig c₀) (if insideOnly e then takenIn e else st.takenFor4 at_ p)))
          st (if insideOnly e then [] else past) at_ p link)
  | some (.handBack6 now p link _ owe) => version p = 6 ∧
      (owe = none → QuietError6 (seenBy e (st.hostConfig c₀)) st now p (link != .unicast))
  | some (.expireReasm6 now k none) => ∃ r, (k, r) ∈ st.q.reasm ∧ QuietEnd6 c₀ st now r
  | some (.reject6 now p group why none) | some (.completeReasmReject6 now _ p group why none) =>
      Unrecognized6 why → QuietError6 (seenBy e (st.hostConfig c₀)) st now p group
  | some (.refused lost _) => LossDue c₀ (fun p at_ => seenBy e (hostConfigTaking (st.hostConfig c₀)
      (if insideOnly e then takenIn e else st.takenFor4 at_ p))) (seenBy e (st.hostConfig c₀)) st lost
  | _ => True

/-- A message an event makes owed goes to a first hop of its own path: on the link, by a Redirect,
by the longest route to its destination, or by the default router (RFC 1122 3.3.1.1, RFC 4861
5.2), at the time of the event or of the last step. A message about a datagram that crossed no link goes to its own destination
(`seenBy`). An IPv6 one may have the hop of its path instead, which no link sees. -/
def RoutedOwn (c₀ : fictionet_layer_ip.Config) (st st' : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  wholeEvent e ≠ none → ∀ more, st'.q.owed = st.q.owed ++ more → ∀ f ∈ more,
    ∃ now, (now = st.q.aged ∨ ipNativeRoutedTime c₀ e = some now) ∧
      let cfg := hostConfigTaking (st.hostConfig c₀) (takenIn e)
      ∃ host, (host = seenBy e cfg ∨ version f.bytes = 6 ∧ host = cfg) ∧
        OrderedFirstHopWithStatic host st.tried4 st.routes6 st.q.paths now
          (if version f.bytes = 6 then key6 f.bytes else key4 f.bytes) f.nextHop

/-- The log is a run of IP's rules to `st` in which every event is explained, what is said of a packet that
arrived holds of it, and every message goes by its own route. -/
inductive ControlRun (c₀ : fictionet_layer_ip.Config) (start : IpEvolvedState → Prop) :
    List IpNativeRoutedEv → IpEvolvedState → Prop where
  | nil {st : IpEvolvedState} (made : start st) : ControlRun c₀ start [] st
  | next {log : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (run : ControlRun c₀ start log st)
      (step : IpNativeRoutedStep c₀ st e st') (explained : Explained c₀ (errors4 log) st e)
      (routed : RoutedOwn c₀ st st' e) (arrived : Arrived c₀ st e) :
      ControlRun c₀ start (log ++ [e]) st'

/-- When IP may leave a packet alone: it asks for a message and the ring of owed messages is
full. -/
def IpBusy (c₀ : fictionet_layer_ip.Config) (start : IpEvolvedState → Prop) (log : List IpNativeRoutedEv)
    (b : Whole.Below) : Prop :=
  ∃ st, ControlRun c₀ start log st ∧ st.q.ring ≤ st.q.messages ∧ AsksForMessage (st.hostConfig c₀) b

/-- The ARP requests that went for `hop`, with their times, in the lookup that is open or ended last without an answer. Those before
Link said that nobody answers, and till that ran out, are not among them, as in `ArpRetriesExhausted` of Link's rules. -/
def requests4 (q : _root_.Link.Calls.State) (hop : List UInt8) : List (List UInt8 × Nat) :=
  let since := ((q.failed4.find? (·.1 == hop)).map Prod.snd).getD 0
  q.arp.unanswered.filter fun x => decide (x.1 = hop ∧ since ≤ x.2)

/-- How many they are. -/
def tries (q : _root_.Link.Calls.State) (hop : List UInt8) : Nat := (requests4 q hop).length

/-- Link has asked who has the next hop `hop`, and has no answer yet, nor has it said that nobody answers. -/
def Resolving (q : _root_.Link.Calls.State) (hop : List UInt8) : Prop :=
  0 < tries q hop ∨
    ∃ (a : _root_.Link.Nd.Ip6) (e : _root_.Link.Nd.Host.Entry), a.toList = hop ∧ q.nd.cache a = some e ∧ e.reach = .incomplete

end StackAccept
