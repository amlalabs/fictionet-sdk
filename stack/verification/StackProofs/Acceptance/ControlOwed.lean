import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Acceptance.ControlArrivals

/-! # Which control message is owed for which event

IP's rules (`ipNativeRoutedRfc`) say which ICMP, IGMP or MLD message an event makes the
host owe, and that a message leaves once, in order. They let three events go by with no
message and no reason: a datagram that TCP and UDP refused, over IPv4 and over IPv6, and an
IPv6 reassembly whose time is over. `Explained` asks for the reason, from a closed list.
`Arrived` says what the host may do with a packet that arrives. `LeftOnly` says when a layer may leave a packet it was given alone.

No function of the stack is named here: only the rules of `rfc/ip` and `rfc/link`, and what
crossed the layers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerWire IpLayerHost IpLayerTop IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- When the host owed an ICMPv4 error for a datagram TCP and UDP refused. -/
def errors4 (log : List IpNativeRoutedEv) : List Nat :=
  log.filterMap fun e => match wholeEvent e with
    | some (.handBack4 now _ _ _ (_ :: _)) => some now
    | _ => none

/-- The limit on the rate of errors is reached at `now`, `past` being when the ones before
were owed (RFC 4443 2.4 (f); the numbers are the host's choice). -/
def ErrorLimit (past : List Nat) (now : Nat) : Prop :=
  ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((past ++ [now]).map (· / ipChoices.tickMs))

/-- The only reasons for no Destination Unreachable about the refused IPv4 datagram `p`
(RFC 1122 3.2.2.1: "A host SHOULD generate Destination Unreachable messages"). RFC 1122
3.2.2 forbids one; the host no longer has the address it was sent to; or it came in a frame
to a link-layer group, which RFC 1122 does not name and Linux does not answer ("No replies to
physical multicast/broadcast", `__icmp_send`, net/ipv4/icmp.c, v6.12). The host's own: the
limit on the rate of errors, the ring of owed messages is full, there is no first hop to the
source, or the shortest such message is longer than the MTU. -/
inductive QuietRefusal4 (c₀ : fictionet_layer_ip.Config) (st : IpEvolvedState) (past : List Nat) (at_ : U64)
    (p : List UInt8) (link : StackBoundary.LinkCast) : Prop where
  | forbidden (h : let cfg := hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p)
      Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
          ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩ ∨
        (errorContext4 cfg cfg.upper4).host.directedBroadcast (addr4 (destination4 p)))
  | gone (h : (hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p)).local4 (destination4 p) = false)
  | groupFrame (h : link = .multicast)
  | limit (h : ErrorLimit past at_.val)
  | ring (h : st.q.ring ≤ st.q.owed.length)
  | noHop (h : ¬ ∃ hop, OrderedFirstHopWithStatic
      (hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p)) st.routes4 st.routes6 st.q.paths at_.val
      ⟨false, destination4 p, source4 p, 0⟩ hop)
  | tooLong (h : c₀.mtu.val < 28 + min (datagram4 p).length (v4HeaderLen p + 8))

/-- The only reasons for no ICMPv6 error about the packet `p`: RFC 4443 2.4 (e) forbids it,
the limit on the rate of errors (2.4 (f)), the ring of owed messages is full, there is no first
hop to the source, or the host holds no address to send from. -/
inductive QuietError6 (c₀ : fictionet_layer_ip.Config) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (group : Bool) : Prop where
  | forbidden (h : Icmp6ErrorForbidden ⟨p, group, (st.hostConfig c₀).anycast6 (source6 p), false⟩ false)
  | limit (h : ErrorLimit st.q.errors6 now)
  | ring (h : st.q.ring ≤ st.q.owed.length)
  | noHop (h : ¬ ∃ hop, OrderedFirstHopWithStatic (st.hostConfig c₀) st.routes4 st.routes6 st.q.paths now
      ⟨true, destination6 p, source6 p, 0⟩ hop)
  | noAddress (h : ¬ ∃ a, (nodeAddresses (st.hostConfig c₀)).ownUnicast a)

/-- The only reasons for no Time Exceeded when the IPv6 reassembly `r` ends (RFC 8200 4.5):
its first fragment did not come, fragments overlapped, or one of `QuietError6`. -/
inductive QuietEnd6 (c₀ : fictionet_layer_ip.Config) (st : IpEvolvedState) (now : Nat) (r : Reassembly) : Prop where
  | noFirst (h : r.zero = none)
  | overlap (h : r.abandoned = true)
  | noError (z : Zero) (first : r.zero = some z) (h : QuietError6 c₀ st now z.invoking z.linkGroup)

/-- The version a packet's first octet names. -/
def version (p : List UInt8) : Nat := byteAt p 0 / 16

/-- A refused datagram is judged by the rules of its own version, and an event with no message has
its reason. IP's rules give the message of every other event, and the reason when it has none
(`Answer4`, `Answer6`, `Reject6`, `QuietEnd4`, `dropReasm4`, `dropReasm6`, `Tables` and `bornIn`
of a group call). -/
def Explained (c₀ : fictionet_layer_ip.Config) (past : List Nat) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  match wholeEvent e with
  | some (.handBack4 now p link _ owe) => version p = 4 ∧
      (owe = [] → ∃ at_ : U64, at_.val = now ∧ QuietRefusal4 c₀ st past at_ p link)
  | some (.handBack6 now p link _ owe) => version p = 6 ∧ (owe = none → QuietError6 c₀ st now p (link != .unicast))
  | some (.expireReasm6 now k none) => ∃ r, (k, r) ∈ st.q.reasm ∧ QuietEnd6 c₀ st now r
  | _ => True

/-- A message an event makes owed goes to a first hop of its own path: on the link, by a Redirect,
by the longest route to its destination, or by the default router (RFC 1122 3.3.1.1, RFC 4861
5.2), at the time of the event or of the last step. -/
def RoutedOwn (c₀ : fictionet_layer_ip.Config) (st st' : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  wholeEvent e ≠ none → ∀ more, st'.q.owed = st.q.owed ++ more → ∀ f ∈ more,
    ∃ now, (now = st.q.aged ∨ ipNativeRoutedTime c₀ e = some now) ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) (takenIn e)) st.routes4 st.routes6 st.q.paths now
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

/-- Every packet the layer was given and left alone is one its rules let it leave, and `busy`
held of its record at that moment. -/
def LeftOnly {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (busy : List E → B → Prop)
    (log : List E) (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∀ before b after, events = before ++ .offered b :: after →
    ∃ done later, log = done ++ later ∧ Kept r rd done before ∧
      r.controlOnly done (rd.below (downs before) (.record b)) ∧ busy done (rd.below (downs before) (.record b))

/-- When IP may leave a packet alone: it asks for a message and the ring of owed messages is
full, or it is a Redirect and a message is owed. An IPv6 packet asks for one when it is an Echo
Request, or has an error that ends its processing. -/
def IpBusy (c₀ : fictionet_layer_ip.Config) (start : IpEvolvedState → Prop) (log : List IpNativeRoutedEv)
    (b : Whole.Below) : Prop :=
  ∃ st, ControlRun c₀ start log st ∧ match b with
    | .input (.ipv4 p _) =>
      (byteAt (payload4 p) 0 = 8 ∧ st.q.ring ≤ st.q.owed.length) ∨ (byteAt (payload4 p) 0 = 5 ∧ st.q.owed ≠ [])
    | .input (.ipv6 p _) => st.q.ring ≤ st.q.owed.length ∧
      (EchoRequest6 (st.hostConfig c₀) p ∨ ∃ e, Stops6 (st.hostConfig c₀) p e)
    | _ => False

/-- Link has asked who has the next hop `hop`, and has no answer yet. -/
def Resolving (q : _root_.Link.Calls.State) (hop : List UInt8) : Prop :=
  (∃ at_, (hop, at_) ∈ q.arp.unanswered) ∨
    ∃ (a : _root_.Link.Nd.Ip6) (e : _root_.Link.Nd.Host.Entry), a.toList = hop ∧ q.nd.cache a = some e ∧ e.reach = .incomplete

end StackAccept
