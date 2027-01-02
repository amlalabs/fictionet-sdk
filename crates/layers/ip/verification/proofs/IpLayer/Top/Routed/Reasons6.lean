import IpLayer.Top.Admission.Named4
import IpLayer.Top.Form.EndOwes4
import IpLayer.Top.Form.Rfc
import LayerIpAcceptance.Runs.Arrive6

/-! # What holds of an event about an IPv6 packet, or about the end of a reassembly

`Whole.Step` lets a host be silent with no reason given. `Reasoned6` asks for the reason, from the lists of
`LayerIpAcceptance.Runs.Arrive6`, and that a message made owed goes to a first hop of its own path. One reason
is on no list there, and is named here for what it is: `SmallSlot6`. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The event of the rules inside an event of IP's record, and the address it counts as the host's though the
host only takes it in. -/
def IpNativeRoutedEv.rule : IpNativeRoutedEv → Option (Whole.Ev × TakenAddress)
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.routedWrap4 ev ..) | .evolved (.routedWrap6 ev ..)
  | .evolved (.configuredReconfig6 ev ..) => some (ev, {})
  | .evolved (.taken ev _ address ..) | .inHost _ ev address => some (ev, address)
  | _ => none

/-- The host `cfg` as the event sees it: nothing lies between the ends of a datagram that crosses no link. -/
def IpNativeRoutedEv.seen (cfg : HostConfig) : IpNativeRoutedEv → HostConfig
  | .inHost .. => insideHost cfg
  | _ => cfg

/-- The IPv6 address of the packet `p` that the host takes in at `at_`: its destination, when the routes give it to
the host and the host does not hold it. -/
def IpEvolvedState.takenFor6 (c₀ : Config) (st : IpEvolvedState) (at_ : U64) (p : List UInt8) : TakenAddress :=
  let destination : U128 := ⟨addr6 (destination6 p)⟩
  if (destination6 p).length == 16 && st.takes6 at_ destination && !(st.hostConfig c₀).own6 (destination6 p) then
    { v6 := some destination }
  else {}

/-- The event `ev` at `at_` in IP's record, by the static IPv6 router `router` if there is one, with `address`
among the host's own if it is one the host takes in. -/
def routedEv (ev : Whole.Ev) (at_ : U64) (address : TakenAddress) (router : Option U128) : IpNativeRoutedEv :=
  if address.v6.isSome then .evolved (.taken ev at_ address none router)
  else match router with
    | none => .evolved (.normal ev)
    | some _ => .evolved (.routed ev at_.val none router)

/-- On a link with an MTU below 1280 octets a slot may hold less than the 1500 octets of RFC 8200 5, and a fragment
to a group with data past the slot is dropped. -/
def SmallSlot6 (cfg : HostConfig) (q : State) (p : List UInt8) : Prop :=
  cfg.mtu6 < 1280 ∧ multicast6 (destination6 p) = true ∧ ∃ position field, walked cfg p = .fragment position field ∧
    Queueable cfg p (limit6 p) position ∧ room6 cfg q < (piece6 p (limit6 p) position).finish

/-- No ICMPv6 error may go about the packet `p` that came at `now` (`group`: in a link multicast or broadcast frame): RFC 4443
2.4 (e) forbids it, the limit on the rate of errors (2.4 (f)), there is no first hop to the source, or the host holds no address
to send from. -/
def NoError6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : State) (now : Nat)
    (p : List UInt8) (group : Bool) : Prop :=
  Icmp6ErrorForbidden ⟨p, group, cfg.anycast6 (source6 p), false⟩ false ∨
    ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((q.errors6 ++ [now]).map (· / ipChoices.tickMs)) ∨
    (¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths now ⟨true, destination6 p, source6 p, 0⟩ hop) ∨
    ¬ ∃ a, (nodeAddresses cfg).ownUnicast a

/-- The only reasons for no ICMPv6 error about the packet `p`: `NoError6`, or the ring of owed messages is full. -/
def QuietError6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : State) (now : Nat)
    (p : List UInt8) (group : Bool) : Prop :=
  NoError6 cfg r4 r6 q now p group ∨ q.ring ≤ q.messages

/-- Why no Time Exceeded goes about the reassembly `r` that ends at `now` (RFC 8200 4.5): its first fragment did not
come, fragments overlapped, or one of `NoError6`. A full ring is none: the message waits. -/
def QuietEnd6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : State) (now : Nat)
    (r : Reassembly) : Prop :=
  r.zero = none ∨ r.abandoned = true ∨ ∃ z, r.zero = some z ∧ NoError6 cfg r4 r6 q now z.invoking z.linkGroup

/-- The Time Exceeded about the first fragment `z` of the reassembly `k`, which ends at `now`, was due when the memory refused its
octets: none of `NoError6`, but for the limit on the rate, is a reason against it; and for IPv4, it is about no ICMP error, and from
no address of the host's own that the host refuses as a source. -/
def EndDue (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : State) (now : Nat) (k : Key) (z : Zero) : Prop :=
  if k matches .v6 .. then ¬ NoError6 cfg r4 r6 { q with errors6 := [] } now z.invoking z.linkGroup
  else ¬ zeroNoErrorAbout4 z ∧ ¬ (cfg.rejectOwnSource4 = true ∧ cfg.local4 (source4 z.invoking) = true)

/-- The packet asks the host for a message: it is an Echo Request to it, or has an error that ends its processing. -/
def Asks6 (host : HostConfig) (p : List UInt8) : Prop :=
  (Addressed6 host p ∧ EchoRequest6 host p) ∨ ∃ e, Stops6 host p e

/-- So it is a control message. -/
theorem Asks6.control {host : HostConfig} {p : List UInt8} (asks : Asks6 host p) (group : Bool) :
    Whole.controlOnly host [] (.input (.ipv6 p group)) := by
  rcases asks with ⟨addressed, position, walk, whole, -⟩ | ⟨e, error, -⟩
  exacts [.inl ⟨position, whole, addressed, walk⟩, .inr ⟨e, error⟩]

/-- What the event `e` says of a packet or of a reassembly that ends holds of it, and silence has its reason. -/
def Reasoned6 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  match e.rule with
  | none => True
  | some (ev, address) =>
    let cfg := e.seen (hostConfigTaking (st.hostConfig c₀) address)
    let told := fun p =>
      let answer : PathKey := ⟨true, destination6 p, source6 p, 0⟩
      Told6 cfg st.q (∃ hop, OrderedFirstHopWithStatic cfg st.tried4 st.tried6 st.q.paths st.q.aged answer hop) ev
    match ev with
    | .recv6 p _ .none => Silent6 cfg st.q p ∨ SmallSlot6 cfg st.q p
    | .completeReasm6 k full _ .none =>
        Silent6 cfg (released st.q k) full ∨ SmallSlot6 cfg (released st.q k) full
    | .expireReasm6 now k none => ∃ r, (k, r) ∈ st.q.reasm ∧ QuietEnd6 (st.hostConfig c₀) st.tried4 st.tried6 st.q now r
    | .completeReasmFrag6 _ _ p .. | .icmp6 _ p .. | .completeReasmIcmp6 _ _ p .. => told p
    | .reject6 now p group e' none | .completeReasmReject6 now _ p group e' none =>
        told [] ∧ (Unrecognized6 e' → QuietError6 (e.seen (st.hostConfig c₀)) st.tried4 st.tried6 st.q now p group)
    | .refused (.answer (.input (.ipv6 p _))) _ => Asks6 cfg p
    | .refused (.completed k) _ => ∃ r n z body code, (k, r) ∈ st.q.reasm ∧ Finished r n z ∧
        Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
          if k matches .v6 .. then Asks6 cfg (rebuildEcn6 z body code)
          else v4Protocol (reassembledEcn4 z.header n code ++ body) = 1 ∧ byteAt body 0 = 8
    | .refused (.ended now k) _ => ∀ r z, (k, r) ∈ st.q.reasm → r.zero = some z →
        EndDue (st.hostConfig c₀) st.tried4 st.tried6 st.q now k z
    | .expireReasm4 _ _ owe => ∀ f ∈ owe, address.OnlySelf4 f.bytes
    | .icmp4 .. | .completeReasmIcmp4 .. | .handBack4 .. | .send4 .. | .send6 .. | .out .. | .advice .. => False
    | _ => told []

/-- Each message the event `e` makes owed goes to a first hop of its own path (RFC 1122 3.3.1.1, RFC 4861 5.2), at the
time of the event. If it ends no IPv4 reassembly, it may be the time of the last step. -/
def OwedByRoute (c₀ : Config) (st st' : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev address, e.rule = some (ev, address) → ∀ more, st'.q.owed = st.q.owed ++ more → ∀ f ∈ more,
    ∃ now, (now = st.q.aged ∧ endsReasm4 ev = false ∨ ipNativeRoutedTime c₀ e = some now) ∧
      OrderedFirstHopWithStatic (e.seen (hostConfigTaking (st.hostConfig c₀) address)) st.tried4 st.tried6 st.q.paths now
        (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop

/-- An event after which no more is owed makes no message owed. -/
theorem OwedByRoute.of_no_more {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (fewer : st'.q.owed.length ≤ st.q.owed.length) : OwedByRoute c₀ st st' e := fun _ _ _ more same => by
  rw [same, List.length_append] at fewer
  obtain rfl : more = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact nofun

/-- A step of the rules with its reason, whose messages go by their own routes. -/
def ReasonedStep (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  IpNativeRoutedStep c₀ st e st' ∧ Reasoned6 c₀ st e ∧ OwedByRoute c₀ st st' e

end IpLayerTop
