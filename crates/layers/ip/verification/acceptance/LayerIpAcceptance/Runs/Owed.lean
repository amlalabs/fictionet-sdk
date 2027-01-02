import LayerIpAcceptance.Runs.Host

/-! The messages IP owes: when one is owed and the only reasons for silence, when they are checked
again, and when they leave.

Choices of the host that no RFC sentence makes: a message with no first hop is not owed; one owed
goes by the hop found when it was owed or last checked; no error about a packet is sent when the ring of
owed messages is full (that of a reassembly which ends waits, `Whole.State.waiting`), about a frame sent as a link multicast, or over the rate of errors
(RFC 4443 2.4 (f) asks for the limit for ICMPv6 only). -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- One more error at `now` is over the limit: in some `w` ticks there would be `burst + perSecond * w` errors or more. The bucket
starts a window with `burst` errors and gains `perSecond` at each later tick, so `w` ticks see at most `burst + perSecond * (w - 1)`. -/
def OverLimit (now : Nat) (past : List Nat) : Prop :=
  ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((past ++ [now]).map (· / ipChoices.tickMs))

/-- No ICMP error may be sent about the IPv4 datagram `p`, for the host `wide`. -/
def NoErrorAbout4 (wide : HostConfig) (p : List UInt8) (link : StackBoundary.LinkCast) : Prop :=
  ¬ (WellFormed4 p ∧ Addressed4 wide p link) ∨ FictionetSpec.Ip.v4Protocol p = 1 ∨ link = .multicast ∨
    Icmp4ErrorForbidden (errorContext4 wide wide.upper4).srcIsBroadcast ⟨datagram4 p, link, broadcastTo4 wide (destination4 p)⟩

/-- No ICMPv6 error may be sent about the packet `p`: it brings `wide` nothing for a transport, one is forbidden, or the host `cfg` has no address to send it from. -/
def NoErrorAbout6 (wide cfg : HostConfig) (p : List UInt8) (link : StackBoundary.LinkCast) : Prop :=
  (¬ ∃ protocol position, protocol ≠ 58 ∧ protocol ≠ 50 ∧ protocol ≠ 51 ∧ Accepted6 wide p protocol position) ∨
    addr6 (destination6 p) = 0#128 ∨ addr6 (destination6 p) = 1#128 ∨
    Icmp6ErrorForbidden ⟨p, link != .unicast, cfg.anycast6 (source6 p), false⟩ false ∨ ¬ ∃ a, (nodeAddresses cfg).ownUnicast a

/-- The event hands back octets that are no IPv6 packet for the host `wide`, and no error is owed. `HandBack6From`
asks `Accepted6` even for silence, so without this such a call would be no event. -/
def UnreadBack6 (wide : HostConfig) : Whole.Ev → Prop
  | .handBack6 _ p _ _ owe => owe = none ∧ ¬ ∃ protocol position, Accepted6 wide p protocol position
  | _ => False

/-- The error about `p`, its header and eight octets after an IP and an ICMP header, is longer than the link's MTU. -/
def TooLong4 (c₀ : Config) (p : List UInt8) : Prop :=
  c₀.mtu.val < 28 + min (v4Ihl p * 4 + 8) (FictionetSpec.Ip.v4TotalLength p)

open Classical in
/-- The error for a datagram handed back is owed exactly when no reason for silence holds; `errors4` has the times of the
IPv4 errors owed. An event that hands nothing back leaves `errors4`. -/
def HandedBack (c₀ : Config) (pick : RoutePick) (st : IpHost) (ev : Whole.Ev) (errors4 : List Nat) : Prop :=
  let noRoom := st.q.ring ≤ st.q.messages
  let noHop := fun k => ¬ ∃ hop, st.FirstHopAt c₀ pick st.clock k hop
  match ev with
  | .handBack4 _ p link _ owe =>
      (owe = [] ↔ NoErrorAbout4 (st.hostFor c₀ pick st.clock ev (answerPath4 p)) p link ∨ OverLimit st.clock st.errors4 ∨ TooLong4 c₀ p ∨ noRoom ∨ noHop ⟨false, destination4 p, source4 p, 0⟩) ∧
        errors4 = if owe = [] then st.errors4 else st.errors4 ++ [st.clock]
  | .handBack6 _ p link _ owe =>
      (owe = none ↔ NoErrorAbout6 (st.hostFor c₀ pick st.clock ev (answerPath6 p)) (st.hostConfig c₀) p link ∨
        OverLimit st.clock st.q.errors6 ∨ noRoom ∨
        noHop ⟨true, destination6 p, source6 p, 0⟩) ∧ errors4 = st.errors4
  | _ => errors4 = st.errors4

/-- A host that never answers does not pass: with no reason for silence the IPv4 error is owed. -/
theorem handedBack4_answers {c₀ : Config} {pick : RoutePick} {st : IpHost} {now : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} {owe : List StackBoundary.Frame} {errors4 : List Nat}
    (step : HandedBack c₀ pick st (.handBack4 now p link why owe) errors4)
    (may : ¬ NoErrorAbout4 (st.hostFor c₀ pick st.clock (.handBack4 now p link why owe) (answerPath4 p)) p link)
    (slow : ¬ OverLimit st.clock st.errors4) (short : ¬ TooLong4 c₀ p) (room : st.q.messages < st.q.ring)
    (hop : ∃ hop, st.FirstHopAt c₀ pick st.clock ⟨false, destination4 p, source4 p, 0⟩ hop) : owe ≠ [] := by
  intro none
  rcases step.1.mp none with h | h | h | h | h
  · exact may h
  · exact slow h
  · exact short h
  · exact absurd room (Nat.not_lt.mpr h)
  · exact h hop

/-- No error may go about the IPv6 packet `p`: one is forbidden (`exception`: RFC 4443 2.4 (e.3)'s for an option), the limit is
reached, there is no first hop to its source, or the host holds no address to send from. -/
def NoError6 (c₀ : Config) (pick : RoutePick) (st : IpHost) (p : List UInt8) (group exception : Bool) : Prop :=
  let cfg := st.hostConfig c₀
  Icmp6ErrorForbidden ⟨p, group, cfg.anycast6 (source6 p), false⟩ exception ∨ OverLimit st.clock st.q.errors6 ∨
    (¬ ∃ hop, st.FirstHopAt c₀ pick st.clock ⟨true, destination6 p, source6 p, 0⟩ hop) ∨
    ¬ ∃ a, (nodeAddresses cfg).ownUnicast a

/-- The IPv6 packet `p` owes no error: none may go, or the ring is full. -/
def Quiet6 (c₀ : Config) (pick : RoutePick) (st : IpHost) (p : List UInt8) (group exception : Bool) : Prop :=
  NoError6 c₀ pick st p group exception ∨ st.q.ring ≤ st.q.messages

/-- The errors this host sends no message about: those whose report is silent, and an extension header or an option past its end. -/
def Unreported6 (e : Ipv6Error) : Prop :=
  e.report = .silent ∨ (∃ at_, e = .extOverrun at_) ∨ ∃ at_, e = .optionOverrun at_

/-- An option of action 10 is answered for a multicast destination too (RFC 8200 4.2). -/
def excepted6 : Ipv6Error → Bool
  | .optionUnrecognized _ action => action == 2
  | _ => false

/-- The event's ICMPv6 error is owed exactly when no reason for silence holds. For the end of a reassembly a full ring is none. -/
def Due6 (c₀ : Config) (pick : RoutePick) (st : IpHost) : Whole.Ev → Prop
  | .expireReasm6 _ k owe => ∀ r, (k, r) ∈ st.q.reasm →
      (owe = none ↔ r.zero = none ∨ r.abandoned = true ∨ ∃ z, r.zero = some z ∧ NoError6 c₀ pick st z.invoking z.linkGroup false)
  | .reject6 _ p group e owe | .completeReasmReject6 _ _ p group e owe =>
      (owe = none ↔ Unreported6 e ∨ Quiet6 c₀ pick st p group (excepted6 e))
  | _ => True

/-- A host that never answers does not pass: the end of a reassembly whose first fragment came owes the error. -/
theorem due6_answers {c₀ : Config} {pick : RoutePick} {st : IpHost} {now : Nat} {k : Key} {r : Reassembly} {z : Zero}
    {owe : Option StackBoundary.Frame} (due : Due6 c₀ pick st (.expireReasm6 now k owe)) (mem : (k, r) ∈ st.q.reasm)
    (first : r.zero = some z) (whole : r.abandoned = false) (may : ¬ NoError6 c₀ pick st z.invoking z.linkGroup false) :
    owe ≠ none := by
  intro none
  rcases (due r mem).mp none with h | h | ⟨z', h, quiet⟩
  · rw [first] at h; cases h
  · rw [whole] at h; cases h
  · rw [first] at h; cases h; exact may quiet

/-- The octets `b` go from an address the host may send from at `t`, or from the unspecified address
where that is allowed: an IGMP message of a host with no address (RFC 2236; Linux `igmp_send_report`),
an MLDv2 Report before there is a link-local address (RFC 3810 5.2.13, 5.2.14). -/
def IpHost.SourceKept (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat)
    (f : StackBoundary.Frame) : Prop :=
  if (frameKey f).ipv6 then
    st.SendsFrom6 c₀ pick t (source6 f.bytes) ∨
      (source6 f.bytes = List.replicate 16 0 ∧
        destination6 f.bytes = ([255, 2] : List UInt8) ++ List.replicate 13 0 ++ [22])
  else
    st.SendsFrom4 c₀ pick t (source4 f.bytes) ∨
      (source4 f.bytes = List.replicate 4 0 ∧ v4Protocol f.bytes = 2)

open Classical in
/-- A call gave IP the clock `now`. The host's clock is the later of the two, and a message owed from
an address the host may send from no more, its route having ended, goes no more (RFC 1122 3.2.1.3:
"When a host sends any datagram, the IP source address MUST be one of its own IP addresses").
Every event with a time is this first, then its own rule at `st'.clock`. -/
def ClockMoved (c₀ : Config) (pick : RoutePick) (st : IpHost) (now : Nat) (st' : IpHost) : Prop :=
  let t := max st.clock now
  let left := (st.q.owed.zip st.picked).filter fun e => decide (st.SourceKept c₀ pick t e.1)
  st' = { st with clock := t, picked := left.map Prod.snd, q := { st.q with owed := left.map Prod.fst } }

/-- The step from `st` to `st'` leaves the messages `new` owed, last: each from an address the host
may send from and to a first hop of its path, found now. This is the hop of every answer, of the
error for a datagram a transport handed back (`HandBack4`, `HandBack6`). -/
def Owes (c₀ : Config) (pick : RoutePick) (st st' : IpHost) (new : List StackBoundary.Frame) : Prop :=
  st'.q.owed = st.q.owed ++ new ∧ st'.picked = st.picked ++ new.map (fun _ => some st.clock) ∧
  ∀ f ∈ new, st.SourceKept c₀ pick st.clock f ∧ st.FirstHopAt c₀ pick st.clock (frameKey f) f.nextHop

/-- The owed messages checked again under the host `st`, at its clock: of the families `which` names,
one from an address the host may still send from, with a first hop, goes by it, found now, and the rest of
a datagram that has `begun` to leave by the hop it has (`Whole.OwedHop`); any other goes no more. The rest stay. `Revalidated4` and
`Revalidated6`, each message by the static route to its own destination and by its own source. -/
inductive Rechecked (c₀ : Config) (pick : RoutePick) (st : IpHost) (which : Bool → Bool) (begun : Bool) :
    List StackBoundary.Frame → List (Option Nat) → List StackBoundary.Frame → List (Option Nat) → Prop where
  | nil : Rechecked c₀ pick st which begun [] [] [] []
  | other {f c fs cs fs' cs'} (not : which (frameKey f).ipv6 = false)
      (tail : Rechecked c₀ pick st which begun fs cs fs' cs') :
      Rechecked c₀ pick st which begun (f :: fs) (c :: cs) (f :: fs') (c :: cs')
  | goes {f c fs cs fs' cs'} {hop : List UInt8} (is : which (frameKey f).ipv6 = true)
      (source : st.SourceKept c₀ pick st.clock f) (hops : OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f))
          begun f hop)
      (tail : Rechecked c₀ pick st which begun fs cs fs' cs') :
      Rechecked c₀ pick st which begun (f :: fs) (c :: cs) ({ f with nextHop := hop } :: fs') (some st.clock :: cs')
  | ends {f c fs cs fs' cs'} (is : which (frameKey f).ipv6 = true)
      (gone : ¬ st.SourceKept c₀ pick st.clock f ∨ ¬ ∃ hop, OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f))
          begun f hop)
      (tail : Rechecked c₀ pick st which begun fs cs fs' cs') :
      Rechecked c₀ pick st which begun (f :: fs) (c :: cs) fs' cs'

/-- `Rechecked` for all the messages owed: with `true` for the rest of a datagram that has begun to leave, which stands in front. -/
def RecheckedAll (c₀ : Config) (pick : RoutePick) (st : IpHost) (which : Bool → Bool) (owed : List StackBoundary.Frame)
    (picked : List (Option Nat)) (owed' : List StackBoundary.Frame) (picked' : List (Option Nat)) : Prop :=
  let rest := owed.takeWhile laterFragment
  ∃ fs cs fs' cs', Rechecked c₀ pick st which true rest (picked.take rest.length) fs cs ∧
    Rechecked c₀ pick st which false (owed.dropWhile laterFragment) (picked.drop rest.length) fs' cs' ∧ owed' = fs ++ fs' ∧ picked'
        = cs ++ cs'

/-- `added` is what the list of IPv4 datagrams sent gains when the frame `f` goes at `now` (`sent`): the datagram, when it is IPv4.
One that may not be fragmented is no longer than the path takes. The rule on its Identification is asked of the draws (`StepDraws4`). -/
abbrev Recorded4 (c₀ : Config) (st : IpHost) (now : Nat) (f : StackBoundary.Frame) (sent : Bool)
    (added : List (Nat × Nat × Ipv4Datagram)) : Prop :=
  let cfg := st.hostConfig c₀
  if sent && !(frameKey f).ipv6 then ∃ d, ipv4Meaning f.bytes false ipChoices.timestampOption = some d ∧
      added = (if d.header.fragmentOffset.toNat = 0 then [(now, cfg.mdl, d)] else []) ∧
      (d.header.df = true → f.bytes.length ≤ st.q.pmtu4.limit cfg.mtu4 d.header.dst)
    else added = []

/-- The first message owed leaves (`sent`), or the link refuses it: by the first hop its path had at
the clock that hop was found (`IpHost.picked`), from an address the host may send from now. A later fragment goes by the hop of the
one before it (`Whole.SameWay`), and a fragment that is refused takes the rest of its datagram with it. An IPv4 datagram that is
sent is recorded (`Recorded4`); the rule on its Identification is asked of the draws (`StepDraws4`). No entry is made for its hop. One that may
not be fragmented is no longer than the path is known to take (RFC 1191 3: "after receiving a Datagram Too Big message, a host MUST
attempt to avoid eliciting more such messages"); `sendLimit` does not say it, since `discover4` is false for this host. -/
def Leaves (c₀ : Config) (pick : RoutePick) (st : IpHost) (now : Nat) (f : StackBoundary.Frame)
    (sent : Bool) (st' : IpHost) : Prop :=
  let cfg := st.hostConfig c₀
  now = st.clock ∧ ∃ rest found others, st.q.owed = f :: rest ∧ st.picked = found :: others ∧ SameWay st.q.owed ∧
    st.SourceKept c₀ pick st.clock f ∧
    (∀ t, found = some t → OwedHop cfg (st.FirstHopAt c₀ pick t (frameKey f)) (laterFragment f) f f.nextHop) ∧
    f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
    (sent = true → f.bytes.length ≤ (if (frameKey f).ipv6 then (st.q.cfg6 cfg).mtu6 else cfg.mtu4) ∧
      f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 cfg) (frameKey f)) ∧
    let left := if sent then rest else rest.dropWhile laterFragment
    ∃ added : List (Nat × Nat × Ipv4Datagram),
    Recorded4 c₀ st now f sent added ∧
    st' = { st with
      picked := others.drop (rest.length - left.length)
      q := { st.q with
        owed := left
        sent4 := st.q.sent4 ++ added
        sent6 := if sent && (frameKey f).ipv6 then st.q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)]
          else st.q.sent6 } }

/-- The time an event names. -/
def _root_.FictionetSpec.Ip.Host.Whole.Ev.named : Whole.Ev → Option Nat
  | .reject6 now .. | .icmp4 now .. | .icmp6 now .. | .handBack4 now .. | .handBack6 now .. | .send4 now .. | .send4Unsent now ..
  | .send4Refused now .. | .send6 now .. | .send6Unsent now .. | .out now _ | .outTooBig now _ | .frag4 now .. | .discardOverlap4 now ..
  | .completeReasmIcmp4 now .. | .expireReasm4 now .. | .frag6 now .. | .completeReasmIcmp6 now ..
  | .completeReasmFrag6 now .. | .completeReasmReject6 now .. | .releaseHeld now .. | .expireReasm6 now .. | .raise now .. | .forget now _
  | .pathTooBig now _ | .age now .. | .refused (.handedBack now ..) _ | .refused (.ended now _) _ => some now
  | _ => none

/-- The time the event names, if any, is the host's clock: `ClockMoved` came first. -/
def IpHost.OnTime (st : IpHost) (ev : Whole.Ev) : Prop := ∀ t, ev.named = some t → t = st.clock

/-- An event about a datagram, a SEND or a path, that is no Redirect and no call: `TakenStep` for the host
on the event's own path at the clock (`hostFor`), its rule on the IPv4 Identifications left to the draws (`AnyIds4`), with every message
it leaves owed by its first hop. The route cache of this host holds Redirects only, so `routes` is not `Step`'s. -/
def EventStep (c₀ : Config) (pick : RoutePick) (st : IpHost) (ev : Whole.Ev) (routes : List RouteEntry)
    (st' : IpHost) : Prop :=
  ¬ ev.SetsHost ∧ ¬ ev.Reconfig ∧ st.OnTime ev ∧
  ∃ k q' new picked errors4, ev.path = some k ∧
    (AnyIds4 (TakenStep (st.hostFor c₀ pick st.clock ev k) (st.hostRouting c₀ pick st.clock k) ipChoices) st.q ev q' ∨
      (q' = st.q ∧ UnreadBack6 (st.hostFor c₀ pick st.clock ev k) ev)) ∧
    st' = { st with picked, errors4, q := { q' with paths := { q'.paths with routes } } } ∧ Owes c₀ pick st st' new

/-- The events that ask for no first hop: `Whole.Step` as it is, the clocks of `picked` leaving with their
messages (`.linkUnreachable` and `.outTooBig` drop owed messages). -/
def OtherStep (c₀ : Config) (st : IpHost) (ev : Whole.Ev) (st' : IpHost) : Prop :=
  ¬ ev.SetsHost ∧ ¬ ev.Reconfig ∧ st.OnTime ev ∧ ev.path = none ∧
  (match ev with | .setAnyIp _ | .setAcquiring4 _ | .out .. | .outUnsent .. | .expireReasm4 .. => False | _ => True) ∧
  ∃ q', Whole.Step (st.hostConfig c₀) ipChoices st.q ev q' ∧
    st' = { st with
      q := q'
      default4 := st.passed4 st.clock ev
      default6 := st.passed6 st.clock ev
      picked := match ev with
        | .linkUnreachable hop _ => ((st.q.owed.zip st.picked).filter fun e => decide (e.1.nextHop ≠ hop)).map Prod.snd
        | .outTooBig .. => st.picked.drop (st.q.owed.length - q'.owed.length)
        | _ => st.picked }

end IpLayerAcceptance.Runs
