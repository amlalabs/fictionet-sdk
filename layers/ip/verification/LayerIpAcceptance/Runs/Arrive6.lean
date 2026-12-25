import RfcFormIpHost

/-! An IPv6 packet that arrives: silence has a reason, named here with its RFC sentence or as the
host's choice. An event about a packet is allowed only when the packet is one of its kind. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- The walk of the packet's headers in order (RFC 8200 4). -/
abbrev walked (cfg : HostConfig) (p : List UInt8) : Walk := walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true

/-- The packet is not for this host, or not from a node on its link. -/
def Elsewhere6 (cfg : HostConfig) (loopback : Bool) (p : List UInt8) : Prop :=
  ¬ Addressed6 cfg p ∨ (loopback = false ∧ interfaceLocal6 (destination6 p) = true)

/-- An options header on the way to where processing stops breaks a limit on options before an option of it stops processing: more
than eight options that are no padding, or the limits on padding (`optionLimitStop`; RFC 8504 5.3: "the default value SHOULD be set
to 8", "If a packet is received and the number of destination or hop-by-hop options exceeds the limit, then the packet SHOULD be
silently discarded"). A jumbogram stops at a Fragment header, which is an error (RFC 2675 3). `fuel` as in `walk`. -/
def overPadded (cfg : HostConfig) (p : List UInt8) : Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _ => false
  | fuel + 1, nh, position, first =>
      let bound := if first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone then p.length else limit6 p
      let next := byteAt p position
      let size := 8 + 8 * byteAt p (position + 1)
      if (nh = 0 ∧ first = true) ∨ nh = 60 then
        if bound < position + size then false
        else match options cfg p (multicast6 (destination6 p)) (nh == 0) (size - 2) (position + 2) (position + size) with
          | .discard => (optionLimitStop 8 (position + 2) 0 0 (slice p (position + 2) (size - 2))).isSome
          | .ok => overPadded cfg p fuel next (position + size) false
          | _ => false
      else if nh = 43 then
        if bound < position + size ∨ byteAt p (position + 3) ≠ 0 then false
        else overPadded cfg p fuel next (position + size) false
      else if nh = 44 then
        if 65535 < payloadLength6 p ∨ limit6 p < position + 8 ∨ be16 p (position + 2) / 8 ≠ 0 ∨ be16 p (position + 2) % 2 ≠ 0 then false
        else overPadded cfg p fuel next (position + 8) false
      else false

/-- The packet breaks the limits on padding before anything else stops it. -/
def OverPadded6 (cfg : HostConfig) (p : List UInt8) : Prop := overPadded cfg p (p.length + 1) (byteAt p 6) 40 true = true

/-- The error `e` ends the processing of the packet: one of RFC 8200 that a node must act on, or a first fragment without all the
headers. A malformed AH or ESP is none: the host does not read them. -/
def Stops6 (cfg : HostConfig) (p : List UInt8) (e : Ipv6Error) : Prop :=
  Ipv6HasError (protocolConfig6 cfg) p e ∧ (e.mandatory = true ∨ e = .firstFragmentIncomplete) ∧
    e ≠ .truncated ∧ e ≠ .badVersion ∧ ∀ at_, e ≠ .ipsecMalformed at_

/-- Whatever the packet is, the host drops it in silence: no whole packet, elsewhere, nothing in it, padding,
or 2^32 octets and no error on the way: a packet with one is discarded for the error, whatever its length. -/
def Dropped6 (cfg : HostConfig) (loopback : Bool) (p : List UInt8) : Prop :=
  Ipv6HasError (protocolConfig6 cfg) p .truncated ∨ Ipv6HasError (protocolConfig6 cfg) p .badVersion ∨
    Elsewhere6 cfg loopback p ∨ OverPadded6 cfg p ∨ walked cfg p = .noNext ∨ (2 ^ 32 ≤ limit6 p ∧ ∀ e, ¬ Stops6 cfg p e)

/-- The octets of data a reassembly has room for: the slot's, or what the host says it can receive. -/
def room6 (cfg : HostConfig) (q : State) : Nat := q.reassembly_data4.getD (cfg.emtu6 - 40)

/-- The only reasons to drop a fragment that `.frag6` could take, at the clock `now`; its Fragment header is at `position`. -/
def FragDrop6 (cfg : HostConfig) (q : State) (now : Nat) (p : List UInt8) (position : Nat) : Prop :=
  let g := piece6 p (limit6 p) position
  g.bytes = [] ∨ 128 < position ∨ (room6 cfg q < g.finish ∧ 1500 < 40 + g.finish) ∨
    ((∀ e ∈ q.reasm, e.1 ≠ .v6 (source6 p) (destination6 p) (fragId p position)) ∧ q.slots ≤ q.reasm.length ∧
      ∀ e ∈ q.reasm, now < e.2.deadline)

/-- A Next Header the host does not recognize, where a message can point to it. AH and ESP are such: the host has no IPsec. It tells the
source: "it should discard the packet and send an ICMP Parameter Problem message to the source of the packet" (RFC 8200 4). Linux does
too (`ip6_protocol_deliver_rcu`). -/
def Unrecognized6 (e : Ipv6Error) : Prop := ∃ at_ < 2 ^ 32, e = .nextHeaderUnrecognized at_

/-- An error ends the processing of the packet, and the RFC lets the host send no message about it (`AllowedReport`): "discard the
packet" for an option of action 01 (RFC 8200 4.2), or a report that is only a SHOULD (RFC 4443 3.4), but for `Unrecognized6`. -/
def NeedsNoMessage6 (cfg : HostConfig) (p : List UInt8) : Prop :=
  ∃ e, Stops6 cfg p e ∧ e.AllowedReport (multicast6 (destination6 p)) .silent ∧ ¬ Unrecognized6 e

/-- The host is silent about the packet `p`: it is dropped whatever it is, it has an error that needs no message,
or it is a fragment with a reason to drop it. -/
def Silent6 (cfg : HostConfig) (q : State) (now : Nat) (p : List UInt8) : Prop :=
  Dropped6 cfg q.loopback p ∨ NeedsNoMessage6 cfg p ∨
    ∃ position field, walked cfg p = .fragment position field ∧ Queueable cfg p (limit6 p) position ∧ FragDrop6 cfg q now p position

/-- The packet is a whole Echo Request to this host (RFC 4443 4.1). -/
def EchoRequest6 (cfg : HostConfig) (p : List UInt8) : Prop :=
  ∃ position, walked cfg p = .upper 58 position ∧ WellFormed6 p ∧
    let m := slice p position (limit6 p - position)
    (∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) m e) ∧ ∃ c id sq data, icmp6Meaning m = some (.echoRequest c id sq data)

/-- The only reasons for no Echo Reply to `p`: "Every node MUST implement an ICMPv6 Echo responder function that receives Echo Requests
and originates corresponding Echo Replies" (RFC 4443 4.2); one to a group "SHOULD be sent" too. `hop`: the path of the reply has a
first hop. `most`: the longest packet it takes. The reply is as long as the packet from its ICMPv6 header on, and 40 octets. -/
def EchoDrop6 (cfg : HostConfig) (q : State) (hop : Prop) (most : Nat) (p : List UInt8) : Prop :=
  q.ring ≤ q.owed.length ∨ source6 p = List.replicate 16 0 ∨ loopback6 (source6 p) = true ∨ ¬ hop ∨
    (∃ position, walked cfg p = .upper 58 position ∧ most < 40 + (limit6 p - position)) ∨
    (multicast6 (destination6 p) = true ∧ ¬ ∃ a, (nodeAddresses cfg).ownUnicast a)

/-- The ring of owed messages is full and `p` asks for one: it is an Echo Request, or has an error that ends its processing. The host
has no place to write the message, and lets the packet go. -/
def Unroomed6 (cfg : HostConfig) (q : State) (p : List UInt8) : Prop :=
  q.ring ≤ q.owed.length ∧ (EchoRequest6 cfg p ∨ ∃ e, Stops6 cfg p e)

/-- The only reasons to drop the reassembly `r`: CE with Not-ECT, two ends, more than 65,535 octets, or `Unroomed6` of the packet
it makes. -/
def ReasmDrop6 (cfg : HostConfig) (q : State) (r : Reassembly) : Prop :=
  (¬ ∃ code, ReassemblyEcn r.fragments code) ∨
    (∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish) ∨
    (∃ n z, Finished r n z ∧ (65535 < z.header.length - 40 + n ∨
      ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧ Unroomed6 cfg q (rebuildEcn6 z body code)))

/-- `q` without the reassembly `k`. -/
def released (q : State) (k : Key) : State :=
  { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := if q.held = some k then none else q.held }

/-- What the event says of the packet that arrived, or of the reassembly that came to its end, holds of it. Silence is for `Mended6`,
but for a fragment dropped for a full table: that needs a reason of `Silent6`. `hop`,
`most`: of the path of an Echo Reply, as in `EchoDrop6`. -/
def Told6 (cfg : HostConfig) (q : State) (now : Nat) (hop : Prop) (most : Nat) : Ev → Prop
  | .recv6 _ _ .none | .completeReasm6 _ _ _ .none => False
  | .dropFull6 _ p _ => Silent6 cfg q now p
  | .recv6 p _ _ | .completeReasm6 _ p _ _ => ¬ Dropped6 cfg q.loopback p
  | .reject6 _ p _ e _ | .completeReasmReject6 _ _ p _ e _ => ¬ Dropped6 cfg q.loopback p ∧ Stops6 cfg p e
  | .icmp6 _ p _ _ _ owe | .completeReasmIcmp6 _ _ p _ _ _ owe =>
      ¬ Dropped6 cfg q.loopback p ∧ (EchoRequest6 cfg p → (owe = [] ↔ EchoDrop6 cfg q hop most p))
  | .frag6 _ p _ position _ => ¬ Dropped6 cfg q.loopback p ∧ ¬ FragDrop6 cfg q now p position
  | .completeReasmFrag6 _ k p _ position _ => ¬ Dropped6 cfg q.loopback p ∧ ¬ FragDrop6 cfg (released q k) now p position
  | .dropReasm6 k => ∃ r, (k, r) ∈ q.reasm ∧ ReasmDrop6 cfg q r
  | _ => True

/-- The reassembly `k` is complete, and `full` is the packet it makes, whose first fragment came as `group` says (as in
`Whole.Step`'s `.completeReasm6`). -/
def Completed6 (q : State) (k : Key) (full : List UInt8) (group : Bool) : Prop :=
  ∃ r n z body code, (k, r) ∈ q.reasm ∧ (∃ s d i, k = .v6 s d i) ∧ r.abandoned = false ∧ ¬ r.TooLong ∧ Finished r n z ∧
    Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧ full = rebuildEcn6 z body code ∧ group = z.linkGroup

/-- An ESP or AH header ends the walk of `p`, and the packet is handed up as one of that protocol, with the record `received6`. -/
def IpsecUp6 (cfg : HostConfig) (q : State) (p : List UInt8) (group : Bool) (protocol : Nat) (d : Received) : Prop :=
  ¬ Dropped6 cfg q.loopback p ∧ (protocol = 50 ∨ protocol = 51) ∧ ∃ position spec interfaces, Accepted6 cfg p protocol position ∧
    SpecDest cfg true (destination6 p) spec ∧ InterfaceAddresses cfg true interfaces ∧
    d = received6 cfg p position group spec interfaces

/-- The events `Whole.Step` has no rule for, or a wrong one, and what they do.
* Silence: `Step` asks `Recv6 .. .none`. That allows it for any fragment and any error, and refuses it for a whole packet with too
  much padding or to an interface-local group.
* `Unroomed6`: `Step` has the packet wait, and no event for a host that lets it go.
* ESP and AH: `Recv6` leaves them to an IPsec this host does not have. They are handed up as any protocol, and no transport takes
  them. -/
def Mended6 (cfg : HostConfig) (q : State) (now : Nat) : Ev → State → Prop
  | .recv6 p _ .none, q' => q' = q ∧ Silent6 cfg q now p
  | .completeReasm6 k full group .none, q' => q' = released q k ∧ Completed6 q k full group ∧ Silent6 cfg (released q k) now full
  | .icmp6 _ p _ out _ owe, q' => q' = q ∧ out = .none ∧ owe = [] ∧ ¬ Dropped6 cfg q.loopback p ∧ EchoRequest6 cfg p ∧ Unroomed6 cfg q p
  | .reject6 _ p _ e owe, q' => q' = q ∧ owe = none ∧ ¬ Dropped6 cfg q.loopback p ∧ Stops6 cfg p e ∧ Unroomed6 cfg q p
  | .recv6 p group (.transport protocol d), q' => q' = q ∧ IpsecUp6 cfg q p group protocol d
  | .completeReasm6 k full group (.transport protocol d), q' =>
      q' = released q k ∧ Completed6 q k full group ∧ IpsecUp6 cfg q full group protocol d
  | _, _ => False

/-- The step of the host for a packet that arrived, over the state of `Whole.Step`, at the clock `now`. -/
def ArriveStep6 (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat) (hop : Prop) (most : Nat) (ev : Ev) (q' : State) : Prop :=
  (Step cfg ch q ev q' ∧ Told6 cfg q now hop most ev) ∨ Mended6 cfg q now ev q'

/-- Silence about an arriving packet has a reason. -/
theorem silence {cfg : HostConfig} {ch : Choices} {q q' : State} {now most : Nat} {hop : Prop} {p : List UInt8} {group : Bool}
    (step : ArriveStep6 cfg ch q now hop most (.recv6 p group .none) q') : Silent6 cfg q now p :=
  step.elim (fun h => h.2.elim) (·.2)

/-- Silence about a fragment that could be taken has a reason of `FragDrop6`. -/
theorem fragment_silence {cfg : HostConfig} {ch : Choices} {q q' : State} {now most position field : Nat} {hop : Prop} {p : List UInt8}
    {group : Bool} (step : ArriveStep6 cfg ch q now hop most (.recv6 p group .none) q')
    (fragment : walked cfg p = .fragment position field) (taken : ¬ Dropped6 cfg q.loopback p)
    (whole : ∀ e, ¬ Stops6 cfg p e) : FragDrop6 cfg q now p position := by
  obtain h | ⟨e, stops, _⟩ | ⟨position', field', walk, _, drop⟩ := silence step
  · exact absurd h taken
  · exact absurd stops (whole e)
  · rw [fragment] at walk; cases walk; exact drop

/-- Silence about any other packet has a reason of `Dropped6`, or an error that needs no message. -/
theorem other_silence {cfg : HostConfig} {ch : Choices} {q q' : State} {now most : Nat} {hop : Prop} {p : List UInt8} {group : Bool}
    (step : ArriveStep6 cfg ch q now hop most (.recv6 p group .none) q')
    (other : ∀ position field, walked cfg p ≠ .fragment position field) : Dropped6 cfg q.loopback p ∨ NeedsNoMessage6 cfg p :=
  (silence step).imp_right (·.resolve_right fun ⟨_, _, walk, _⟩ => other _ _ walk)

/-- A completed reassembly goes in silence only when the packet it makes would, had it come whole. -/
theorem reassembly_silence {cfg : HostConfig} {ch : Choices} {q q' : State} {now most : Nat} {hop : Prop} {k : Key} {full : List UInt8}
    {group : Bool} (step : ArriveStep6 cfg ch q now hop most (.completeReasm6 k full group .none) q') :
    Silent6 cfg (released q k) now full :=
  step.elim (fun h => h.2.elim) (·.2.2)

end IpLayerAcceptance.Runs
