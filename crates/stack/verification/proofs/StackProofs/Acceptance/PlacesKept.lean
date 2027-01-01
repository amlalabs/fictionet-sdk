import StackProofs.Acceptance.Sent

/-! # A pair that a packet waits for keeps its place until the packet has gone

Link may drop a pair of its ARP table at any time (`.forget`, `rfc/link/DEVIATIONS.md`, "Bounded ARP table"). Since it asked for
the address less than a second ago, `NoRequestYet` then excuses the packet for that hop, and the next answer may be dropped the
same way. So a host could ask once a second, have an answer each time, and never send: "The link layer SHOULD save (rather than
discard) at least one (the latest) packet of each set of packets destined to the same unresolved IP address, and transmit the
saved packet when the address has been resolved" (RFC 1122 2.3.2.2).

`LeftBehind` refuses that of a neighbor by IPv6. `LeftAt` says the same of both, by the octets of the hop, and holds wherever
`LeftBehind` does (`LeftBehind.at_hop`). Another station may still have the place of a pair that this host did not ask for: no
request went for it, so the host has to ask at once, and it must keep the answer. Linux keeps the packets with the entry
(`arp_queue`) and sends them as the answer is read (`neigh_update`, net/core/neighbour.c, v6.12). -/

set_option autoImplicit false

namespace StackAccept

open TcpProtoSpec

noncomputable section

variable (o : Offsets) (s : Settings) (r : Records) (g : Program)

/-- `before` ends with an ARP packet of a station other than `hop` that had no pair, which may take the place of a pair: "If
Merge_flag is false, add the triplet" (RFC 826, Packet Reception). That the table was full is not asked: the lookup of an address
whose request has not gone yet holds a place too, and stands in no record of Link. -/
def TakenByPeer (before : List LinkEvent) (hop : List UInt8) : Prop :=
  ∃ earlier b f t chk p, before = earlier ++ [.rule (.station (.arp b f t chk p))] ∧ p.spa ≠ hop ∧
    LinkNow s { r with linkLog := r.linkLog ++ earlier } fun q => ∀ row ∈ q.state.arp.table, row.1.spa ≠ p.spa

/-- Link's own lookup of the IPv4 hop `hop` is open, or ended without an answer at the time `now` itself, when the answer may be
among the frames still to be read. -/
def LookupOpen (q : _root_.Link.Calls.State) (now : Nat) (hop : List UInt8) : Prop :=
  0 < tries q hop ∨ (hop, min (2 ^ 64 - 1) (now + s.link.unreachableMs)) ∈ q.failed4

/-- The pair that Link has of the IPv4 hop `hop` came as the answer to its own lookup, and Link had it ever since. -/
def Resolved (hop : List UInt8) : Prop :=
  ∃ earlier b f t chk p later, r.linkLog = earlier ++ .rule (.station (.arp b f t chk p)) :: later ∧ p.spa = hop ∧
    (LinkNow s { r with linkLog := earlier } fun q => LookupOpen s q.state t hop) ∧
    ∀ part, part <+: later → LinkNow s { r with linkLog := earlier ++ .rule (.station (.arp b f t chk p)) :: part } fun q =>
      ∃ row ∈ q.state.arp.table, row.1.spa = hop

/-- In the poll that adds `more` to `r`, Link dropped the pair of the IPv4 hop `hop`, which was in date. The packet of another
station may take the place of a pair, but not of one that this host resolved (`rfc/link/DEVIATIONS.md`, "Bounded ARP table"). -/
def Dropped (more : Records) (hop : List UInt8) : Prop :=
  ∃ before entry at_ after, more.linkLog = before ++ .rule (.station (.forget entry at_)) :: after ∧ entry.spa = hop ∧
    (LinkNow s { r with linkLog := r.linkLog ++ before } fun q => q.state.arp.clock < at_.merged + s.link.station.timeout) ∧
    (TakenByPeer s r before hop → Resolved s { r with linkLog := r.linkLog ++ before } hop)

/-- Link gave up the link address of `hop` in the poll. -/
def GaveUpAt (more : Records) (hop : List UInt8) : Prop :=
  Dropped s r more hop ∨ ∃ a : _root_.Link.Nd.Ip6, a.toList = hop ∧ GaveUp s r more a

/-- A packet went to `hop` in the poll. -/
def SentAt (more : Records) (hop : List UInt8) : Prop :=
  (hop.length = 4 ∧ ∃ f wire, .rule (.station (.send f wire)) ∈ more.linkLog ∧ f.nextHop = hop) ∨
    ∃ a : _root_.Link.Nd.Ip6, a.toList = hop ∧ SentTo more a

/-- A packet of `who` went in the poll, as `Went` has it. -/
def WentAt (more : Records) (hop : List UInt8) : Sender → Prop
  | .syn _ | .datagram _ => False
  | .reset _ => SentAt more hop
  | .connection nm => ∃ m n, m < n ∧ ConnectionNow o s r nm (fun _ log => (txs (proj (entries log))).length = m) ∧
      ConnectionNow o s (r.and more) nm fun _ log => (txs (proj (entries log))).length = n

/-- Link gave up the link address of `hop` in the poll, `who` had a packet for `hop` before it and has one after it, and none went. A
packet that may go by another hop too may wait for that one. -/
structure LeftAt (more : Records) (addressing : fictionet_stack.iface.Addressing) (now : Nat) (hop : List UInt8) (who : Sender) :
    Prop where
  gave : GaveUpAt s r more hop
  before : Wants o s r g addressing now hop who
  still : Wants o s (r.and more) g addressing now hop who
  noOther : ∀ other, Wants o s (r.and more) g addressing now other who → other = hop
  none_ : ¬ WentAt o s r more hop who

/-- The two duties of a poll, in the place of `PollDoes.answered` and `PollDoes.answeredMessage`. The second is that of IP's own
messages: when Link gave up `hop`, there was a time in the poll at which the first message owed, if any, was not for it. -/
structure PlacesKept (more : Records) (step : Step) : Prop where
  answered : ¬ (step.noRoom ∨ InsideFull more) → ∀ hop who, ¬ LeftAt o s r g more step.addressing (msOf step.now) hop who
  answeredMessage : ¬ step.noRoom → ∀ hop, GaveUpAt s r more hop → ∃ part, part <+: more.ipLog ∧
    IpNow s { r with ipLog := r.ipLog ++ part } fun st => ∀ f rest, st.q.owed = f :: rest → f.nextHop ≠ hop

variable {o s r g}

/-- What `LeftBehind` refuses, `LeftAt` refuses. -/
theorem LeftBehind.at_hop {more : Records} {addressing : fictionet_stack.iface.Addressing} {now : Nat} {a : _root_.Link.Nd.Ip6}
    {who : Sender} (left : LeftBehind o s r g more addressing now a who) : LeftAt o s r g more addressing now a.toList who where
  gave := .inr ⟨a, rfl, left.gave⟩
  before := left.before
  still := left.still
  noOther := left.noOther
  none_ went := left.none_ <| by
    cases who with
    | syn | datagram => exact went
    | connection => exact went
    | reset q =>
      rcases went with ⟨four, -⟩ | ⟨b, same, sent⟩
      · simp at four
      · rwa [Vector.toList_inj.mp same] at sent

end

end StackAccept
