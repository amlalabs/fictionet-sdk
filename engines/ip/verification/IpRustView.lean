import IpEngineSpec
import FictionetEngineIp
import Queue
import Deque
import Entropy

/-! # What the translated engine's state means in the spec

`conf c Q S F H` is the spec's `IpSpec.Config` that the Rust configuration `c`
describes, for an engine of `Q` queue rows, `S` reassembly rows, `F` fragment
rows in all and `H` history rows; the table capacities are those rows.
The address sets are the listed rows; IPv6 groups add all-nodes and every own address's
solicited-node group (RFC 4291 2.8), which every host joins.

`Rel bytes s m` relates a translated state `s` to a spec `Machine` `m`: the
clock, settings and error credits are the same numbers, each queue and table
holds exactly the spec list's items in order (each item read through its
view; a linked table through its chain, reassembly fragments in arrival
order), every linked table is well formed, nothing is left in the spec's internal ICMP work lists, and the
storage count is the spec's `Machine.storage`, and the spec state fits the
budget and the tables (`Machine.Fits`).

`bytes : B → List U8` reads the caller's buffers; nothing here assumes how
they are stored. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

/-! ## Octets and addresses -/

def octet (b : U8) : UInt8 := UInt8.ofBitVec b.bv

def octets (xs : List U8) : List UInt8 := xs.map octet

def a4 (x : U32) : List UInt8 := FictionetSpec.Ip.natBytes 4 x.val

def a16 (x : U128) : List UInt8 := FictionetSpec.Ip.natBytes 16 x.val

def addr : fictionet_core.net.header.Address → List UInt8
  | .V4 x => a4 x
  | .V6 x => a16 x

def isV6 : fictionet_core.net.header.Address → Bool
  | .V4 _ => false
  | .V6 _ => true

def optAddr : Option fictionet_core.net.header.Address → Option (List UInt8)
  | some a => some (addr a)
  | none => none

/-- The octets of a range of a buffer. -/
def held {B : Type} (bytes : B → List U8) (h : types.Held B) : List UInt8 :=
  octets (((bytes h.buf).drop h.span.start.val).take (h.span.end.val - h.span.start.val))

/-! ## The configuration -/

/-- The listed items of a configuration list: its first `len`, at most eight. -/
def listed {T : Type} (l : config.List T) : List T := l.items.val.take l.len.val

/-- The 13 octets of the solicited-node prefix ff02::1:ff00:0/104. -/
def solicitedPrefix : List UInt8 := [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255]

/-- Whether bit `p` of a 256-bit set is on. -/
def bit (s : config.Set256) (p : Nat) : Bool :=
  decide (p < 256) && (s.words.val.getD (p / 64) 0#u64).val / 2 ^ (p % 64) % 2 == 1

/-- Whether `a` is in an on-link prefix (a prefix of `bits` leading bits). -/
def inPrefix (a : List UInt8) (p : config.Prefix6) : Bool :=
  a.length == 16 &&
    (p.bits.val == 0 ||
      (decide (p.bits.val ≤ 128) &&
        FictionetSpec.Ip.beNat a 0 16 / 2 ^ (128 - p.bits.val) ==
          p.«prefix».val / 2 ^ (128 - p.bits.val)))

def conf (c : config.Config) (Q S F H : Usize) : IpSpec.Config where
  local4 a := (listed c.local4).any (fun l => a == a4 l.address)
  broadcast4 a := (listed c.broadcast4).any (fun x => a == a4 x)
  groups4 a := (listed c.groups4).any (fun x => a == a4 x)
  own6 a := (listed c.own6).any (fun x => a == a16 x)
  anycast6 a := (listed c.anycast6).any (fun x => a == a16 x)
  groups6 a :=
    a == [255, 1] ++ List.replicate 13 0 ++ [1] ||
    a == [255, 2] ++ List.replicate 13 0 ++ [1] ||
    (listed c.own6).any (fun x => a == solicitedPrefix ++ (a16 x).drop 13) ||
    (listed c.groups6).any (fun x => a == a16 x)
  upper4 p := bit c.upper4 p
  upper6 p := bit c.upper6 p
  upperHeader p := if p = 6 then 20 else if p = 17 ∨ p = 58 then 8 else 0
  knownOption6 p := bit c.known_option6 p
  mask4 a := BitVec.ofNat 32
    ((((listed c.local4).find? (fun l => a == a4 l.address)).map (fun l => l.mask.val)).getD 0)
  onLink6 a := (listed c.on_link6).any (inPrefix a)
  gateways4 := (listed c.gateways4).map a4
  gateways6 := (listed c.gateways6).map a16
  mtu4 := c.mtu4.val
  mtu6 := c.mtu6.val
  emtu4 := c.emtu4.val
  emtu6 := c.emtu6.val
  timeout4 := c.timeout4.val
  slots := min c.slots.val S.val
  mdl := 60000 + c.mdl_beyond_minute.val
  defaultTtl := c.default_ttl.val
  defaultHopLimit := c.default_hop_limit.val
  errorRate := c.error_rate.val
  errorBurst := c.error_burst.val
  probeInterval := c.probe_interval.val
  unreachable6 := c.unreachable6
  discover4 := c.discover4
  discover6 := c.discover6
  pmtuAge := c.pmtu_age.map (fun x => x.val)
  stateBudget := c.state_budget.val
  receivedRows := Q.val
  transmittedRows := Q.val
  outgoingRows := Q.val
  deliveredRows := Q.val
  fragmentRows := F.val
  -- RFC 6864 4.3: at most 65536 identifications are in use for one tuple, and
  -- the engine keeps that many at most (`recent_full`).
  recentRows := min H.val 65536
  pathRows := H.val
  routeRows := H.val
  failedRows := H.val
  historyRows := H.val

/-! ## Values -/

section Values

variable {B : Type} (bytes : B → List U8)

def delivery (d : engine.Delivery B) : IpSpec.Delivery :=
  { ipv6 := isV6 d.source, source := addr d.source, destination := addr d.destination
    protocol := d.protocol.val, header := held bytes d.header, specDest := optAddr d.spec_dest
    payload := held bytes d.payload, invoking := held bytes d.invoking
    reportable := d.reportable }

def control (c : engine.Control B) : IpSpec.Control :=
  { ipv6 := isV6 c.source, source := addr c.source, destination := addr c.destination
    hopLimit := c.hop_limit.val, fragmentHeader := c.fragment_header
    header := held bytes c.header, specDest := optAddr c.spec_dest
    bytes := held bytes c.bytes }

/-- The semantic message of a received ICMP or ICMPv6 message's octets. -/
def message (ipv6 : Bool) (b : List UInt8) : IpSpec.IcmpMessage :=
  if ipv6 then .v6 (IpSpec.icmp6Message b) else .v4 (IpSpec.icmp4Message b)

def send (r : engine.Send B) : IpSpec.Send :=
  { ipv6 := isV6 r.destination, source := addr r.source, destination := addr r.destination
    protocol := r.protocol.val, tos := r.tos.val, hopLimit := r.hop_limit.map (fun v => v.val)
    dontFragment := r.dont_fragment, options := held bytes r.options, payload := held bytes r.payload
    receiverLimit := r.receiver_limit.map (fun v => v.val), initializing := r.initializing }

def output : engine.Output B → IpSpec.Output
  | .Ipsec d => .ipsec (delivery bytes d)
  | .Deliver d _ => .deliver (delivery bytes d)
  | .Icmp c => .icmp (control bytes c)
  | .IcmpUser c => .icmpUser (control bytes c) (message (isV6 c.source) (held bytes c.bytes))
  | .Neighbor c => .neighbor (control bytes c)
  | .TransportError e =>
      .transportError ⟨control bytes e.control, e.protocol.val, held bytes e.original_header,
        held bytes e.quoted, message (isV6 e.control.source) (held bytes e.control.bytes)⟩
  | .PathMtuChanged n =>
      .pathMtuChanged (isV6 n.destination) (addr n.source) (addr n.destination) n.tos.val n.mtu.val
  | .PathMtuProbeDue n =>
      .pathMtuProbeDue (isV6 n.destination) (addr n.source) (addr n.destination) n.tos.val n.mtu.val
  | .RouteChanged d t g => .routeChanged (isV6 d) (addr d) t.val (addr g)
  | .Refused r => .refused (send bytes r)
  | .RefusedSetting v => .refusedSetting v.val
  | .Sizes r s => .sizes r.val s.val
  | .Source a => .source (optAddr a)

/-- The octets of a frame: the headers the engine wrote, then its body. -/
def frameBytes (f : engine.Frame B) : List UInt8 :=
  octets (f.head.val.take f.head_len.val) ++ held bytes f.body

def frame (f : engine.Frame B) : IpSpec.Frame := ⟨addr f.next_hop, frameBytes bytes f⟩

/-- An outgoing message's semantic value: its octets as the protocol reads
them (type, code, a zero checksum, the four octets after it, the data). -/
def outgoing (o : engine.IcmpOutgoing B) : IpSpec.IcmpOutgoing :=
  { source := addr o.source, destination := addr o.destination, tos := o.tos.val
    hopLimit := o.hop_limit.val, options := held bytes o.options
    message := message (isV6 o.destination)
      ([octet o.message.kind, octet o.message.code, 0, 0] ++
        FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data)
    fragment := o.fragment }

def key : engine.Key → IpSpec.Key
  | .V4 s d p i => .v4 (a4 s) (a4 d) p.val i.val
  | .V6 s d i => .v6 (a16 s) (a16 d) i.val

def fragment (f : engine.Fragment B) : IpSpec.Fragment :=
  { start := f.start.val, bytes := held bytes f.data, more := f.more, ecn := f.ecn.val }

def zero (z : engine.Zero B) : IpSpec.Zero :=
  { header := (held bytes z.header).set z.next_header_field.val (octet z.next_header)
    nextHeaderField := z.next_header_field.val, nextHeader := z.next_header.val
    invoking := held bytes z.invoking, reportable := z.reportable, linkGroup := z.link_group }

end Values

/-! ## Tables -/

/-- A row table holds `xs`, oldest first: `len` rows taken, then empty rows. -/
def RowsHolds {T : Type} {N : Usize} (r : types.Rows T N) (xs : List T) : Prop :=
  r.len.val = xs.length ∧ xs.length ≤ N.val ∧
    ∀ k, k < N.val → r.rows.val[k]? = some (xs[k]?)


/-! ### Linked rows

A `Links` table keeps each item in a row that never moves; chains of rows
give the order. `chainRows l n row` is the `n` rows from `row` along `next`,
and `chainEnd l n row` the row number after them (at or past `N`: no row). -/

/-- The row number every chain ends at, and every unlinked row points to. -/
def endRow : Nat := 4294967295

theorem end_val : types.END.val = endRow := by
  unfold types.END endRow
  rfl

def nextOf {T : Type} {N : Usize} (l : types.Links T N) (row : Nat) : Nat :=
  (l.next.val.getD row types.END).val

def prevOf {T : Type} {N : Usize} (l : types.Links T N) (row : Nat) : Nat :=
  (l.prev.val.getD row types.END).val

def chainRows {T : Type} {N : Usize} (l : types.Links T N) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, row => row :: chainRows l n (nextOf l row)

def chainEnd {T : Type} {N : Usize} (l : types.Links T N) : Nat → Nat → Nat
  | 0, row => row
  | n + 1, row => chainEnd l n (nextOf l row)

/-- The rows of chain `c`, first to last. -/
def rowsOf {T : Type} {N : Usize} (l : types.Links T N) (c : types.Chain) : List Nat :=
  chainRows l c.len.val c.head.val

/-- The free rows, most recently freed first. -/
def freeRows {T : Type} {N : Usize} (l : types.Links T N) : List Nat :=
  chainRows l (l.fresh.val - l.len.val) l.free.val

/-- Chain `c` of `l` holds `xs`, first to last: its rows hold the items, the
row after the last is no row, the tail is the last row (no row when empty),
and each row's `prev` is the row before it (no row for the first). -/
structure ChainHolds {T : Type} {N : Usize} (l : types.Links T N) (c : types.Chain)
    (xs : List T) : Prop where
  length : c.len.val = xs.length
  items : ∀ k (hk : k < xs.length), ∃ r, (rowsOf l c)[k]? = some r ∧
    l.items.val[r]? = some (some xs[k])
  ends : N.val ≤ chainEnd l c.len.val c.head.val
  tail : (rowsOf l c).getLast? = some c.tail.val ∨ (rowsOf l c = [] ∧ N.val ≤ c.tail.val)
  first : ∀ r ∈ (rowsOf l c).head?, N.val ≤ prevOf l r
  prev : ∀ k (hk : k + 1 < (rowsOf l c).length),
    prevOf l ((rowsOf l c)[k + 1]) = (rowsOf l c)[k]

/-- The whole table is well formed for the chains `cs`: the chains are
disjoint, the held rows are exactly their rows, the count is theirs, rows at
or past `fresh` were never used, and the free list runs through the other
used rows and then ends. -/
structure LinksOk {T : Type} {N : Usize} (l : types.Links T N) (cs : List types.Chain) :
    Prop where
  fresh : l.fresh.val ≤ N.val
  disjoint : (cs.flatMap (rowsOf l)).Nodup
  count : l.len.val = (cs.map (fun c => c.len.val)).sum
  held : ∀ r, r < N.val →
    ((∃ x, l.items.val[r]? = some (some x)) ↔ r ∈ cs.flatMap (rowsOf l))
  below : ∀ r ∈ cs.flatMap (rowsOf l), r < l.fresh.val
  unused : ∀ r, l.fresh.val ≤ r → r < N.val → l.items.val[r]? = some none
  freeDistinct : (freeRows l).Nodup
  freeUsed : ∀ r ∈ freeRows l, r < l.fresh.val ∧ l.items.val[r]? = some none
  freeEnds : N.val ≤ chainEnd l (l.fresh.val - l.len.val) l.free.val
  lenFresh : l.len.val ≤ l.fresh.val

section State

variable {B : Type} (bytes : B → List U8)

def path (e : engine.PathMtu) : IpSpec.PathMtu :=
  { ipv6 := isV6 e.destination, source := addr e.source, destination := addr e.destination
    tos := e.tos.val, mtu := e.mtu.val, lastError := e.last_error.map (fun t => t.val)
    lastIncrease := e.last_increase.map (fun t => t.val)
    lastProbe := e.last_probe.map (fun t => t.val)
    probeMtu := e.probe_mtu.map (fun t => t.val) }

def route (r : engine.Route) : IpSpec.Route :=
  ⟨isV6 r.destination, addr r.destination, r.tos.val, addr r.gateway⟩

/-- A reassembly whose fragments, in arrival order, are `gs`. -/
def slot (r : engine.Reassembly B) (gs : List (engine.Fragment B)) :
    IpSpec.Key × IpSpec.Reassembly :=
  (key r.key, { first := r.first.val, fragments := gs.map (fragment bytes)
                last := r.last.map (fun n => n.val), zero := r.zero.map (zero bytes)
                abandoned := r.abandoned })

/-- A reassembly's fragments `fs`, held along its chain, are sorted by where
they start; numbered by `arrival` they are `gs`, the spec's list, whose
storage the reassembly's `held` counts; and the reassembly is `e`. -/
def Arranged (r : engine.Reassembly B) (fs : List (engine.Fragment B))
    (e : IpSpec.Key × IpSpec.Reassembly) : Prop :=
  fs.Pairwise (fun a b => a.start.val ≤ b.start.val) ∧
    ∃ gs : List (engine.Fragment B), gs.Perm fs ∧
      (∀ k (hk : k < gs.length), (gs[k]).arrival.val = k) ∧
      r.held.val = IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)) ∧
      e = slot bytes r gs

/-- The octets a kept sent packet holds. -/
def sentBytes (p : engine.Sent B) : List UInt8 :=
  octets (p.head.val.take p.head_len.val) ++ held bytes p.body

/-! ### Ranges inside their buffers

Every range the engine keeps lies inside its buffer, so its length
(`Held::len`, what the engine charges) is the count of octets it holds. -/

/-- A range lies inside its buffer. -/
def HeldIn (h : types.Held B) : Prop :=
  h.span.start.val ≤ h.span.end.val ∧ h.span.end.val ≤ (bytes h.buf).length

def DeliveryIn (d : engine.Delivery B) : Prop :=
  HeldIn bytes d.header ∧ HeldIn bytes d.payload ∧ HeldIn bytes d.invoking

def ControlIn (c : engine.Control B) : Prop := HeldIn bytes c.header ∧ HeldIn bytes c.bytes

def SendIn (r : engine.Send B) : Prop := HeldIn bytes r.options ∧ HeldIn bytes r.payload

def OutputIn : engine.Output B → Prop
  | .Ipsec d => DeliveryIn bytes d
  | .Deliver d _ => DeliveryIn bytes d
  | .Icmp c => ControlIn bytes c
  | .IcmpUser c => ControlIn bytes c
  | .Neighbor c => ControlIn bytes c
  | .TransportError e =>
      ControlIn bytes e.control ∧ HeldIn bytes e.original_header ∧ HeldIn bytes e.quoted
  | .Refused r => SendIn bytes r
  | _ => True

def FrameIn (f : engine.Frame B) : Prop := f.head_len.val ≤ 72 ∧ HeldIn bytes f.body

/-- The largest draft the engine asks for: a refused ICMP message (its
8-octet header and its data, `OutgoingIn`). An ICMPv6 Echo Reply keeps the
whole data of its request (RFC 4443 4.2), and a request carried in a
jumbogram holds up to 2 ^ 32 - 1 octets after its IPv6 header (RFC 2675,
the 32-bit Jumbo Payload Length), so the reply's message is at most that.
The reply goes out on the link only when it fits EMTU_S, at most the
configured link MTU (`emitIcmp6`); with no route it goes back up refused,
whole (`emitIcmpNoRoute`), and that refusal is the draft. Every other draft
is smaller: a reassembled IPv6 packet (40 + 65535, RFC 8200 4.5), a
reassembled IPv4 datagram (at most 65535), a kept sent prefix (at most
1232), a stamped header (at most 60). -/
def maxDraft : Nat := 2 ^ 32 - 1

/-- The ICMP types the engine queues: for IPv4 Echo Reply (0), Destination
Unreachable (3), Time Exceeded (11) and Parameter Problem (12) (RFC 792,
RFC 1122 3.2.2); for IPv6 Destination Unreachable (1), Packet Too Big (2),
Time Exceeded (3), Parameter Problem (4) and Echo Reply (129) (RFC 4443 3
and 4). -/
def QueuedKind (ipv6 : Bool) (kind : Nat) : Prop :=
  if ipv6 then kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 129
  else kind = 0 ∨ kind = 3 ∨ kind = 11 ∨ kind = 12

/-- The second word of a waiting message keeps the octets RFC 792 and
RFC 4443 reserve at zero (`IpSpec.IcmpEncoded`): all four for an IPv4
Destination Unreachable other than Fragmentation Needed (code 4, whose
low 16 bits are the next-hop MTU, RFC 1191 4), a Time Exceeded, and an
ICMPv6 Destination Unreachable or Time Exceeded; the last three of an IPv4
Parameter Problem (its first is the pointer). An ICMPv6 Packet Too Big has
code 0 (RFC 4443 3.2). -/
def RestOk (ipv6 : Bool) (kind code rest : Nat) : Prop :=
  if ipv6 then (kind = 2 → code = 0) ∧ (kind = 1 ∨ kind = 3 → rest = 0)
  else (kind = 3 → if code = 4 then rest < 65536 else rest = 0) ∧ (kind = 11 → rest = 0) ∧
    (kind = 12 → rest % 16777216 = 0)

/-- A waiting ICMP message's ranges lie in their buffers; its type is one
the engine queues (`QueuedKind`) and its second word keeps the reserved
octets zero (`RestOk`); its source and destination are of one family; and
its header and data fit a draft (`maxDraft`, the most the engine asks the
buffer type for), so a refusal can hand the encoded message up. Every step
that queues a message proves these. -/
def OutgoingIn (o : engine.IcmpOutgoing B) : Prop :=
  HeldIn bytes o.options ∧ HeldIn bytes o.message.data ∧
    QueuedKind (isV6 o.destination) o.message.kind.val ∧
    RestOk (isV6 o.destination) o.message.kind.val o.message.code.val o.message.rest.val ∧
    isV6 o.source = isV6 o.destination ∧
    8 + (held bytes o.message.data).length ≤ maxDraft

def FragmentIn (f : engine.Fragment B) : Prop := HeldIn bytes f.data

def ReassemblyIn (r : engine.Reassembly B) : Prop :=
  ∀ z, r.zero = some z → HeldIn bytes z.header ∧ HeldIn bytes z.invoking

def SentIn (p : engine.Sent B) : Prop := p.head_len.val ≤ 72 ∧ HeldIn bytes p.body

/-! ### Delivery handles

A delivery is handed up with a handle: its row in the delivery table and its
serial. The engine gives each delivery the next serial and counts on, so no
two deliveries share one. -/

/-- The serial row `row` of the delivery table carries. -/
def serialOf {Q S F H : Usize} (s : engine.Ip B Q S F H) (row : Nat) : Nat :=
  (s.serials.val.getD row 0#u64).val

/-- The row a handle names: the handle's row, when it holds a delivery of the
delivery chain and carries the handle's serial. -/
def Names {Q S F H : Usize} (s : engine.Ip B Q S F H) (h : engine.Handle) (row : Nat) : Prop :=
  row ∈ rowsOf s.delivered s.delivered_chain ∧ row = h.row.val ∧ serialOf s row = h.serial.val

/-- The row `row` of the delivery table holds a delivery that reads as `d`:
the same addresses, protocol and verdict, and ranges holding the same
octets. The engine keeps each delivery and hands up a clone of it (`engine.rs`,
`take_received`), and a clone of a buffer is a buffer with the same octets
(`BufferLaws.clone`), not the same value. -/
def HoldsAs {Q S F H : Usize} (s : engine.Ip B Q S F H) (row : Nat) (d : engine.Delivery B) :
    Prop :=
  ∃ d', s.delivered.items.val[row]? = some (some d') ∧ delivery bytes d' = delivery bytes d

/-- A handle in the upper queue is fresh: its serial is below the next one,
so no later delivery gets it, and the row it names, if any, holds the
delivery it came with (it names none once that delivery is released). -/
def HandleFresh {Q S F H : Usize} (s : engine.Ip B Q S F H) : engine.Output B → Prop
  | .Deliver d h => h.serial.val < s.next_serial.val ∧ ∀ row, Names s h row → HoldsAs bytes s row d
  | _ => True

/-- A delivery at issue: the state right after the step that queues
`Deliver d h` has the handle fresh and naming its own row, which then holds
`d`. The step that queues a delivery states this of it. `Rel` carries only
`HandleFresh` for the queue: the caller may release a delivery by its handle
before it takes the `Deliver` (the handle is a row and a counted serial), and
the queued output then names nothing. -/
def HandleIssued {Q S F H : Usize} (s : engine.Ip B Q S F H) : engine.Output B → Prop
  | .Deliver d h => HandleFresh bytes s (.Deliver d h) ∧ Names s h h.row.val
  | _ => True

/-! ### The upper queue

The engine keeps each delivery once (`receive.rs`, `deliver`). The upper
queue holds small items (`engine.Pending`): a delivery's handle, or `Out`
for the next of the other outputs, which wait in `outputs`. A delivery waits
in the row of the delivery table its handle names; once the transport
releases it (it may do so before it takes it), the row goes and the
delivery waits in the parking slot of its serial (`engine.parking`) until
it is taken. Deliveries enter and leave the queue in the order of their
serials, so the waiting ones are the serials from `handed` up to
`next_serial`, one after another: fewer than `Q`, so no two share a slot. -/

/-- `Names` over the delivery table's fields. -/
def NamesIn {Q : Usize} (l : types.Links (engine.Delivery B) Q) (c : types.Chain)
    (serials : Array U64 Q) (h : engine.Handle) (row : Nat) : Prop :=
  row ∈ rowsOf l c ∧ row = h.row.val ∧ (serials.val.getD row 0#u64).val = h.serial.val

theorem names_iff {Q S F H : Usize} (s : engine.Ip B Q S F H) (h : engine.Handle) (row : Nat) :
    Names s h row ↔ NamesIn s.delivered s.delivered_chain s.serials h row := Iff.rfl

/-- The parking slot of a serial among `rows` slots (`engine.parking`). -/
def slotOf (serial rows : Nat) : Nat := if rows = 0 then 0 else serial % rows

/-- A handle reads as the delivery `d`, in a table `l` with chain `c`,
serials `serials` and parking slots `parked`: `d` is in the row the handle
names, or, when no row of the chain carries the handle's serial (it was
released), in the parking slot of its serial. -/
def HandleReads {Q : Usize} (l : types.Links (engine.Delivery B) Q) (c : types.Chain)
    (serials : Array U64 Q) (parked : Array (Option (engine.Delivery B)) Q) (h : engine.Handle)
    (d : engine.Delivery B) : Prop :=
  (NamesIn l c serials h h.row.val ∧ l.items.val[h.row.val]? = some (some d)) ∨
    ((∀ row ∈ rowsOf l c, (serials.val.getD row 0#u64).val ≠ h.serial.val) ∧
      parked.val[slotOf h.serial.val Q.val]? = some (some d))

/-- The queue items `ts` and the other outputs `os` read as the outputs `xs`,
oldest first: `Out` is the next of `os`; a handle is the delivery it reads
as (`HandleReads`). -/
inductive Resolves {Q : Usize} (l : types.Links (engine.Delivery B) Q) (c : types.Chain)
    (serials : Array U64 Q) (parked : Array (Option (engine.Delivery B)) Q) :
    List engine.Pending → List (engine.Output B) → List (engine.Output B) → Prop
  | nil : Resolves l c serials parked [] [] []
  | out {ts os xs} (o : engine.Output B) : Resolves l c serials parked ts os xs →
      Resolves l c serials parked (.Out :: ts) (o :: os) (o :: xs)
  | deliver {ts os xs} (h : engine.Handle) (d : engine.Delivery B) :
      HandleReads l c serials parked h d → Resolves l c serials parked ts os xs →
      Resolves l c serials parked (.Deliver h :: ts) os (.Deliver d h :: xs)

/-- The serials of the deliveries among queue items, in order. -/
def tagSerials : List engine.Pending → List Nat
  | [] => []
  | .Deliver h :: ts => h.serial.val :: tagSerials ts
  | .Out :: ts => tagSerials ts

/-- The upper queue reads as the outputs `xs`, oldest first (`Resolves`);
the deliveries waiting in it are the serials from `handed` to
`next_serial`, in order; each outstanding delivery's row keeps its storage
(`charges`, what a take or a release frees); and no two outstanding
deliveries carry one serial. -/
def Upper {Q S F H : Usize} (s : engine.Ip B Q S F H) (xs : List (engine.Output B)) : Prop :=
  ∃ ts os, QueueProofs.Holds s.received ts ∧ QueueProofs.Holds s.outputs os ∧
    Resolves s.delivered s.delivered_chain s.serials s.parked ts os xs ∧
    s.handed.val ≤ s.next_serial.val ∧
    tagSerials ts = List.range' s.handed.val (s.next_serial.val - s.handed.val) ∧
    (∀ row ∈ rowsOf s.delivered s.delivered_chain, ∀ d,
      s.delivered.items.val[row]? = some (some d) →
        (s.charges.val.getD row 0#u64).val = 1 + (delivery bytes d).storage) ∧
    ((rowsOf s.delivered s.delivered_chain).map (fun row => (s.serials.val.getD row 0#u64).val)).Nodup

/-- A step from `s` to `s'` keeps every handle issued before it, in both
directions. The next serial never goes down. A handle with an earlier serial
names after the step only a row it named before, holding the same delivery.
And a handle with an earlier serial that names a row before the step names
it still after, or names nothing at all after (the step emptied that row, the
only way a delivery leaves the table). Both directions compose
(`HandlesKept.trans`): once a handle names nothing, the backward direction
keeps it naming nothing, so a later delivery in the same row is never
named by it. -/
def HandlesKept {Q S F H : Usize} (s s' : engine.Ip B Q S F H) : Prop :=
  s.next_serial.val ≤ s'.next_serial.val ∧
    (∀ h row, h.serial.val < s.next_serial.val → Names s' h row →
      Names s h row ∧ s'.delivered.items.val[row]? = s.delivered.items.val[row]?) ∧
    ∀ h row, h.serial.val < s.next_serial.val → Names s h row →
      Names s' h row ∨ ∀ row', ¬ Names s' h row'

theorem HandlesKept.refl {Q S F H : Usize} (s : engine.Ip B Q S F H) : HandlesKept s s :=
  ⟨le_refl _, fun _ _ _ n => ⟨n, rfl⟩, fun _ _ _ n => .inl n⟩

/-- Handles kept over two runs are kept over both. -/
theorem HandlesKept.trans {Q S F H : Usize} {s s1 s2 : engine.Ip B Q S F H}
    (k1 : HandlesKept s s1) (k2 : HandlesKept s1 s2) : HandlesKept s s2 := by
  obtain ⟨n1, b1, f1⟩ := k1
  obtain ⟨n2, b2, f2⟩ := k2
  refine ⟨le_trans n1 n2, fun h row lt n => ?_, fun h row lt n => ?_⟩
  · obtain ⟨m1, e2⟩ := b2 h row (lt_of_lt_of_le lt n1) n
    obtain ⟨m0, e1⟩ := b1 h row lt m1
    exact ⟨m0, e2.trans e1⟩
  · rcases f1 h row lt n with m1 | gone
    · exact f2 h row (lt_of_lt_of_le lt n1) m1
    · exact .inr fun row' n2 => gone row' (b2 h row' (lt_of_lt_of_le lt n1) n2).1

/-- A step that leaves the delivery table, its chain, the serials and the
next serial as they were keeps every handle. -/
theorem HandlesKept.of_same {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    (d : s'.delivered = s.delivered) (c : s'.delivered_chain = s.delivered_chain)
    (r : s'.serials = s.serials) (n : s'.next_serial = s.next_serial) : HandlesKept s s' := by
  refine ⟨by rw [n], fun h row _ nm => ?_, fun h row _ nm => .inl ?_⟩
  · unfold Names serialOf at nm ⊢
    rw [d, c, r] at nm
    exact ⟨nm, by rw [d]⟩
  · unfold Names serialOf at nm ⊢
    rw [d, c, r]
    exact nm

/-- A handle handed up with delivery `d` names, after any run of steps that
keep handles, a row holding `d` or no row at all. -/
theorem HandlesKept.names {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {d : engine.Delivery B}
    {h : engine.Handle} (fresh : HandleFresh bytes s (.Deliver d h)) (kept : HandlesKept s s')
    (row : Nat) (n : Names s' h row) : HoldsAs bytes s' row d := by
  obtain ⟨lt, holds⟩ := fresh
  obtain ⟨n0, e⟩ := kept.2.1 h row lt n
  unfold HoldsAs
  rw [e]
  exact holds row n0

/-- A handle from its issue on, across any run of steps that keep handles:
it names its own row, which holds the delivery it came with, or it names
nothing (that delivery was released). -/
theorem HandlesKept.issued {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    {d : engine.Delivery B} {h : engine.Handle} (issued : HandleIssued bytes s (.Deliver d h))
    (kept : HandlesKept s s') :
    (Names s' h h.row.val ∧ HoldsAs bytes s' h.row.val d) ∨ ∀ row, ¬ Names s' h row := by
  obtain ⟨fresh, n⟩ := issued
  rcases kept.2.2 h _ fresh.1 n with n' | gone
  · exact .inl ⟨n', kept.names bytes fresh _ n'⟩
  · exact .inr gone

/-- How one step changes the delivery chain: it keeps the chain and may add
rows after it (a delivery is queued), or it takes out exactly one row (a
release or a Port Unreachable); every row the chain keeps holds the same
item after. -/
def ChainStep {Q S F H : Usize} (s s' : engine.Ip B Q S F H) : Prop :=
  ((∃ new, rowsOf s'.delivered s'.delivered_chain = rowsOf s.delivered s.delivered_chain ++ new) ∨
    ∃ k, k < (rowsOf s.delivered s.delivered_chain).length ∧
      rowsOf s'.delivered s'.delivered_chain = (rowsOf s.delivered s.delivered_chain).eraseIdx k) ∧
    ∀ y ∈ rowsOf s.delivered s.delivered_chain, y ∈ rowsOf s'.delivered s'.delivered_chain →
      s'.delivered.items.val[y]? = s.delivered.items.val[y]?

/-- One step keeps handles (`HandlesKept`); for every handle, whatever its
serial, a row it names before the step it names still after, unless the step
emptied that row (`items[row] = some none`, the only way a delivery leaves
the table); and the delivery chain changes only as `ChainStep` allows. Every
step theorem concludes this of its own step. Unlike the last clause of
`HandlesKept`, the second clause does not compose (a later step may put a
new delivery in the emptied row); runs compose through `CallRun`. -/
def HandlesStep {Q S F H : Usize} (s s' : engine.Ip B Q S F H) : Prop :=
  HandlesKept s s' ∧
    (∀ h row, Names s h row → Names s' h row ∨ s'.delivered.items.val[row]? = some none) ∧
    ChainStep s s'

theorem ChainStep.of_same {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    (d : s'.delivered = s.delivered) (c : s'.delivered_chain = s.delivered_chain) :
    ChainStep s s' := by
  refine ⟨.inl ⟨[], ?_⟩, fun y _ _ => by rw [d]⟩
  rw [d, c, List.append_nil]

theorem HandlesStep.refl {Q S F H : Usize} (s : engine.Ip B Q S F H) : HandlesStep s s :=
  ⟨HandlesKept.refl s, fun _ _ n => .inl n, ChainStep.of_same rfl rfl⟩

/-- A step that leaves the delivery table, its chain, the serials and the
next serial as they were is a handle step. -/
theorem HandlesStep.of_same {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    (d : s'.delivered = s.delivered) (c : s'.delivered_chain = s.delivered_chain)
    (r : s'.serials = s.serials) (n : s'.next_serial = s.next_serial) : HandlesStep s s' := by
  refine ⟨HandlesKept.of_same d c r n, fun h row nm => .inl ?_, ChainStep.of_same d c⟩
  unfold Names serialOf at nm ⊢
  rw [d, c, r]
  exact nm

/-- The Identification of an IPv4 key; none for an IPv6 one. -/
def v4Id : engine.Key → Option Nat
  | .V4 _ _ _ id => some id.val
  | .V6 _ _ _ => none

/-- The bucket of an IPv4 key's Identification (`id_row`, `id_lane`): row `id % h`,
lane `(id / h) % 16`; none for an IPv6 key. -/
def v4Bucket (h : Nat) : engine.Key → Option (Nat × Nat)
  | .V4 _ _ _ id => some (id.val % h, (id.val / h) % 16)
  | .V6 _ _ _ => none

/-- The serial stamped on bucket `(r, l)`. -/
def stampAt {H : Usize} (st : engine.IdStamps H) (r l : Nat) : Nat :=
  match st.last.val[r]? with
  | some a => (a.val.getD l 0#u16).val
  | none => 0

/-- `st` stamps the history `xs` (`id_stamps`): for each bucket some IPv4
row of `xs` holds, the newest such row `j` is `xs.length - j` rows back from
the next serial, modulo 2^16. -/
def IdsStamped {H : Usize} (st : engine.IdStamps H) (xs : List engine.Recent) : Prop :=
  ∀ j (hj : j < xs.length) r l, v4Bucket H.val xs[j].key = some (r, l) →
    (∀ k (hk : k < xs.length), j < k → v4Bucket H.val xs[k].key ≠ some (r, l)) →
    (st.next.val + 65536 - stampAt st r l) % 65536 = (xs.length - j) % 65536

/-- The history holds `xs`, oldest first, and `id_stamps` stamps them. -/
def RecentHolds {Q S F H : Usize} (s : engine.Ip B Q S F H) (xs : List engine.Recent) : Prop :=
  DequeProofs.Holds s.recent xs ∧ IdsStamped s.id_stamps xs

/-- Any stamps stamp the empty history. -/
theorem idsStamped_nil {H : Usize} (st : engine.IdStamps H) : IdsStamped st [] :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

/-- A recent Identification as the spec holds it: its key and the time its
lifetime `life` (one MDL) ends, in Nat. -/
def recentRow (life : Nat) (e : engine.Recent) : IpSpec.Key × Nat :=
  (key e.key, e.at.val + life)

/-- A kept sent packet as the spec holds it: the octets kept and the time
its lifetime `life` (two MDLs) ends, in Nat. -/
def sentRow (bytes : B → List U8) (life : Nat) (p : engine.Sent B) : IpSpec.SentPacket :=
  ⟨p.ipv6, sentBytes bytes p, p.at.val + life⟩

/-- The translated state `s` is the spec state `m`. Besides the values, it
carries what every step proof reads: each kept range lies inside its buffer;
the recent Identifications and the sent history expire in the order they
are held (the engine expires from the front only); reassemblies have
distinct keys; every delivery handle in the upper queue is fresh
(`HandleFresh`); the route cache has at most one entry per family,
destination and TOS, and the Path MTU table one per path. No bound on the
clock: the engine never adds to a time (`engine.passed`), so every 64-bit
clock is related. -/
structure Rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop where
  now : m.now = s.now.val
  ttl : m.ttl = s.ttl.val
  hopLimit : m.hopLimit = s.hop_limit.val
  errorCredit : m.errorCredit = s.error_credit.val
  errorSendCredit : m.errorSendCredit = s.error_send_credit.val
  /-- Every row number fits a handle and lies below `END`. -/
  sizes : Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow
  received : ∃ xs, Upper bytes s xs ∧ m.received = xs.map (output bytes) ∧
    (∀ o ∈ xs, OutputIn bytes o) ∧ ∀ o ∈ xs, HandleFresh bytes s o
  transmitted : ∃ xs, QueueProofs.Holds s.transmitted xs ∧
    m.transmitted = xs.map (frame bytes) ∧ ∀ f ∈ xs, FrameIn bytes f
  icmp : ∃ xs, DequeProofs.Holds s.icmp xs ∧ m.icmpTransmitted = xs.map (outgoing bytes) ∧
    ∀ o ∈ xs, OutgoingIn bytes o
  delivered : LinksOk s.delivered [s.delivered_chain] ∧
    ∃ xs, ChainHolds s.delivered s.delivered_chain xs ∧ m.delivered = xs.map (delivery bytes) ∧
      ∀ d ∈ xs, DeliveryIn bytes d
  slots : LinksOk s.slots [s.slot_chain] ∧
    ∃ xs, ChainHolds s.slots s.slot_chain xs ∧
      LinksOk s.fragments (xs.map (fun r => r.fragments)) ∧
      List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
        Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs m.slots ∧
      ∀ r ∈ xs, ReassemblyIn bytes r
  /-- Each recent Identification keeps the time it was taken (`at`, at or
  before the clock) and is the spec's row expiring one MDL later, in the
  order taken. -/
  recent : ∃ xs, RecentHolds s xs ∧
    m.recent = xs.map (recentRow (conf s.config Q S F H).mdl) ∧
    xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ ∀ e ∈ xs, e.at.val ≤ s.now.val
  /-- Each kept sent packet keeps the time it was sent (at or before the
  clock) and is the spec's packet expiring two MDLs later, in the order
  sent. -/
  sent : ∃ xs, DequeProofs.Holds s.sent xs ∧
    m.sent = xs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
    xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ xs, SentIn bytes p) ∧
    ∀ p ∈ xs, p.at.val ≤ s.now.val
  paths : ∃ xs, RowsHolds s.paths xs ∧ m.pathMtu = xs.map path
  routes : ∃ xs, RowsHolds s.routes xs ∧ m.routes = xs.map route
  failed : ∃ xs, RowsHolds s.failed xs ∧ m.failed = xs.map (fun g => (isV6 g, addr g))
  controls : m.controls = []
  errors : m.errors = []
  storage : m.storage = s.storage.val
  fits : m.Fits (conf s.config Q S F H)
  /-- Reassemblies have distinct keys (the spec proves every step keeps it). -/
  distinct : IpSpec.SlotsDistinct m
  /-- At most one route cache entry per family, destination and TOS. -/
  oneRoute : (m.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup
  /-- At most one Path MTU estimate per path. -/
  onePath : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup
  /-- Every Path MTU estimate is for a path whose two addresses are of one
  family (the engine's `path_on` reads the family from either). -/
  pathFamily : ∀ e ∈ m.pathMtu, e.source.length = e.destination.length
  /-- Every route cache entry's gateway is an address of the entry's family
  (a default of that family, a Redirect's gateway, `RedirectValid`). The
  engine marks a failed gateway with the gateway's own family, the spec
  (`Machine.markFailed`) with the entry's. -/
  routeFamily : ∀ r ∈ m.routes, r.gateway.length = if r.ipv6 then 16 else 4
  /-- A gateway is marked failed at most once (`Machine.markFailed` drops
  the old mark before adding the new one): the engine's room check for a
  new mark counts one old mark at most. -/
  oneFailed : m.failed.Nodup
  /-- Every reassembly started at or before the clock and is not yet due
  (`IpSpec.Fresh`; every transition keeps it, `transition_fresh`). -/
  freshSlots : IpSpec.Fresh (conf s.config Q S F H) m
  /-- Every kept offset-zero fragment holds its fixed header
  (`IpSpec.ZeroHasHeader`): a reassembly's Time Exceeded can name its
  source. -/
  zeroHeaders : ∀ e ∈ m.slots, IpSpec.ZeroHasHeader e
  /-- The configuration is valid: the constructor checks it
  (`config::valid`, `checks_valid`) and no step changes it. -/
  valid : (conf s.config Q S F H).Valid
  /-- Every outstanding delivery carries a serial already handed out, below
  the next one: a handle with a serial not yet issued names nothing. -/
  issued : ∀ row ∈ rowsOf s.delivered s.delivered_chain, serialOf s row < s.next_serial.val
  /-- The IPv4 Identification stream is the core ChaCha20 stream, well
  formed (`EntropyProofs.Inv`), seeded with the configuration's `id_seed`.
  Its spec view, `EntropyProofs.view s.ids`, is the stream `IpSpec.IdDrawn`
  draws from (RFC 7739 5, `IpIdentification.lean`); `fresh_id_spec`
  (`IpRustIds.lean`) proves `fresh_id` makes that choice. -/
  ids : EntropyProofs.Inv EntropySpec.Generator.chacha20 () s.ids ∧
    (EntropyProofs.view s.ids).seed = EntropyProofs.seedOf s.config.id_seed

/-- The one hypothesis on the trusted world: the caller's buffer type
(`src/buffer.rs`). `bytes` reads a buffer and `draft` a buffer being
filled. Reading gives the buffer's octets; a clone holds the same octets; a
new draft of `n` octets, for `n` up to `maxDraft`, is `n` zeros (the
allocator is asked for nothing larger, so it need provide nothing larger);
a write inside a draft sets exactly the octets written; sealing (`finish`)
gives a buffer of the draft's octets. -/
structure BufferLaws {Draft : Type} (inst : buffer.Buffer B Draft)
    (draft : Draft → List U8) : Prop where
  read : ∀ b, ∃ sl, inst.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok sl ∧ sl.val = bytes b
  clone : ∀ b, ∃ b', inst.corecloneCloneInst.clone b = ok b' ∧ bytes b' = bytes b
  fresh : ∀ n : Usize, n.val ≤ maxDraft → ∃ d, inst.draft n = ok d ∧
    draft d = List.replicate n.val 0#u8
  write : ∀ d (at_ : Usize) (xs : Slice U8), at_.val + xs.length ≤ (draft d).length →
    ∃ d', inst.write d at_ xs = ok d' ∧
      draft d' = (draft d).take at_.val ++ xs.val ++ (draft d).drop (at_.val + xs.length)
  finish : ∀ d, ∃ b, inst.«seal» d = ok b ∧ bytes b = draft d

/-! ## Runs of engine calls

The caller drives the engine through four entry points: `step` with a
message, the two drains and `emit_icmp`. A run is a chain of calls the
engine took, each related to an admitted spec step. A call the engine
refuses leaves it as it was (every step theorem says so), so a run need not
list it. -/

/-- A call into the engine. -/
inductive Call (B : Type) where
  | step (message : engine.Message B)
  | takeReceived
  | takeTransmitted
  | emitIcmp

/-- The engine state after a call. -/
def Call.next {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) : Call B → Result (engine.Ip B Q S F H)
  | .step message => do let r ← engine.Ip.step inst s message; ok r.2
  | .takeReceived => do let r ← engine.Ip.take_received inst s; ok r.2
  | .takeTransmitted => do let r ← engine.Ip.take_transmitted inst s; ok r.2
  | .emitIcmp => do let r ← send.Ip.emit_icmp inst s; ok r.2

/-- One call the engine took from `a`, to `b`, and the spec step it makes:
the spec admits `message` from `ma`, related to `a`, to `mb`, related to `b`;
the configuration is kept and so is every handle. -/
structure CallStep {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) (call : Call B)
    (message : IpSpec.Message) (a : engine.Ip B Q S F H) (ma : IpSpec.Machine)
    (b : engine.Ip B Q S F H) (mb : IpSpec.Machine) : Prop where
  runs : call.next inst a = ok b
  config : b.config = a.config
  before : Rel bytes a ma
  after : Rel bytes b mb
  admitted : IpSpec.Admitted (conf a.config Q S F H) ma message mb
  handles : HandlesStep a b

/-- A run of calls the engine took, each a `CallStep`. -/
inductive CallRun {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) :
    engine.Ip B Q S F H → IpSpec.Machine → engine.Ip B Q S F H → IpSpec.Machine → Prop
  | refl (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) : CallRun inst s m s m
  | step {a ma b mb c mc} (call : Call B) (message : IpSpec.Message)
      (now : CallStep bytes inst call message a ma b mb) (rest : CallRun inst b mb c mc) :
      CallRun inst a ma c mc

/-- A run keeps handles. -/
theorem CallRun.kept {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s : engine.Ip B Q S F H} {m : IpSpec.Machine} {s' : engine.Ip B Q S F H} {m' : IpSpec.Machine}
    (run : CallRun bytes inst s m s' m') : HandlesKept s s' := by
  induction run with
  | refl s _ _ => exact HandlesKept.refl s
  | step _ _ now _ ih => exact now.handles.1.trans ih

/-- Runs compose. -/
theorem CallRun.trans {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s1 s2 : engine.Ip B Q S F H} {m m1 m2 : IpSpec.Machine}
    (r1 : CallRun bytes inst s m s1 m1) (r2 : CallRun bytes inst s1 m1 s2 m2) :
    CallRun bytes inst s m s2 m2 := by
  induction r1 with
  | refl _ _ _ => exact r2
  | step call message now _ ih => exact .step call message now (ih r2)

/-- The state a run ends in is related to the spec state it ends in. -/
theorem CallRun.rel {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m m' : IpSpec.Machine}
    (run : CallRun bytes inst s m s' m') : Rel bytes s' m' := by
  induction run with
  | refl _ _ rel => exact rel
  | step _ _ _ _ ih => exact ih

/-- A handle with an earlier serial that names its row, which holds `d`, at
the start of a run and names nothing at its end: some call of the run
emptied that row while the handle named it and it held `d`. -/
theorem CallRun.emptied {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s0 s : engine.Ip B Q S F H} {m0 m : IpSpec.Machine}
    {d : engine.Delivery B} {h : engine.Handle} (run : CallRun bytes inst s0 m0 s m)
    (lt : h.serial.val < s0.next_serial.val) (n0 : Names s0 h h.row.val)
    (item : s0.delivered.items.val[h.row.val]? = some (some d))
    (gone : ∀ row, ¬ Names s h row) :
    ∃ a ma b mb call message, CallRun bytes inst s0 m0 a ma ∧
      CallStep bytes inst call message a ma b mb ∧ CallRun bytes inst b mb s m ∧
      Names a h h.row.val ∧ a.delivered.items.val[h.row.val]? = some (some d) ∧
      b.delivered.items.val[h.row.val]? = some none := by
  induction run with
  | refl s1 m1 rel => exact absurd n0 (gone _)
  | @step s1 m1 s2 m2 s3 m3 call message now rest ih =>
    rcases now.handles.2.1 h _ n0 with n2 | empty
    · have back := now.handles.1.2.1 h _ lt n2
      obtain ⟨a, ma, b, mb, c, msg, ra, sab, rb, na, ia, ib⟩ :=
        ih (lt_of_lt_of_le lt now.handles.1.1) n2 (by rw [back.2]; exact item) gone
      exact ⟨a, ma, b, mb, c, msg, .step call message now ra, sab, rb, na, ia, ib⟩
    · exact ⟨s1, m1, s2, m2, call, message, .refl s1 m1 now.before, now, rest, n0, item, empty⟩

/-! ## The two step shapes

Every step theorem has one of these shapes (`IpRustStep.lean`). -/

/-- The two sides of an upper message: taken gives an admitted spec step to
a related state; not taken leaves the engine as it was, and the spec admits
no step from the related state. Either way every handle is kept. -/
def UpperStep {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (message : IpSpec.Message) (r : Bool) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧ HandlesStep s s' ∧
    if r = true then
      ∃ m', IpSpec.Admitted (conf s.config Q S F H) m message m' ∧ Rel bytes s' m'
    else s' = s ∧ ¬ ∃ m', IpSpec.Admitted (conf s.config Q S F H) m message m'

/-- A lower message is always taken: the spec admits it (as an accepted
transition, or as a congestion drop when no result fits) to a related
state, and every handle is kept. -/
def LowerStep {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (message : IpSpec.Message) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧ HandlesStep s s' ∧
    ∃ m', IpSpec.Admitted (conf s.config Q S F H) m message m' ∧ Rel bytes s' m'

theorem Rel.room {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) : s.storage.val ≤ s.config.state_budget.val := by
  have h := rel.fits.1
  rw [rel.storage] at h
  exact h

end State

/-! ## The upper queue's items

What `Upper` gives the steps: the queue's length is the outputs' count, an
output other than a delivery goes last through `hand_up`, and the readings
of the items carry over a change of the delivery table that keeps the rows
they name. -/

section Upper

variable {B : Type} (bytes : B → List U8)

theorem Resolves.length {Q : Usize} {l : types.Links (engine.Delivery B) Q} {c : types.Chain}
    {sr : Array U64 Q} {p : Array (Option (engine.Delivery B)) Q} {ts os xs}
    (r : Resolves l c sr p ts os xs) : ts.length = xs.length := by
  induction r with
  | nil => rfl
  | out _ _ ih => simp [ih]
  | deliver _ _ _ _ ih => simp [ih]

theorem Resolves.outs_le {Q : Usize} {l : types.Links (engine.Delivery B) Q} {c : types.Chain}
    {sr : Array U64 Q} {p : Array (Option (engine.Delivery B)) Q} {ts os xs}
    (r : Resolves l c sr p ts os xs) : os.length ≤ ts.length := by
  induction r with
  | nil => simp
  | out _ _ ih => simp; omega
  | deliver _ _ _ _ ih => simp; omega

/-- An `Out` item and its output, last. -/
theorem Resolves.snoc_out {Q : Usize} {l : types.Links (engine.Delivery B) Q} {c : types.Chain}
    {sr : Array U64 Q} {p : Array (Option (engine.Delivery B)) Q} {ts os xs}
    (r : Resolves l c sr p ts os xs) (o : engine.Output B) :
    Resolves l c sr p (ts ++ [.Out]) (os ++ [o]) (xs ++ [o]) := by
  induction r with
  | nil => exact .out o .nil
  | out o' _ ih => exact .out o' ih
  | deliver h d rd _ ih => exact .deliver h d rd ih

/-- A delivery item last. -/
theorem Resolves.snoc_deliver {Q : Usize} {l : types.Links (engine.Delivery B) Q}
    {c : types.Chain} {sr : Array U64 Q} {p : Array (Option (engine.Delivery B)) Q} {ts os xs}
    (r : Resolves l c sr p ts os xs) (h : engine.Handle) (d : engine.Delivery B)
    (rd : HandleReads l c sr p h d) :
    Resolves l c sr p (ts ++ [.Deliver h]) os (xs ++ [.Deliver d h]) := by
  induction r with
  | nil => exact .deliver h d rd .nil
  | out o' _ ih => exact .out o' ih
  | deliver h' d' rd' _ ih => exact .deliver h' d' rd' ih

/-- The readings carry over to another table, chain, serials and parking
slots when every handle among the items keeps the delivery it reads as. -/
theorem Resolves.transfer {Q : Usize} {l l' : types.Links (engine.Delivery B) Q}
    {c c' : types.Chain} {sr sr' : Array U64 Q} {p p' : Array (Option (engine.Delivery B)) Q}
    {ts os xs} (r : Resolves l c sr p ts os xs)
    (keep : ∀ σ ∈ tagSerials ts, ∀ (g : engine.Handle) d, g.serial.val = σ →
      HandleReads l c sr p g d → HandleReads l' c' sr' p' g d) :
    Resolves l' c' sr' p' ts os xs := by
  induction r with
  | nil => exact .nil
  | out o _ ih => exact .out o (ih fun σ hm g d e => keep σ (by simpa [tagSerials] using hm) g d e)
  | deliver h d rd _ ih =>
    refine .deliver h d (keep h.serial.val (by simp [tagSerials]) h d rfl rd)
      (ih fun σ hm g d' e => ?_)
    exact keep σ (by simp [tagSerials, hm]) g d' e

/-- Two serials fewer than `q` apart have different parking slots. -/
theorem slotOf_ne {a b q : Nat} (lt : a < b) (win : b < a + q) : slotOf a q ≠ slotOf b q := by
  intro e
  have q0 : q ≠ 0 := by omega
  simp only [slotOf, q0, ↓reduceIte] at e
  have z := Nat.sub_mod_eq_zero_of_mod_eq e.symm
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero z)
  omega

theorem slotOf_lt {a q : Nat} (q0 : 0 < q) : slotOf a q < q := by
  simp only [slotOf, show q ≠ 0 by omega, ↓reduceIte]
  exact Nat.mod_lt a q0

theorem tagSerials_append (ts us : List engine.Pending) :
    tagSerials (ts ++ us) = tagSerials ts ++ tagSerials us := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [tagSerials, ih]

/-- The upper queue holds as many items as there are outputs. -/
theorem Upper.len {Q S F H : Usize} {s : engine.Ip B Q S F H} {xs : List (engine.Output B)}
    (up : Upper bytes s xs) : s.received.len.val = xs.length := by
  obtain ⟨ts, os, ht, -, res, -⟩ := up
  rw [ht.1, res.length]

theorem Upper.length_le {Q S F H : Usize} {s : engine.Ip B Q S F H} {xs : List (engine.Output B)}
    (up : Upper bytes s xs) : xs.length ≤ Q.val := by
  obtain ⟨ts, os, ht, -, res, -⟩ := up
  rw [← res.length]
  exact ht.2.1

/-- `Upper` reads only the two queues, the delivery table and the delivery
counters: a state that keeps those reads as the other does. -/
theorem Upper.of_fields {Q S F H : Usize} {s : engine.Ip B Q S F H} (s' : engine.Ip B Q S F H)
    {xs : List (engine.Output B)} (up : Upper bytes s xs)
    (h1 : s'.received = s.received) (h2 : s'.outputs = s.outputs)
    (h3 : s'.delivered = s.delivered) (h4 : s'.delivered_chain = s.delivered_chain)
    (h5 : s'.serials = s.serials) (h6 : s'.parked = s.parked) (h7 : s'.handed = s.handed)
    (h8 : s'.next_serial = s.next_serial) (h9 : s'.charges = s.charges) :
    Upper bytes s' xs := by
  unfold Upper at up ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact up

/-- `Queue::len` of the upper queue: the count of outputs. -/
theorem Upper.len_spec {Q S F H : Usize} (s : engine.Ip B Q S F H) (xs : List (engine.Output B))
    (up : Upper bytes s xs) :
    ∃ n, fictionet_core.queue.Queue.impl.len s.received = ok n ∧ n.val = xs.length :=
  ⟨s.received.len, rfl, Upper.len bytes up⟩

/-- `hand_up`: with a row free, the output goes last and nothing but the two
queues changes; with the queue full, nothing changes. -/
theorem hand_up_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List (engine.Output B)) (up : Upper bytes s xs)
    (o : engine.Output B) :
    ∃ r s', engine.Ip.hand_up inst s o = ok (r, s') ∧
      ((xs.length < Q.val ∧ r = true ∧
          (∃ q q', s' = { s with received := q, outputs := q' }) ∧ Upper bytes s' (xs ++ [o])) ∨
        (Q.val ≤ xs.length ∧ r = false ∧ s' = s)) := by
  obtain ⟨ts, os, ht, ho, res, hle, ser, ch, nd⟩ := up
  have tl := res.length
  have ol := res.outs_le
  unfold engine.Ip.hand_up
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.received ts ht
  rw [hn, bind_ok]
  by_cases full : n ≥ Q
  · simp only [full, ↓reduceIte]
    have := (UScalar.le_equiv _ _).mp full
    exact ⟨false, s, rfl, .inr ⟨by omega, rfl, rfl⟩⟩
  have lt : ts.length < Q.val := by
    have : ¬ Q.val ≤ n.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [full, ↓reduceIte]
  obtain ⟨r1, q1, hp1, c1⟩ := QueueProofs.push_spec s.outputs os ho o
  rcases c1 with ⟨_, rfl, ho'⟩ | ⟨bad, -, -⟩
  · obtain ⟨r2, q2, hp2, c2⟩ := QueueProofs.push_spec s.received ts ht .Out
    rcases c2 with ⟨_, rfl, ht'⟩ | ⟨bad, -, -⟩
    · simp only [hp1, hp2, bind_ok]
      refine ⟨true, _, rfl, .inl ⟨by omega, rfl, ⟨_, _, rfl⟩, ?_⟩⟩
      refine ⟨ts ++ [.Out], os ++ [o], ht', ho', res.snoc_out o, hle, ?_, ch, nd⟩
      rw [tagSerials_append]
      simpa [tagSerials] using ser
    · omega
  · omega

end Upper

end IpRust
