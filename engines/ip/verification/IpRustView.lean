import IpEngineSpec
import FictionetEngineIp
import Queue

/-! # What the translated engine's state means in the spec

`conf c Q S F H` is the spec's `IpSpec.Config` that the Rust configuration `c`
describes, for an engine of `Q` queue rows, `S` reassembly rows, `F` fragment
rows per reassembly and `H` history rows; the table capacities are those rows.
The address sets are the listed rows; IPv6 groups add all-nodes and every own address's
solicited-node group (RFC 4291 2.8), which every host joins.

`Rel bytes s m` relates a translated state `s` to a spec `Machine` `m`: the
clock, settings and error credits are the same numbers, each queue and table
holds exactly the spec list's items in order (each item read through its
view), nothing is left in the spec's internal ICMP work lists, and the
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

def addr : types.Address → List UInt8
  | .V4 x => a4 x
  | .V6 x => a16 x

def isV6 : types.Address → Bool
  | .V4 _ => false
  | .V6 _ => true

def optAddr : Option types.Address → Option (List UInt8)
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
  fragmentRows := S.val * F.val
  recentRows := H.val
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
    dontFragment := r.dont_fragment, options := [], payload := held bytes r.payload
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
    hopLimit := o.hop_limit.val, options := []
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

/-- A ring holds `xs`, oldest first, laid out as core's `Queue`. -/
def FifoHolds {T : Type} {N : Usize} (f : types.Fifo T N) (xs : List T) : Prop :=
  f.len.val = xs.length ∧ xs.length ≤ N.val ∧
    ((0 < N.val → f.head.val < N.val) ∧
      ∀ k, xs.length ≤ k → k < N.val →
        f.slots.val[QueueProofs.pos N.val f.head.val k]? = some none) ∧
    ∀ k (hk : k < xs.length),
      f.slots.val[QueueProofs.pos N.val f.head.val k]? = some (some xs[k])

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

def slot {F : Usize} (r : engine.Reassembly B F) (fs : List (engine.Fragment B)) :
    IpSpec.Key × IpSpec.Reassembly :=
  (key r.key, { first := r.first.val, fragments := fs.map (fragment bytes)
                last := r.last.map (fun n => n.val), zero := r.zero.map (zero bytes)
                abandoned := r.abandoned })

/-- The translated state `s` is the spec state `m`. -/
structure Rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop where
  now : m.now = s.now.val
  ttl : m.ttl = s.ttl.val
  hopLimit : m.hopLimit = s.hop_limit.val
  errorCredit : m.errorCredit = s.error_credit.val
  errorSendCredit : m.errorSendCredit = s.error_send_credit.val
  received : ∃ xs, QueueProofs.Holds s.received xs ∧ m.received = xs.map (output bytes)
  transmitted : ∃ xs, QueueProofs.Holds s.transmitted xs ∧ m.transmitted = xs.map (frame bytes)
  icmp : ∃ xs, FifoHolds s.icmp xs ∧ m.icmpTransmitted = xs.map (outgoing bytes)
  delivered : ∃ xs, RowsHolds s.delivered xs ∧
    m.delivered = xs.map (fun d => delivery bytes d.delivery)
  slots : ∃ xs, RowsHolds s.slots xs ∧
    List.Forall₂ (fun r e => ∃ fs, RowsHolds r.fragments fs ∧ e = slot bytes r fs) xs m.slots
  recent : ∃ xs, FifoHolds s.recent xs ∧
    m.recent = xs.map (fun e : engine.Recent => (key e.key, e.expires.val))
  sent : ∃ xs, FifoHolds s.sent xs ∧
    m.sent = xs.map (fun p : engine.Sent B => ⟨p.ipv6, frameBytes bytes p.frame, p.expires.val⟩)
  paths : ∃ xs, RowsHolds s.paths xs ∧ m.pathMtu = xs.map path
  routes : ∃ xs, RowsHolds s.routes xs ∧ m.routes = xs.map route
  failed : ∃ xs, RowsHolds s.failed xs ∧ m.failed = xs.map (fun g => (isV6 g, addr g))
  controls : m.controls = []
  errors : m.errors = []
  storage : m.storage = s.storage.val
  fits : m.Fits (conf s.config Q S F H)

theorem Rel.room {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) : s.storage.val ≤ s.config.state_budget.val := by
  have h := rel.fits.1
  rw [rel.storage] at h
  exact h

end State

end IpRust
