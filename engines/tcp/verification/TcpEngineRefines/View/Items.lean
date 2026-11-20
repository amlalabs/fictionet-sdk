import TcpEngineRefines.View.Window
import TcpEngineSpec.Shell
import OctetsProofs

/-! # The items that cross the engine's boundaries, as the spec's

The engine's inputs and outputs (`types.Below`, `types.Command`,
`types.Notice`, `types.IpOutput`, and the effects `rules.Fx` staged during
an event) each stand for one spec item. This file gives that meaning, one
function per type, and the world the engine runs in (`World`): the buffer
type's views and the services, with the laws the proofs use.

Choices made here, each forced by the spec:

- A segment's options are the spec's list in the order the spec's
  `render` and `decorate` emit them: MSS, Window Scale, Timestamps, then
  SACK-Permitted or one SACK option with every block (RFC 9293 section
  3.2, RFC 7323 sections 2 and 3, RFC 2018 sections 2 and 3). The engine's
  `types.Options` holds the first of each kind and every SACK block, so an
  arrival means the spec arrival with exactly these options.
- Ports, data offset, reserved bits and checksum belong to the codec and
  the socket pair (`types.rs`). A segment means the spec segment with the
  header's defaults there. `ipOutput` sets the ports from the pair, as the
  spec's `enqueue` does.
- Delivered text (`Notice.Data`) means the spec's `.data` range with the
  octets the buffer view shows and the buffer's backing length
  (`OctetsProofs.backing`), so the spec's promise that a range owns
  exactly its octets is a fact about the buffer the world gave.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-! ## Octets -/

/-- The octets an `Octets` value holds: a range's `[start, end)` of the
buffer as `view` shows it, or a short value's first `len`. -/
def octets {B : Type} (view : B → Slice U8) : byte_stream.octets.Octets B → List UInt8
  | .Range p => (((view p.bytes).val.drop p.start.val).take (p.end.val - p.start.val)).map octet
  | .Short s => (s.octets.val.take s.len.val).map octet

/-- The spec range an `Octets` value is: its octets and its backing length. -/
def range {B : Type} (view : B → Slice U8) (o : byte_stream.octets.Octets B) :
    ByteStream.Service.Range :=
  ⟨octets view o, OctetsProofs.backing view o⟩

/-- No octets, held in place (`Short::new`). -/
def emptyShort : byte_stream.octets.Short :=
  { len := 0#usize, octets := Array.repeat 64#usize 0#u8 }

/-- A segment's payload as the `Octets` value it stands for: its one range,
or no octets. Its proofs then read it as they read any `Octets` value. -/
def payloadOctets {B : Type} (p : types.Payload B) : byte_stream.octets.Octets B :=
  match p.range with
  | some r => .Range r
  | none => .Short emptyShort

/-- A segment's text. -/
def payload {B : Type} (view : B → Slice U8) (p : types.Payload B) : List UInt8 :=
  octets view (payloadOctets p)

/-- `Payload::len` is the length of the value it stands for. -/
theorem payload_len_eq {B : Type} (inst : core.convert.AsRef B (Slice U8)) (p : types.Payload B) :
    types.Payload.len inst p = ok (OctetsProofs.length (payloadOctets p)) := by
  obtain ⟨range⟩ := p
  cases range with
  | none => rfl
  | some r => exact OctetsProofs.piece_len_spec inst r

/-- `Payload::wide_len` is that length, widened. -/
theorem payload_wide_len_eq {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (p : types.Payload B) :
    types.Payload.wide_len inst p =
      ok (UScalar.cast .U128 (OctetsProofs.length (payloadOctets p))) := by
  simp only [types.Payload.wide_len, payload_len_eq, bind_ok]

/-- `Payload::is_empty` asks whether that length is zero. -/
theorem payload_is_empty_eq {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (p : types.Payload B) :
    types.Payload.is_empty inst p =
      ok (decide (OctetsProofs.length (payloadOctets p) = 0#usize)) := by
  simp only [types.Payload.is_empty, payload_len_eq, bind_ok]

/-! ## Small values -/

/-- RFC 9293 section 3.3.2 (`TcpSpec.State`). -/
def state : types.State → TcpSpec.State
  | .Closed => .closed
  | .Pending => .pending
  | .Listen => .listen
  | .SynSent => .synSent
  | .SynReceived => .synReceived
  | .Established => .established
  | .FinWaitOne => .finWaitOne
  | .FinWaitTwo => .finWaitTwo
  | .CloseWait => .closeWait
  | .Closing => .closing
  | .LastAck => .lastAck
  | .TimeWait => .timeWait

/-- RFC 9293 sections 3.9.1 and 3.10 (`TcpSpec.Error`). -/
def error : types.Error → TcpSpec.Error
  | .Nonexistent => .nonexistent
  | .Exists => .exists
  | .Closing => .closing
  | .Resources => .resources
  | .Refused => .refused
  | .Reset => .reset
  | .Timeout => .timeout
  | .Invalid => .invalid
  | .Unspecified => .unspecified
  | .BadRemote => .badRemote

/-- RFC 9293 section 3.9.2.1: a source route's hops, in order. -/
def route (r : types.Route) : List Nat := (r.hops.val.take r.len.val).map (·.val)

/-- RFC 9293 section 3.9.2.2 (`TcpSpec.IcmpError`). -/
def icmp (e : types.IcmpError) : TcpSpec.IcmpError :=
  { ipv6 := e.ipv6, type := e.kind.val, code := e.code.val, mtu := e.mtu.map (·.val) }

/-- A wire octet as the spec's `UInt8`. -/
def byte (x : U8) : UInt8 := UInt8.ofNat x.val

/-- A wire half-word as the spec's `UInt16`. -/
def half (x : U16) : UInt16 := UInt16.ofNat x.val

/-! ## Segments -/

/-- RFC 9293 section 3.1: the control bits, numbered as
`fictionet_proto_tcp::tcp::flags` numbers them (FIN 1, SYN 2, RST 4,
PSH 8, ACK 16, URG 32, ECE 64, CWR 128). -/
def flags (f : U8) : TcpSpec.Flags :=
  { fin := f.val.testBit 0, syn := f.val.testBit 1, rst := f.val.testBit 2,
    psh := f.val.testBit 3, ack := f.val.testBit 4, urg := f.val.testBit 5,
    ece := f.val.testBit 6, cwr := f.val.testBit 7 }

/-- RFC 2018 section 3: one SACK block. -/
def sackBlock (b : types.SackBlock) : TcpSpec.SackBlock := ⟨seq b.left, seq b.right⟩

/-- The spec's option list, in the order the spec emits it. -/
def options (o : types.Options) : List TcpSpec.TcpOption :=
  (o.mss.map (fun m => TcpSpec.TcpOption.mss (half m))).toList ++
  (o.window_scale.map (fun w => TcpSpec.TcpOption.windowScale (byte w))).toList ++
  (o.timestamps.map (fun t => TcpSpec.TcpOption.timestamps (seq t.value) (seq t.echo))).toList ++
  (if o.sack_permitted then [TcpSpec.TcpOption.sackPermitted] else []) ++
  (if o.sack_len.val = 0 then []
    else [TcpSpec.TcpOption.sack ((o.sack.val.take o.sack_len.val).map sackBlock)])

/-- RFC 9293 section 3.1 (`TcpSpec.Segment`). -/
def segment {B : Type} (view : B → Slice U8) (s : types.Segment B) : TcpSpec.Segment :=
  let h : TcpSpec.Header :=
    { seq := seq s.seq
      ack := seq s.ack
      flags := flags s.flags
      window := half s.window
      urgent := half s.urgent }
  { header := h, options := options s.options, data := payload view s.payload }

/-- RFC 9293 sections 3.1, 3.9.2 and 3.10.7.4 (`TcpSpec.Arrival`). -/
def arrival {B : Type} (view : B → Slice U8) (a : types.Arrival B) : TcpSpec.Arrival :=
  { segment := segment view a.segment, broadcastDestination := a.broadcast_destination,
    sourceValid := a.source_valid, more := a.more, ce := a.ce,
    returnRoute := a.return_route.map route }

/-! ## Inputs and outputs -/

/-- What IP gives the engine (`TcpSpec.Below`). -/
def below {B : Type} (view : B → Slice U8) : types.Below B → TcpSpec.Below
  | .Segment a => .segment (arrival view a)
  | .Icmp e => .icmp (icmp e)
  | .PathMtu m => .pathMtu m.val
  | .ProbePath m => .probePath m.val
  | .IllegalOptions => .illegalOptions

/-- What the application asks (`TcpSpec.Command`). -/
def command {B : Type} (view : B → Slice U8) : types.Command B → TcpSpec.Command
  | .ActiveOpen b => .activeOpen b
  | .PassiveOpen => .passiveOpen
  | .Request a wait => .request (arrival view a) wait.val
  | .Accept => .accept
  | .Reject => .reject
  | .Write o urgent => .write (range view o) urgent
  | .Close => .close
  | .Abort => .abort
  | .SetNagle on => .setNagle on
  | .SetThresholds r1 r2 => .setThresholds r1.val (r2.map (·.val))
  | .SetSynTimeout d => .setSynTimeout d.val
  | .SetUserTimeout d => .setUserTimeout d.val
  | .HoldWindow on => .holdWindow on
  | .SetKeepAlive on idle interval limit => .setKeepAlive on idle.val interval.val limit.val
  | .SetReports on => .setReports on
  | .SetDiffserv v => .setDiffserv (byte v)
  | .SetTtl v => .setTtl (byte v)
  | .SetSourceRoute r => .setSourceRoute (route r)
  | .Status => .status
  | .UrgentStatus => .urgentStatus
  | .Recover => .recover

/-- What the application is told (`TcpSpec.Effect`, less what goes to IP). -/
def notice {B : Type} (view : B → Slice U8) : types.Notice B → TcpSpec.Effect
  | .Request => .request
  | .Established => .established
  | .Data o => .data (range view o)
  | .Urgent n => .urgent n.val
  | .EndOfStream => .endOfStream
  | .Reset => .reset
  | .Closed => .closed
  | .Error e => .error (error e)
  | .Ok => .ok
  | .DeliveryProblem => .deliveryProblem
  | .IcmpReport e => .icmpReport (icmp e)
  | .Status st send receive => .status (state st) send.val receive.val
  | .ScaleClamped v => .scaleClamped v.val

/-- RFC 9293 section 3.9.2: what the engine asks of IP, on the pair
`pair` (`TcpSpec.IpOutput`). The segment carries the pair's ports and
forbids fragmentation, as the spec's `enqueue` builds it. -/
def ipOutput {B : Type} (view : B → Slice U8) (pair : TcpSpec.SocketPair) :
    types.IpOutput B → TcpSpec.IpOutput
  | .Send o =>
    let p := segment view o.segment
    let h : TcpSpec.Header :=
      { p.header with srcPort := pair.localSocket.port, dstPort := pair.remoteSocket.port }
    .send
      { pair := pair
        dontFragment := true
        segment := { p with header := h }
        diffserv := byte o.diffserv
        ttl := byte o.ttl
        sourceRoute := o.source_route.map route
        ecn := o.ecn.val
        pathMtuLimit := o.path_mtu_limit.val }
  | .NegativeAdvice => .negativeAdvice pair
  | .DiscoverPath => .discoverPath pair
  | .PathAck a => .pathAck pair (seq a)

/-- An effect staged during an event (`TcpSpec.Effect`). -/
def effect {B : Type} (view : B → Slice U8) : rules.Fx B → TcpSpec.Effect
  | .Segment s => .segment (segment view s)
  | .Notice n => notice view n
  | .NegativeAdvice => .negativeAdvice
  | .PathDiscovery => .pathDiscovery
  | .PathAck a => .pathAck (seq a)

/-- The items of a fixed array's first `len` places that are present. -/
def taken {α : Type} {N : Usize} (a : Array (Option α) N) (len : Usize) : List α :=
  (a.val.take len.val).filterMap id

/-! ## The world -/

/-- What the world gives the engine: the buffer type's views and the
services, with the laws the proofs use. -/
structure World (B S : Type) where
  asRef : core.convert.AsRef B (Slice U8)
  asMut : core.convert.AsMut B (Slice U8)
  clone : core.clone.Clone B
  services : types.Services S B
  /-- The octets a buffer shows. -/
  view : B → Slice U8
  viewed : OctetsProofs.BufferView asRef view
  /-- A clone shows the same octets (the engine clones only to share a
  range, and every reader goes through `view`). -/
  cloned : ∀ b, ∃ b', clone.clone b = ok b' ∧ view b' = view b
  /-- The buffers the engine writes into: those `buffer` hands out, and
  what writing them gives back. -/
  Writable : B → Prop
  /-- Read after write: borrowing a writable buffer shows its octets, and
  putting back octets of the same length gives a writable buffer that
  shows them. -/
  writeView : ∀ b, Writable b → ∃ back : Slice U8 → B,
    asMut.as_mut b = ok (view b, back) ∧
    ∀ x : Slice U8, x.val.length = (view b).val.length → view (back x) = x ∧ Writable (back x)
  /-- The connection the engine is bound to. -/
  pair : TcpSpec.SocketPair
  source : TcpSpec.IssSource
  /-- The services values that draw from `source`. Every call keeps it. -/
  Serves : S → Prop
  /-- RFC 9293 section 3.4.1: the drawn number is the spec source's. -/
  iss : ∀ (st : S) (now : U64), Serves st → ∃ r st', services.iss st now = ok (r, st') ∧
    seq r = TcpSpec.wireSeq ((source.forPair pair).at now.val) ∧ Serves st'
  /-- A buffer of the asked length, writable over all of it. -/
  buffer : ∀ (st : S) (len : Usize), Serves st → ∃ b st', services.buffer st len = ok (b, st') ∧
    (view b).val.length = len.val ∧ Writable b ∧ Serves st'
  /-- RFC 9293 sections 3.7.1 and 3.9.2.1: the IP option octets of a route
  (`TcpSpec.Tcb.ipOptionOctets`). -/
  optionOctets : Option (List Nat) → Nat
  options : ∀ (st : S) r, Serves st → ∃ n, services.option_octets st r = ok n ∧
    n.val = optionOctets (r.map route)

end TcpEngineRefines
