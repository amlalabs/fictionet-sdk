import RfcFormUdp
import LayerRfc
import RfcFormIpReading
import FictionetInterfaceDatagrams
import FictionetInterfaceDatagramsWithPorts

/-! # Shared reading and configuration facts for `crates/layers/udp` over `rfc/udp`

Pinned in `core/verification/rfc-form` so `UdpLayerTop.udp_meets_rfc` passes
both `#rfc_acceptance` (every constant in the statement unfolds to `rfc/udp`,
generated translations, Aeneas, or Lean core) and `#stack_shape` (Check C3:
the `Reading` is a shared constant of `core/verification`, not written ad hoc
at the theorem; Check B3: no fixed configuration literals in the theorem).
-/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

namespace Udp.Host

/-- Translated bytes read as `rfc/udp` octets. -/
def udpOcts (l : List U8) : List UInt8 :=
  l.map (fun b : U8 => (⟨b.bv⟩ : UInt8))

/-- Translated core address octets. -/
def udpAddrOcts : fictionet_core.addresses.Address → List UInt8
  | .V4 x => udpOcts x.val
  | .V6 x => udpOcts x.val

/-- Translated core address read as `Udp.Host.Address`. -/
def udpToAddress : fictionet_core.addresses.Address → Udp.Host.Address
  | .V4 x => .v4 (udpOcts x.val) (by simp [udpOcts])
  | .V6 x => .v6 (udpOcts x.val) (by simp [udpOcts])

/-- Translated remote filter read as `rfc/udp`'s. -/
def udpRemoteOf (r : Option (fictionet_core.addresses.Address × U16)) :
    Option (Udp.Host.Address × Nat) :=
  r.map (fun x => (udpToAddress x.1, x.2.val))

/-- Translated `ReceivePort` read as `rfc/udp`'s. -/
def udpPortOfRec (p : fictionet_interface_datagrams_with_ports.ReceivePort) :
    Udp.Host.ReceivePort :=
  { address := p.address.map udpToAddress
    port := p.port.val
    remote := udpRemoteOf p.remote }

/-- The null receive port (port zero, which no bound socket has). -/
def udpNullPort : Udp.Host.ReceivePort :=
  { address := none, port := 0, remote := none }

/-- The receive port a handle names, read from the answers handed up so far. -/
def udpHandlePort
    (ups : List (Told
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)
      fictionet_interface_datagrams.SendRefusal))
    (hd : Usize) : Udp.Host.ReceivePort :=
  ups.foldl (fun acc t =>
    match t with
    | .answer (some (.Bound (.Bound p) (some h')), _) =>
        if h' = hd then udpPortOfRec p else acc
    | .answer (some (.Closed h'), _) =>
        if h' = hd then udpNullPort else acc
    | _ => acc) udpNullPort

/-- A pair of translated addresses read as `Udp.IpAddrs`. -/
def udpIpPair (s d : fictionet_core.addresses.Address) : Udp.IpAddrs :=
  match s, d with
  | .V4 x, .V4 y => .v4 (udpOcts x.val) (udpOcts y.val) (by simp [udpOcts]) (by simp [udpOcts])
  | .V6 x, .V6 y => .v6 (udpOcts x.val) (udpOcts y.val) (by simp [udpOcts]) (by simp [udpOcts])
  | _, _ => .v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl

def udpEndpointIsV6 : fictionet_interface_datagrams.DatagramEndpoints → Bool
  | .V4 _ _ => false
  | .V6 _ _ => true

/-- Facts the lower layer provides about the record it hands to UDP. -/
def udpArrivalEvidence (b : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop :=
  match b with
  | .Upward (.Transport _ dg) => dg.specific ≠ .Acquiring →
      dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery ∧
        (Udp.Host.udpEndpointIsV6 dg.endpoints = true → dg.directed_broadcast = false)
  | .Upward (.Error _ e) => RfcFormIpReading.ipCoherentError e
  | .ProbeDue _ _ => True

/-- The IP options / extension headers slice of an arriving datagram packet. -/
def udpOptionsOf (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Udp.Bytes :=
  let e := dg.start.val - dg.options_apart.val
  if dg.options_start.val ≤ e ∧ e ≤ dg.packet.length then
    udpOcts (dg.packet.val.slice dg.options_start.val e)
  else []

def udpEndpointOctets : fictionet_interface_datagrams.DatagramEndpoints → Udp.Bytes × Udp.Bytes
  | .V4 source destination =>
    (udpOcts (core.num.U32.to_be_bytes source).val, udpOcts (core.num.U32.to_be_bytes destination).val)
  | .V6 source destination =>
    (udpOcts (core.num.U128.to_be_bytes source).val, udpOcts (core.num.U128.to_be_bytes destination).val)

/-- An arriving `Datagram` from IP read as `Udp.Host.Arrival`. -/
def udpArrivalOf (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Udp.Host.Arrival :=
  let v6 := udpEndpointIsV6 dg.endpoints
  let (src, dst) := udpEndpointOctets dg.endpoints
  let isGrp4 : Bool :=
    dg.directed_broadcast ||
      decide (dst = [255, 255, 255, 255]) ||
      (decide (224 ≤ (dst.headD 0).toNat) && decide ((dst.headD 0).toNat < 240))
  let sd : Option Udp.Bytes :=
    if v6 then some dst
    else if isGrp4 then
      match dg.specific with
      | .Destination => some dst
      | .Own4 a => some (udpOcts a.val)
      | .Unknown | .Acquiring => none
    else some dst
  let bytes : Udp.Bytes :=
    if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.length then
      udpOcts (dg.packet.val.slice dg.start.val dg.«end».val)
    else []
  { source := src
    destination := dst
    specificDestination := sd
    bytes := bytes
    options := udpOptionsOf dg
    tos := dg.traffic_class.val.toUInt8
    replyAllowed := dg.reply_allowed
    directedBroadcast := dg.directed_broadcast
    interfaceAddresses := match sd with | some s => [s] | none => []
    link := match dg.link with
      | .Unicast => .unicast
      | .Multicast => .multicast
      | .Broadcast => .broadcast
    sourceDirectedBroadcast := match dg.source_class with | .Broadcast => true | _ => false
    fromOutside := dg.from_outside
    sourceAnycast := match dg.source_class with | .Anycast => true | _ => false }

/-- A translated `TransportError` read as `Udp.Host.IcmpError`. -/
def udpIcmpOf (e : fictionet_interface_datagrams.TransportError (Slice U8)
    fictionet_interface_datagrams.IcmpMessage) :
    Udp.Host.IcmpError fictionet_interface_datagrams.IcmpMessage :=
  { control :=
      { ipv6 := match e.control.source with | .V4 _ => false | .V6 _ => true
        source := udpAddrOcts e.control.source
        destination := udpAddrOcts e.control.destination
        hopLimit := e.control.hop_limit.val
        fragmentHeader := e.control.fragment_header
        header := udpOcts e.control.header.val
        specDest := e.control.spec_dest.map udpAddrOcts
        bytes := udpOcts e.control.bytes.val }
    protocol := e.protocol.val
    originalHeader := udpOcts e.original_header.val
    quoted := udpOcts e.quoted.val
    message := e.message }

/-- A translated `Errored` packet read as `Udp.Host.IcmpError`. -/
def udpErroredOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Udp.Host.IcmpError fictionet_interface_datagrams.IcmpMessage :=
  let v6 := udpEndpointIsV6 e.control_endpoints
  let (src, dst) := udpEndpointOctets e.control_endpoints
  let sd : Option Udp.Bytes :=
    match e.specific with
    | .Destination => some dst
    | .Own4 a => some (udpOcts a.val)
    | .Unknown | .Acquiring => none
  let hdr : Udp.Bytes :=
    if e.start.val ≤ e.packet.length then udpOcts (e.packet.val.slice 0 e.start.val)
    else []
  let bytes : Udp.Bytes :=
    if e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length then
      udpOcts (e.packet.val.slice e.start.val e.«end».val)
    else []
  let orig : Udp.Bytes :=
    if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      udpOcts (e.packet.val.slice (e.start.val + 8) e.upper.val)
    else []
  let quoted : Udp.Bytes :=
    if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length then
      udpOcts (e.packet.val.slice e.upper.val e.«end».val)
    else []
  { control :=
      { ipv6 := v6
        source := src
        destination := dst
        hopLimit := e.hop_limit.val
        fragmentHeader := e.fragment_header
        header := hdr
        specDest := sd
        bytes := bytes }
    protocol := e.protocol.val
    originalHeader := orig
    quoted := quoted
    message := e.icmp }

/-- A translated `PathNotice` read as `Udp.Host.PathNotice`. -/
def udpPathNoticeOf (pn : fictionet_interface_datagrams.PathNotice) : Udp.Host.PathNotice :=
  { source := udpToAddress pn.source
    destination := udpToAddress pn.destination
    tos := pn.tos.val
    mtu := pn.mtu.val }

/-- Read the transport's fragment policy without losing the path-dependent mode. -/
def udpDfMode : fictionet_interface_datagrams.DfMode → StackBoundary.DfMode
  | .Dont => .Dont
  | .Want => .Want
  | .Do => .Do

@[simp] theorem udpDfMode_ofBool (flag : Bool) :
    udpDfMode (if flag then .Do else .Dont) = StackBoundary.DfMode.ofBool flag := by
  cases flag <;> rfl

/-- A translated IP `SendRefusal` read as `StackBoundary.SendRefusal`. -/
def udpIpRefusalOf : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

/-- A translated UDP `SendRefusal` read as `Udp.Host.SendRefusal`. -/
def udpSendRefusalOf : fictionet_interface_datagrams_with_ports.SendRefusal → Udp.Host.SendRefusal
  | .DoesNotFit => .doesNotFit
  | .SourceNotLocal => .sourceNotLocal
  | .NoSourceAddress => .noSourceAddress
  | .FamilyMismatch => .familyMismatch
  | .PortNotSenders => .portNotSenders
  | .BufferFull => .bufferFull
  | .OptionsUnsupported => .optionsUnsupported

/-- A translated `BindRefusal` read as `Udp.Host.BindRefusal`. -/
def udpBindRefusalOf : fictionet_interface_datagrams_with_ports.BindRefusal → Udp.Host.BindRefusal
  | .PortRange => .portRange
  | .PortZero => .portZero
  | .NotLocal => .notLocal
  | .FamilyMismatch => .familyMismatch
  | .InUse => .inUse
  | .NoEphemeralPort => .noEphemeralPort
  | .TableFull => .tableFull

/-- A translated `BootstrapOutcome` read as `Udp.Host.BootstrapResult`. -/
def udpBootstrapOf : fictionet_interface_datagrams_with_ports.BootstrapOutcome →
    Udp.Host.BootstrapResult
  | .Permitted => .permitted
  | .Refused => .refused
  | .Ended => .ended

/-- Shared `Reading` between the translated UDP layer's interface types and
`Udp.Host.form`. -/
def udpReading :
    Reading (Udp.Host.FromIp fictionet_interface_datagrams.IcmpMessage)
      (Udp.Host.Up fictionet_interface_datagrams.IcmpMessage)
      Udp.Host.Call Udp.Host.ToIp
      (Took (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
          fictionet_interface_datagrams.IcmpMessage)
        (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
          fictionet_interface_datagrams.IcmpMessage) × Slice U8)
        fictionet_interface_datagrams.SendRefusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))) where
  below := fun _ b =>
    match b with
    | .never f => .sendError (udpIpRefusalOf f)
    | .record (.Upward (.Transport _ dg)) =>
        match dg.specific with
        | .Acquiring => .acquired (udpArrivalOf dg)
        | _ => .arrival (udpArrivalOf dg)
    | .record (.Upward (.Error _ e)) => .icmp (udpErroredOf e)
    | .record (.ProbeDue _ pn) => .probeDue (udpPathNoticeOf pn)
  above := fun ups w =>
    match w with
    | .call (.Bind r, _) =>
        .bind ⟨r.address.map udpToAddress, r.port.val, udpRemoteOf r.remote⟩
    | .call (.Close hd, _) => .close (udpHandlePort ups hd)
    | .call (.Send r, _) =>
        .send
          { srcPort := r.src_port.val
            source := r.source.map udpToAddress
            destination := udpToAddress r.destination
            dstPort := r.dst_port.val
            data := udpOcts r.data.val
            options := udpOcts r.options.val
            ttl := r.ttl.map (fun t : U8 => (⟨t.bv⟩ : UInt8))
            tos := r.tos.map (fun t : U8 => (⟨t.bv⟩ : UInt8))
            dfMode := StackBoundary.DfMode.ofBool r.dont_fragment
            checksumOff := r.checksum_off }
    | .call (.Query (.SrcAddr r t), _) => .query (.srcAddr (udpToAddress r) ⟨t.bv⟩)
    | .call (.Query (.Advise p l r t), _) =>
        .query (.advise p (udpToAddress l) (udpToAddress r) ⟨t.bv⟩)
    | .call (.Receive hd, out) => .receive (udpHandlePort ups hd) (some out.length)
    | .call (.PermitBootstrap hd, _) => .permitBootstrap (udpHandlePort ups hd)
    | .call (.EndBootstrap hd, _) => .endBootstrap (udpHandlePort ups hd)
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .refusal _ => .upperRefusal
  up := fun t u =>
    match t with
    | .record (.Icmp _ rp e) => u = .result (.icmp (.passedUp (udpPortOfRec rp) (udpIcmpOf e)))
    | .record (.IpResult _ (.Refused f)) =>
        u = .result (.sendError (.passedUp (udpIpRefusalOf f)))
    | .record (.Sent (.Refused r)) =>
        u = .result (.send (.refused (udpSendRefusalOf r)))
    | .record (.Unsent _ r _) =>
        u = .result (.send (.refused (udpSendRefusalOf r)))
    | .answer (some (.Bound (.Bound p) (some slot)), _) => u = .bound (udpPortOfRec p) slot.val
    | .answer (some (.Bound (.Refused r) _), _) =>
        u = .result (.bind (.refused (udpBindRefusalOf r)))
    | .answer (some (.Closed _), _) => u = .result .closed
    | .answer (some (.Sent (.Sent o rep)), _) => ∃ req slot,
        u = .taken req (rep.map udpToAddress) slot ∧
        udpToAddress o.destination = req.destination ∧
        o.tos.val = Udp.Host.sendTos req.tos ∧
        o.hop_limit.map (·.val) = req.ttl.map UInt8.toNat ∧
        udpDfMode o.df_mode = req.dfMode
    | .answer (some (.Sent (.Refused r)), _) =>
        u = .result (.send (.refused (udpSendRefusalOf r)))
    | .answer (some (.Reply (.SrcAddr l)), _) =>
        u = .result (.reply (.srcAddr (l.map udpToAddress)))
    | .answer (some (.Reply (.Advise p l r t)), _) =>
        u = .result (.reply (.advise p (udpToAddress l) (udpToAddress r) ⟨t.bv⟩))
    | .answer (some (.Received _ none), _) => u = .result (.received none)
    | .answer (some (.Received _ (some hl)), out) =>
        u = .result (.received (some
          { port := udpPortOfRec hl.port
            datagram :=
              { srcPort := hl.datagram.src_port.map (·.val)
                dstPort := hl.datagram.dst_port.val
                data := udpOcts (out.val.take hl.datagram.data.val)
                addrs := udpIpPair hl.datagram.addrs.src hl.datagram.addrs.dst
                checksummed := hl.datagram.checksummed
                specificDestination := hl.datagram.specific_destination.map udpAddrOcts }
            options := udpOcts ((out.val.drop hl.datagram.data.val).take hl.options.val)
            tos := hl.tos.map (fun t : U8 => (⟨t.bv⟩ : UInt8)) }))
    | .answer (some (.ReceiveTooSmall _ needed), _) =>
        u = .result (.receiveTooSmall needed.val)
    | .answer (some (.Bootstrap _ o), _) => u = .result (.bootstrap (udpBootstrapOf o))
    | _ => False
  down := fun d o =>
    match d, o with
    | .unit rq octets, .send s =>
        s.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
        s.source = udpAddrOcts rq.source ∧
        s.destination = udpAddrOcts rq.destination ∧
        s.protocol = rq.protocol.val ∧
        s.tos = rq.tos.val ∧
        s.hopLimit = rq.hop_limit.map (·.val) ∧
        s.dfMode = udpDfMode rq.df_mode ∧
        s.initializing = rq.initializing ∧
        s.receiverLimit = none ∧
        s.options = udpOcts (octets.take rq.options.len.val) ∧
        s.payload = udpOcts (octets.drop rq.options.len.val) ∧
        rq.payload.val = octets.length
    | .request rq, .send s =>
        s.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
        s.source = udpAddrOcts rq.source ∧
        s.destination = udpAddrOcts rq.destination ∧
        s.protocol = rq.protocol.val ∧
        s.tos = rq.tos.val ∧
        s.hopLimit = rq.hop_limit.map (·.val) ∧
        s.dfMode = udpDfMode rq.df_mode ∧
        s.initializing = rq.initializing ∧
        s.receiverLimit = none ∧
        s.options.length = rq.options.len.val ∧
        rq.payload.val = s.options.length + s.payload.length
    | .refusal pu, .portUnreachable a => a = udpArrivalOf pu.datagram
    | _, _ => False

/-- Relation tying a `PortUnreachable` refusal back to the arrival it refused. -/
def udpBack (pu : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))
    (b : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop :=
  ∃ proto, b = .Upward (.Transport proto pu.datagram)

/-- Number of populated socket slots in a `Rows` arena. -/
noncomputable def udpSlotCount {R T : Type} (rowsI : fictionet_core.layer.Rows R T) (rows : R) :
    Nat := by
  classical
  exact if h : ∃ n, rowsI.count rows = Aeneas.Std.Result.ok n then
    let n := Classical.choose h
    ((List.range n.val).filter fun i =>
      decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (s : T),
        rowsI.row rows (UScalar.ofNatCore i hi) = Aeneas.Std.Result.ok (some s))).length
  else 0

/-- A value the constructor reads from its configuration (through `AsRef`, or
a helper the constructor calls), or `d` when the read fails: how a top
theorem's statement names what the constructor read, without a hypothesis. -/
def readOr {α : Type} (r : Aeneas.Std.Result α) (d : α) : α :=
  match r.match with
  | .ok a => a
  | _ => d

theorem readOr_ok {α : Type} {r : Aeneas.Std.Result α} {a : α} (d : α) (h : r = .ok a) :
    readOr r d = a := by
  subst h; rfl

/-- The sockets a table begins with, bound to nothing, each with the size of its queues. -/
def udpSocketsMade {R T Meta : Type} (rowsI : fictionet_core.layer.Rows R T) (places : T → Aeneas.Std.Result (Slice Meta))
    (payload : T → Aeneas.Std.Result (Slice U8)) (rows : R) : Sockets :=
  (List.finRange (readOr (rowsI.count rows) 0#usize).val).map fun i =>
    let socket := readOr (rowsI.row rows (UScalar.ofNatCore i.val (i.isLt.trans (UScalar.hBounds _)))) none
    { datagrams := (socket.map fun s => (readOr (places s) (Slice.new Meta)).length).getD 0
      octets := (socket.map fun s => (readOr (payload s) (Slice.new U8)).length).getD 0 }

/-- The host addresses configured: the interface's `(source4, source6)`, and
the host's other addresses `(other4, other6)`, any of which a datagram may go
from (RFC 1122 3.3.4.2); `0` marks an empty place. -/
def udpHostAddresses (source4 : U32) (source6 : U128) (other4 : List U32) (other6 : List U128) :
    List Udp.Host.Address :=
  (if source4 = 0#u32 then []
   else [udpToAddress (.V4 (core.num.U32.to_be_bytes source4))]) ++
  (if source6 = 0#u128 then []
   else [udpToAddress (.V6 (core.num.U128.to_be_bytes source6))]) ++
  (other4.filter (· != 0#u32)).map (fun x => udpToAddress (.V4 (core.num.U32.to_be_bytes x))) ++
  (other6.filter (· != 0#u128)).map (fun x => udpToAddress (.V6 (core.num.U128.to_be_bytes x)))

/-- How many octets of IP options UDP gives IP at most: over IPv4 as many as a header holds, which `SendFits`
says, and over IPv6 none. -/
def udpMaxOptions : Bool → Option Nat
  | true => none
  | false => some 0

/-- `Udp.Host.Facts` determined purely from the UDP layer's constructor
configuration (never from `s₀`). UDP keeps no size of a path, and nothing
asks it for one: both sizes are the most that the Length field can say
(`Facts.Coherent`). -/
noncomputable def udpLayerFacts (source4 : U32) (source6 : U128)
    (other4 : List U32) (other6 : List U128)
    (ephemeralKey : Std.Array U8 32#usize) (sockets : Sockets)
    (drawFn : Std.Array U8 32#usize → U64 → Aeneas.Std.Result U32) : Udp.Host.Facts where
  sockets := sockets
  settings := {}
  hostAddresses := udpHostAddresses source4 source6 other4 other6
  sendTunnelPorts := Udp.noTunnelPorts
  localFragmentation := false
  maxSendOptions := udpMaxOptions
  sendFacts := fun _ boots req =>
    { hostAddresses := udpHostAddresses source4 source6 other4 other6
      bootstrap := boots.any (fun p => p.port == req.srcPort)
      ownsSourcePort := true
      chosenSource :=
        if req.destination.isV4 then
          if source4 = 0#u32 then none
          else some (udpToAddress (.V4 (core.num.U32.to_be_bytes source4)))
        else
          if source6 = 0#u128 then none
          else some (udpToAddress (.V6 (core.num.U128.to_be_bytes source6)))
      mmsS := lengthLimit req.destination.isV4 0
      localFragmentation := false
      maxOptions := udpMaxOptions req.destination.isV4 }
  host :=
    { addresses := udpHostAddresses source4 source6 other4 other6
      services :=
        { getSrcAddr := fun remote _ =>
            if remote.isV4 then
              if source4 = 0#u32 then none
              else some (udpToAddress (.V4 (core.num.U32.to_be_bytes source4)))
            else
              if source6 = 0#u128 then none
              else some (udpToAddress (.V6 (core.num.U128.to_be_bytes source6)))
          getMaxSizes := fun _ remote _ => (lengthLimit remote.isV4 0, lengthLimit remote.isV4 0) } }
  ephemeral := { range := Udp.Ephemeral.Range.whole, algorithm := .simple }
  ephemeralDraw := fun k _ _ => by
    classical
    let step : U64 := UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))
    exact if h : ∃ r, drawFn ephemeralKey step = Aeneas.Std.Result.ok r then
      { rand := (Classical.choose h).val }
    else { rand := 0 }

end Udp.Host
