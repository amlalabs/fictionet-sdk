import RfcFormUdp
import RfcFormUdpReading
import StorageLaws
import LayerRfc
import UdpLayer.Lemmas.Queue
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Top.Items
import UdpLayer.Top.LayerFacts
import UdpLayer.Top.Settings

/-! # The UDP layer's state read as `rfc/udp`'s host

The pieces of the top theorem's relation (`Calls.MeetsRfc` against
`Udp.Host.form`), stated over the reading's own state (`Udp.Host.Run`: the
host's receive ports, the datagrams held for them, and the sends taken and not
yet given to IP).

* The layer's items read as `rfc/udp`'s: `callOf` (the application's calls,
  each receive port named by the handle the layer gave for it), `answerUp`
  (each answer as the result `rfc/udp` gives), `portOfSock` (the receive port a
  bound socket is), `heldOf` (a received datagram copied out), `heldOfEntry` (a
  received datagram in a receive queue), `SendOf` (a queued send as the send
  the application asked for).
* `Cfg` and `CfgOk`: the configuration the layer was built with, read as
  `rfc/udp`'s host view and send facts.
* `Sim`: the layer's state stands for the reading's: each bound socket is one
  receive port, no two overlapping, and no other receive port exists; each
  receive queue holds, oldest first, the datagrams `rfc/udp` holds for its
  port (an unbound socket holds none); the send queues together hold the sends
  taken (`Run.sending`), each entry standing for one send; each handle names
  the receive port of its socket, or none. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

/-- What UDP hands up. -/
abbrev Up' := Told Ab An Nr

/-- The receive port no socket is: port zero, which no socket is bound to. -/
def nullPort : Udp.Host.ReceivePort := ⟨none, 0, none⟩

/-- The receive port a record of the shared interface names. -/
def portOfRec (p : fictionet_interface_datagrams_with_ports.ReceivePort) : Udp.Host.ReceivePort :=
  ⟨p.address.map toAddress, p.port.val, remoteOf p.remote⟩

/-- The receive port a socket is. -/
def portOfSock {M P : Type} (s : Socket M P) : Udp.Host.ReceivePort :=
  ⟨s.address.map toAddress, s.port.val, remoteOf s.remote⟩

/-- The receive port a handle names, read off what was handed up: the one
the last bind answered with that handle, unless a close of it answered later;
otherwise none. -/
def handlePort (ups : List Up') (hd : Usize) : Udp.Host.ReceivePort :=
  ups.foldl (fun acc t => match t with
    | .answer (some (.Bound (.Bound p) (some h')), _) => if h' = hd then portOfRec p else acc
    | .answer (some (.Closed h'), _) => if h' = hd then nullPort else acc
    | _ => acc) nullPort

theorem handlePort_append (ups : List Up') (t : Up') (hd : Usize) :
    handlePort (ups ++ [t]) hd = (match t with
      | .answer (some (.Bound (.Bound p) (some h')), _) =>
        if h' = hd then portOfRec p else handlePort ups hd
      | .answer (some (.Closed h'), _) => if h' = hd then nullPort else handlePort ups hd
      | _ => handlePort ups hd) := by
  simp only [handlePort, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The bind request a record names. -/
def bindOf (r : fictionet_interface_datagrams_with_ports.BindRequest) : Udp.Host.BindRequest :=
  ⟨r.address.map toAddress, r.port.val, remoteOf r.remote⟩

/-- The send a record asks for. -/
def sendOf (r : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) :
    Udp.Host.SendRequest :=
  { srcPort := r.src_port.val
    source := r.source.map toAddress
    destination := toAddress r.destination
    dstPort := r.dst_port.val
    data := octs r.data.val
    options := octs r.options.val
    ttl := r.ttl.map (fun t => ⟨t.bv⟩)
    tos := r.tos.map (fun t => ⟨t.bv⟩)
    dfMode := StackBoundary.DfMode.ofBool r.dont_fragment
    checksumOff := r.checksum_off }

/-- The query a record asks. -/
def queryOf : fictionet_interface_datagrams.Query fictionet_core.addresses.Address → Udp.Host.Query
  | .SrcAddr r t => .srcAddr (toAddress r) ⟨t.bv⟩
  | .Advise p l r t => .advise p (toAddress l) (toAddress r) ⟨t.bv⟩

/-- The reply a record gives. -/
def replyOf : fictionet_interface_datagrams.Reply fictionet_core.addresses.Address → Udp.Host.Reply
  | .SrcAddr l => .srcAddr (l.map toAddress)
  | .Advise p l r t => .advise p (toAddress l) (toAddress r) ⟨t.bv⟩

/-- The application's call, each receive port named by its handle. -/
def callOf (ups : List Up') : Qy → Udp.Host.Call
  | (.Bind r, _) => .bind (bindOf r)
  | (.Close hd, _) => .close (handlePort ups hd)
  | (.Send r, _) => .send (sendOf r)
  | (.Query q, _) => .query (queryOf q)
  | (.Receive hd, out) => .receive (handlePort ups hd) (some out.length)
  | (.PermitBootstrap hd, _) => .permitBootstrap (handlePort ups hd)
  | (.EndBootstrap hd, _) => .endBootstrap (handlePort ups hd)

/-- The bind outcome a record gives. -/
def outcomeOf : fictionet_interface_datagrams_with_ports.BindOutcome → Udp.Host.BindOutcome
  | .Bound p => .bound (portOfRec p)
  | .Refused r => .refused (match r with
    | .PortRange => .portRange
    | .PortZero => .portZero
    | .NotLocal => .notLocal
    | .FamilyMismatch => .familyMismatch
    | .InUse => .inUse
    | .NoEphemeralPort => .noEphemeralPort
    | .TableFull => .tableFull)

/-- A UDP send refusal read as `rfc/udp`'s `SendRefusal`. -/
def udpSendRefusalOf : fictionet_interface_datagrams_with_ports.SendRefusal → Udp.Host.SendRefusal
  | .DoesNotFit => .doesNotFit
  | .SourceNotLocal => .sourceNotLocal
  | .NoSourceAddress => .noSourceAddress
  | .FamilyMismatch => .familyMismatch
  | .PortNotSenders => .portNotSenders
  | .BufferFull => .bufferFull
  | .OptionsUnsupported => .optionsUnsupported

/-- An IP SEND refusal read as `StackBoundary.SendRefusal`. -/
def ipSendRefusalOf : Nr → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

/-- The IP addresses of a datagram from `s` to `d` (both of one family; a
datagram of mixed families has none, and reads as the zero IPv4 pair). -/
def ipPair (s d : fictionet_core.addresses.Address) : Udp.IpAddrs :=
  match s, d with
  | .V4 x, .V4 y => .v4 (octs x.val) (octs y.val) (by simp) (by simp)
  | .V6 x, .V6 y => .v6 (octs x.val) (octs y.val) (by simp) (by simp)
  | _, _ => .v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl

/-- A received datagram copied out by a receive operation: its record, and
the buffer holding its data then its IP options. -/
def heldOf (hl : fictionet_interface_datagrams_with_ports.Held Usize) (out : List U8) :
    Udp.Host.Held :=
  { port := portOfRec hl.port
    datagram :=
      { srcPort := hl.datagram.src_port.map (·.val)
        dstPort := hl.datagram.dst_port.val
        data := octs (out.take hl.datagram.data.val)
        addrs := ipPair hl.datagram.addrs.src hl.datagram.addrs.dst
        checksummed := hl.datagram.checksummed
        specificDestination := hl.datagram.specific_destination.map addrOcts }
    options := octs ((out.drop hl.datagram.data.val).take hl.options.val)
    tos := hl.tos.map (fun t => ⟨t.bv⟩) }

/-- What became of a call about the bootstrap permission, as `rfc/udp`'s. -/
def bootstrapOf : fictionet_interface_datagrams_with_ports.BootstrapOutcome → Udp.Host.BootstrapResult
  | .Permitted => .permitted
  | .Refused => .refused
  | .Ended => .ended

/-- A send the layer took (`o`, from `rep`) stands for `rfc/udp`'s `u`, its
request `req` taken into the queue of `slot`. -/
@[mk_iff sentUp_fields]
structure SentUp (o : fictionet_interface_datagrams.IpSend Unit fictionet_interface_datagrams.Options4)
    (rep : Option fictionet_core.addresses.Address) (u : Udp.Host.Up Msg)
    (req : Udp.Host.SendRequest) (slot : Nat) : Prop where
  /-- `rfc/udp` takes the request. -/
  taken : u = .taken req (rep.map toAddress) slot
  /-- The destination. -/
  destination : toAddress o.destination = req.destination
  /-- The type of service. -/
  tos : o.tos.val = Udp.Host.sendTos req.tos
  /-- The hop limit. -/
  ttl : o.hop_limit.map (·.val) = req.ttl.map UInt8.toNat
  /-- The explicit fragment policy given to IP. -/
  df_mode : Udp.Host.udpDfMode o.df_mode = req.dfMode

/-- An answer to a call stands for this result of `rfc/udp`. -/
def answerUp : An → Udp.Host.Up Msg → Prop
  | (some (.Bound (.Bound p) (some h)), _), u => u = .bound (portOfRec p) h.val
  | (some (.Bound (.Refused r) _), _), u => u = .result (.bind (outcomeOf (.Refused r)))
  | (some (.Closed _), _), u => u = .result .closed
  | (some (.Sent (.Sent o rep)), _), u => ∃ req slot, SentUp o rep u req slot
  | (some (.Sent (.Refused r)), _), u => u = .result (.send (.refused (udpSendRefusalOf r)))
  | (some (.Reply r), _), u => u = .result (.reply (replyOf r))
  | (some (.Received _ none), _), u => u = .result (.received none)
  | (some (.Received _ (some hl)), out), u => u = .result (.received (some (heldOf hl out.val)))
  | (some (.ReceiveTooSmall _ needed), _), u => u = .result (.receiveTooSmall needed.val)
  | (some (.Bootstrap _ o), _), u => u = .result (.bootstrap (bootstrapOf o))
  | _, _ => False

/-- Valid configuration of the UDP layer: any configured interface address is not a
group address (RFC 1122 3.2.1.3), nor any of the host's other addresses,
and the host lists no other IPv4 address while the interface has none. The
addresses may carry `any_ip` or not: `Udp::new` refuses it, and a later
change of the host's addresses may bring it. -/
structure CfgOk (c : Cfg) : Prop where
  /-- A configured IPv4 interface address is not a group address. -/
  s4_not_group : c.s4 ≠ 0#u32 → group4 c.s4 = ok false
  /-- A configured IPv6 interface address is not a group address. -/
  s6_not_group : c.s6 ≠ 0#u128 → group6 c.s6 = ok false
  /-- Each other IPv4 address of the host is not a group address, and the host
  holds none while the interface has no IPv4 address. -/
  addrs4 : ∀ x ∈ c.addrs.v4.val, group4 x = ok false ∧ (c.s4 = 0#u32 → x = 0#u32)
  /-- Each other IPv6 address of the host is not a group address. -/
  addrs6_not_group : ∀ x ∈ c.addrs.v6.val, group6 x = ok false

/-- With `any_ip` off the host's addresses are the ones `c` names. -/
theorem hostAddressesOf_any_ip_off {c : Cfg} (off : c.addrs.any_ip = false) :
    hostAddressesOf c = listedAddressesOf c := by
  simp only [hostAddressesOf, off]

/-- The addresses `c` names are the host's, with `any_ip` on or off. -/
theorem listed_mem_hostAddressesOf {c : Cfg} {a : Udp.Host.Address} (h : a ∈ listedAddressesOf c) :
    a ∈ hostAddressesOf c := by
  unfold hostAddressesOf
  split
  · exact h
  · exact List.mem_append_left _ h

/-- The datagram a receive queue's entry holds, for the socket `s`, its run
in `pay` holding its IP options then its data. -/
def heldOfEntry {M P : Type} (s : Socket M P) (pay : List U8) (m : Meta) : Udp.Host.Held :=
  { port := portOfSock s
    datagram :=
      { srcPort := if m.port.val = 0 then none else some m.port.val
        dstPort := s.port.val
        data := octs ((octetsOf pay m).drop (optionsOf m).val)
        addrs := ipPair m.remote m.local
        checksummed := (match m.entry with
          | .Datagram _ .Checked _ => true
          | _ => false)
        specificDestination := (match m.entry with
          | .Datagram sp _ _ => sp.map addrOcts
          | _ => none) }
    options := octs ((octetsOf pay m).take (optionsOf m).val)
    tos := none }

/-- The entry `m` of a send queue under the bootstrap permission stands for
`req`: no source check (`SourceCheck::Unspecified`), the permission acquiring,
from the IPv4 zero address as `bootSendOf` allows, and `req` asked for that
source. -/
structure BootSource (c : Cfg) (m : Meta) (req : Udp.Host.SendRequest) (check : SourceCheck) :
    Prop where
  /-- The entry carries no source check. -/
  unspecified : check = SourceCheck.Unspecified
  /-- The configuration acquires the bootstrap permission. -/
  acquiring : c.boot = .Acquiring
  /-- The source is IPv4. -/
  v4 : (toAddress m.local).isV4 = true
  /-- The source is the zero address. -/
  zero : (toAddress m.local).zero = true
  /-- `bootSendOf` allows the send. -/
  boot_send : bootSendOf .Acquiring m.local m.remote = true
  /-- The send asked for that source. -/
  asked : req.source = some (toAddress m.local)

/-- The entry `m` of a send queue under a bootstrap permission that has
since ended stands for `req`: its source check `SourceCheck::Revoked`, and
every other fact of `BootSource`. -/
structure RevokedSource (c : Cfg) (m : Meta) (req : Udp.Host.SendRequest) (check : SourceCheck) :
    Prop where
  /-- The entry's permission has ended. -/
  revoked : check = SourceCheck.Revoked
  /-- It was queued as `BootSource` says. -/
  boot : BootSource c m req SourceCheck.Unspecified

/-- How the entry `m`, its source check `check`, stands for the source of the send `p` at the configuration `c`. -/
inductive QueuedSource (c : Cfg) (m : Meta) (p : Udp.Host.Taken) (check : SourceCheck) : Prop
  /-- An address that was the host's when the send was accepted. It may be lost since; it is the host's when `check` is `Held`. -/
  | named (specified : check ≠ .Unspecified) (not_revoked : check ≠ .Revoked) (names : namedSource m.local = true)
      (held : check = .Held → toAddress m.local ∈ hostAddressesOf c)
      (asked : p.req.source = none ∨ p.req.source = some (toAddress m.local))
      (reported : p.source = some (toAddress m.local))
  /-- 0.0.0.0 under the bootstrap permission. -/
  | boot (boot : BootSource c m p.req check) (reported : p.source = some (toAddress m.local))
  /-- 0.0.0.0 under a bootstrap permission that has ended. -/
  | revoked (revoked : RevokedSource c m p.req check) (reported : p.source = some (toAddress m.local))
  /-- No source: the program left it to the host, which had none then. -/
  | unnamed (checked : check = .Held ∨ check = .Unchecked) (zero : (toAddress m.local).zero = true)
      (asked : p.req.source = none) (none_ : p.source = none)

/-- It reads only the entry's two addresses. -/
theorem QueuedSource.congr {c : Cfg} {m m' : Meta} {p : Udp.Host.Taken} {check : SourceCheck}
    (source : QueuedSource c m p check) (from_ : m'.local = m.local) (to_ : m'.remote = m.remote) :
    QueuedSource c m' p check := by
  cases m
  cases m'
  dsimp only at from_ to_
  subst from_ to_
  cases source with
  | named specified not_revoked names held asked reported => exact .named specified not_revoked names held asked reported
  | boot boot reported => exact .boot { boot with } reported
  | revoked ended reported => exact .revoked { ended with boot := { ended.boot with } } reported
  | unnamed checked zero asked none_ => exact .unnamed checked zero asked none_

/-- The entry `m` carries the parts `o` of the send `p`: its Source Port,
TOS, TTL, count of IP options and DF flag, and its queued source (`QueuedSource`). -/
structure OutboundOk (c : Cfg) (m : Meta) (p : Udp.Host.Taken) (o : Outbound) : Prop where
  /-- The entry is `Entry::Outbound` with the parts `o`. -/
  entry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df o.options
  /-- Its Source Port. -/
  src_port : o.srcPort.val = p.req.srcPort
  /-- Its TOS. -/
  tos : o.tos.val = Udp.Host.sendTos p.req.tos
  /-- Its TTL. -/
  ttl : o.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = p.req.ttl
  /-- As many octets of IP options as `rfc/udp` sends. -/
  options : o.options.len.val = (Udp.Host.optionOctets p.req).length
  /-- Its DF flag. -/
  df : Udp.Host.udpDfMode o.df = p.req.dfMode
  /-- Its queued source at `c`. -/
  source : QueuedSource c m p o.check

/-- Whether the entry `m` was queued from 0.0.0.0 under a bootstrap permission
that has since ended (`SourceCheck::Revoked`). -/
def revokedEntry (m : Meta) : Bool :=
  match m.entry with
  | .Outbound _ .Revoked _ _ _ _ => true
  | _ => false

/-- An `Entry::Outbound` entry is revoked exactly when its source check is. -/
theorem revokedEntry_iff {m : Meta} {sp : U16} {sc : SourceCheck} {tos : U8} {ttl : Option U8}
    {df : fictionet_interface_datagrams.DfMode} {opts : fictionet_interface_datagrams.Leading} (h : m.entry = .Outbound sp sc tos ttl df opts) :
    revokedEntry m = true ↔ sc = SourceCheck.Revoked := by
  unfold revokedEntry; rw [h]; cases sc <;> simp

/-- An `Entry::Outbound` entry whose source check is not `Revoked` is not revoked. -/
theorem revokedEntry_false {m : Meta} {sp : U16} {sc : SourceCheck} {tos : U8} {ttl : Option U8}
    {df : fictionet_interface_datagrams.DfMode} {opts : fictionet_interface_datagrams.Leading} (h : m.entry = .Outbound sp sc tos ttl df opts)
    (hr : sc ≠ SourceCheck.Revoked) : false = revokedEntry m := by
  symm
  rw [Bool.eq_false_iff]
  exact fun h' => hr ((revokedEntry_iff h).1 h')

/-- A send queue's entry, its run in `pay`, stands for the accepted send `p`
(its request, reported source, and whether its permission ended): its Source
Port, TOS, TTL, DF flag and queued source (`OutboundOk`), destination and port,
IP options and data, address family, length bound, and revocation mark. -/
structure SendOf (c : Cfg) (pay : List U8) (m : Meta)
    (p : Udp.Host.Taken) : Prop where
  /-- The entry is `Entry::Outbound` and carries the send's parts and queued source. -/
  outbound : ∃ o : Outbound, OutboundOk c m p o
  /-- Source and destination belong to the same address family. -/
  sameFamily : same_family m.local m.remote = ok true
  /-- Its destination. -/
  destination : toAddress m.remote = p.req.destination
  /-- Its Destination Port. -/
  dst_port : m.port.val = p.req.dstPort
  /-- Its IP options and its data. -/
  data : octs (octetsOf pay m) = Udp.Host.optionOctets p.req ++ p.req.data
  /-- An IPv4 header holds the options. -/
  options_fit : p.req.options.length ≤ 40
  /-- No receiver limit. -/
  no_limit : p.req.receiverLimit = none
  /-- It is no longer than the Length fields can say. -/
  fits : LengthAllowed m.remote m.len
  /-- Its bootstrap permission ended exactly when the entry is revoked. -/
  ended : p.ended = revokedEntry m

/-- The entry `m` may go at the configuration `c` from the source that `rfc/udp` gives the send `p` there. This holds
where the settings stay as they were when the send was accepted. -/
structure FixedSend (c : Cfg) (m : Meta) (p : Udp.Host.Taken) : Prop where
  /-- The reported source. -/
  reported : p.source = some (toAddress m.local)
  /-- `rfc/udp`'s source for the send. -/
  source : Udp.Host.sendSource (sendFactsOf c [] [] p.req) p.req = some (toAddress m.local)
  /-- It is 0.0.0.0 under a bootstrap permission, or one of the host's addresses that `sendable` accepts. -/
  own : unspecOf m.entry = true ∨ toAddress m.local ∈ hostAddressesOf c ∧
    (checkedOf m.entry = true ∨ source_ok m.local m.remote c.s4 c.s6 = ok true)

/-- The entry `m` is `Entry::Datagram` from `sp`, with the checksum flag
`ch` and `k` octets of IP options, which fit in the entry. -/
structure DatagramAt (m : Meta) (sp : Option fictionet_core.addresses.Address) (ch : Checksummed)
    (k : Usize) : Prop where
  /-- The entry is a datagram. -/
  entry : m.entry = .Datagram sp ch k
  /-- Its IP options fit in it. -/
  options_le : k.val ≤ m.len.val

/-- A socket's receive queue `s.rx` reads as the entries `es`, `met`, `pay`
and stands for its part of the datagrams `kept` that `rfc/udp` holds: each entry a datagram; none when unbound; oldest
first, the datagrams of `kept` for its port. -/
structure RxQueue (kept : List Udp.Host.Held) (s : Socket M P) (es : List Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop where
  /-- The queue reads as `es`, `met`, `pay`. -/
  view : View refM refP s.rx es met pay
  /-- Each entry is a datagram whose IP options fit in it. -/
  datagrams : ∀ m ∈ es, ∃ sp ch k, DatagramAt m sp ch k
  /-- An unbound socket holds no datagram. -/
  unbound : s.port = 0#u16 → es = []
  /-- A bound socket holds, oldest first, the datagrams `rfc/udp` holds for its port. -/
  held : s.port ≠ 0#u16 →
    kept.filter (fun h => decide (h.port = portOfSock s)) = es.map (heldOfEntry s pay.val)

/-- A send queue `tx` reads as the entries `es`, `met`, `pay`, and stands for the sends `g`, one entry each. -/
structure TxQueue (c : Cfg) (tx : Queue M P) (g : List Udp.Host.Taken)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  /-- The queue reads as `es`, `met`, `pay`. -/
  view : View refM refP tx es met pay
  /-- Each entry stands for one send of `g`. -/
  sends : List.Forall₂ (SendOf c pay.val) es g
  /-- Each entry may go at `c`. -/
  fixed : List.Forall₂ (FixedSend c) es g
  /-- The free octets are in one run. -/
  packed : UdpRing.Packed pay.length (es.map UdpQueue.run)

variable {refM} {refP} in
/-- `RxQueue` reads only the socket's receive queue, port, address and remote. -/
theorem RxQueue.socket {kept : List Udp.Host.Held} {s s' : Socket M P}
    (h : ∃ es met pay, RxQueue refM refP kept s es met pay) (e1 : s'.rx = s.rx)
    (e2 : s'.port = s.port) (e3 : s'.address = s.address) (e4 : s'.remote = s.remote) :
    ∃ es met pay, RxQueue refM refP kept s' es met pay := by
  obtain ⟨es, met, pay, h⟩ := h
  have hp : portOfSock s' = portOfSock s := by simp [portOfSock, e2, e3, e4]
  have he : heldOfEntry s' pay.val = heldOfEntry s pay.val := by
    funext m; simp [heldOfEntry, hp, e2]
  exact ⟨es, met, pay,
    { view := by rw [e1]; exact h.view, datagrams := h.datagrams,
      unbound := fun e => h.unbound (by rw [← e2]; exact e),
      held := fun e => by rw [hp, he]; exact h.held (by rw [← e2]; exact e) }⟩

/-- One socket stands for its part of the reading's state: its handle names
its receive port (none when unbound); its receive queue holds, oldest first,
the datagrams `rfc/udp` holds for that port (none when unbound); its send
queue holds the sends `g`, one entry each, all of this place. -/
structure Row
    (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
    (i : Usize) (s : Socket M P) (g : List Udp.Host.Taken) :
    Prop where
  handle : handlePort ups i = if s.port = 0#u16 then nullPort else portOfSock s
  rx : ∃ es met pay, RxQueue refM refP q.host.held s es met pay
  tx : ∃ es met pay, TxQueue refM refP c s.tx g es met pay
  slot : ∀ taken ∈ g, taken.slot = i.val

/-- `queue` has the size `size`. -/
def HasSize (queue : Queue M P) (size : Udp.Host.QueueSize) : Prop :=
  ∃ places list, refM.as_ref queue.meta = ok places ∧ refP.as_ref queue.payload = ok list ∧
    places.length = size.datagrams ∧ list.length = size.octets

/-- The socket `s` is the one `rfc/udp` calls `memory`: the size of its two queues, which is none or the least a
receive buffer may have, and the port it is bound to, for which it has memory. -/
structure SocketIs (s : Socket M P) (memory : Udp.Host.SocketMemory) : Prop where
  rx : HasSize refM refP s.rx memory.toQueueSize
  tx : HasSize refM refP s.tx memory.toQueueSize
  port : memory.port = if s.port = 0#u16 then none else some (portOfSock s)
  least : Udp.Host.HoldsLeast memory.toQueueSize
  bound : s.port ≠ 0#u16 → memory.octets ≠ 0

/-- The rows `t` hold a socket for each entry of `list`, at its place and `Is` of the two, and no others. -/
structure RowsAre {α : Type} (Is : Socket M P → α → Prop) (t : R) (list : List α) : Prop where
  socket : ∀ {i : Usize} {s}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s) →
    ∃ entry, list[i.val]? = some entry ∧ Is s entry
  none : ∀ {i : Usize}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok none → list[i.val]? = none

/-- The rows `t` hold the sockets of `rfc/udp`, each at its place, and no others. -/
abbrev SocketsAre (t : R) (sockets : Udp.Host.Sockets) : Prop :=
  RowsAre mem (SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst) t sockets

/-- Place `i` of the rows `t`, one of the first `n`, holds the bound socket `s'`. -/
structure BoundAt (t : R) (n : Usize) (i : Usize) (s' : Socket M P) : Prop where
  /-- The place is one of the first `n`. -/
  lt : i.val < n.val
  /-- It holds `s'`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s')
  /-- `s'` is bound. -/
  bound : s'.port ≠ 0#u16

variable {mem} in
/-- `BoundAt` reads only the rows at each place. -/
theorem BoundAt.rows_iff {t t' : R} {n i : Usize} {s' : Socket M P}
    (h : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j) :
    BoundAt mem t' n i s' ↔ BoundAt mem t n i s' :=
  ⟨fun b => { b with row := by rw [← h]; exact b.row }, fun b => { b with row := by rw [h]; exact b.row }⟩

/-- Place `i` of the rows `t`, one of the first `n`, holds the bound socket
`s'`, which holds the bootstrap permission the configuration acquires. -/
structure BootAt (c : Cfg) (t : R) (n : Usize) (i : Usize) (s' : Socket M P) : Prop where
  /-- The place is one of the first `n`. -/
  lt : i.val < n.val
  /-- It holds `s'`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s')
  /-- `s'` is bound. -/
  bound : s'.port ≠ 0#u16
  /-- `s'` holds the bootstrap permission. -/
  acquiring : s'.bootstrap = .Acquiring
  /-- The configuration acquires the bootstrap permission. -/
  boot : c.boot = .Acquiring

/-- A socket holding the bootstrap permission: bound to a port, on every
local address, filtering on no remote. -/
structure BootSock (s' : Socket M P) : Prop where
  /-- Bound to a port. -/
  port_ne : s'.port ≠ 0#u16
  /-- On every local address. -/
  address : s'.address = none
  /-- Filtering on no remote. -/
  remote : s'.remote = none

/-- What `Sim.boot` says of rows `t` and the bootstrap ports `B`. -/
structure BootOk
    (c : Cfg) (t : R) (B : List Udp.Host.ReceivePort) (n : Usize) : Prop where
  /-- The memory's bound is the configuration's. -/
  mode : mem.BOOTSTRAP = ok c.boot
  /-- The bootstrap ports are those of the sockets holding the permission. -/
  ports : ∀ p, p ∈ B ↔ ∃ i s', BootAt mem c t n i s' ∧ p = portOfSock s'
  /-- Every socket holding the permission is a `BootSock`. -/
  acquiring : ∀ i s', i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s') →
    s'.bootstrap = .Acquiring → BootSock s'

variable {mem} in
/-- `Sim.boot` holds of rows whose sockets, one place replaced, keep their
port, permission, address and remote. -/
theorem boot_replace
    {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c t B n) (hB : B' = B) (i : Usize) (s0 s1 : Socket M P)
    (hi : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0))
    (hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = if j = i then ok (some s1) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j)
    (hp : s1.port = s0.port) (hb : s1.bootstrap = s0.bootstrap) (ha : s1.address = s0.address)
    (hr : s1.remote = s0.remote) : BootOk mem c t' B' n := by
  have hps : portOfSock s1 = portOfSock s0 := by simp [portOfSock, hp, ha, hr]
  refine { mode := h.mode, ports := fun p => ?_, acquiring := fun j sj hj hsj hbj => ?_ }
  · rw [hB, h.ports p]
    constructor
    · rintro ⟨j, sj, hj, rfl⟩
      by_cases e : j = i
      · subst e
        have hsj := hj.row
        rw [hi, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        exact ⟨j, s1, { lt := hj.lt, row := (by rw [hrow']; simp), bound := (by rw [hp]; exact hj.bound),
                        acquiring := (by rw [hb]; exact hj.acquiring), boot := hj.boot }, hps.symm⟩
      · exact ⟨j, sj, { hj with row := by rw [hrow', ite_eq_right e]; exact hj.row }, rfl⟩
    · rintro ⟨j, sj, hj, rfl⟩
      have hsj := hj.row
      rw [hrow'] at hsj
      by_cases e : j = i
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; subst e
        exact ⟨j, s0, { lt := hj.lt, row := hi, bound := (by rw [← hp]; exact hj.bound),
                        acquiring := (by rw [← hb]; exact hj.acquiring), boot := hj.boot }, hps⟩
      · rw [ite_eq_right e] at hsj
        exact ⟨j, sj, { hj with row := hsj }, rfl⟩
  · rw [hrow'] at hsj
    by_cases e : j = i
    · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
      subst hsj; subst e
      have hbs := h.acquiring j s0 hj hi (by rw [← hb]; exact hbj)
      exact { port_ne := by rw [hp]; exact hbs.port_ne, address := by rw [ha]; exact hbs.address,
              remote := by rw [hr]; exact hbs.remote }
    · rw [ite_eq_right e] at hsj
      exact h.acquiring j sj hj hsj hbj

variable {mem} in
/-- `Sim.boot` after the socket at `i` is closed: its permission goes, and
the ports holding the permission lose its port. -/
theorem boot_close
    {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c t B n) (i : Usize) (s0 s1 : Socket M P)
    (hi : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0))
    (hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = if j = i then ok (some s1) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j)
    (h1b : s1.bootstrap = .Off)
    (hother : ∀ j sj, j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some sj) → sj.port ≠ 0#u16 → j ≠ i →
      portOfSock sj ≠ portOfSock s0)
    (hB : ∀ p, p ∈ B' ↔ p ∈ B ∧ p ≠ portOfSock s0) : BootOk mem c t' B' n := by
  refine { mode := h.mode, ports := fun p => ?_, acquiring := fun j sj hj hsj hbj => ?_ }
  · rw [hB, h.ports p]
    have fw : (∃ i s', BootAt mem c t n i s' ∧ p = portOfSock s') → p ≠ portOfSock s0 →
        ∃ i s', BootAt mem c t' n i s' ∧ p = portOfSock s' := by
      rintro ⟨j, sj, hj, rfl⟩ hne
      have e : j ≠ i := by
        intro e; subst e
        have hsj := hj.row
        rw [hi, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; exact hne rfl
      exact ⟨j, sj, { hj with row := by rw [hrow', ite_eq_right e]; exact hj.row }, rfl⟩
    have bw : (∃ i s', BootAt mem c t' n i s' ∧ p = portOfSock s') →
        (∃ i s', BootAt mem c t n i s' ∧ p = portOfSock s') ∧ p ≠ portOfSock s0 := by
      rintro ⟨j, sj, hj, rfl⟩
      have hsj := hj.row
      rw [hrow'] at hsj
      by_cases e : j = i
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; have hbj := hj.acquiring; rw [h1b] at hbj; cases hbj
      · rw [ite_eq_right e] at hsj
        have hin : ∃ i s', BootAt mem c t n i s' ∧ portOfSock sj = portOfSock s' :=
          ⟨j, sj, { hj with row := hsj }, rfl⟩
        exact ⟨hin, hother j sj hj.lt hsj hj.bound e⟩
    exact ⟨fun hp => fw hp.1 hp.2, bw⟩
  · rw [hrow'] at hsj
    by_cases e : j = i
    · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
      subst hsj; rw [h1b] at hbj; cases hbj
    · rw [ite_eq_right e] at hsj
      exact h.acquiring j sj hj hsj hbj

variable {mem} in
/-- `Sim.boot` holds of rows that read the same at every place. -/
theorem boot_same
    {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c t B n) (hB : B' = B) (hsame : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j) :
    BootOk mem c t' B' n := by
  subst hB
  refine { mode := h.mode, ports := fun p => ?_, acquiring := fun j sj hj hsj hbj => ?_ }
  · rw [h.ports p]
    exact ⟨fun ⟨i, s', hb, he⟩ => ⟨i, s', { hb with row := by rw [hsame]; exact hb.row }, he⟩,
      fun ⟨i, s', hb, he⟩ => ⟨i, s', { hb with row := by rw [← hsame]; exact hb.row }, he⟩⟩
  rw [hsame] at hsj
  exact h.acquiring j sj hj hsj hbj

/-- Socket `s1` keeps the port, bootstrap permission, address and remote of `s0`. -/
structure SameSocket (s1 s0 : Socket M P) : Prop where
  /-- The port. -/
  port : s1.port = s0.port
  /-- The bootstrap permission. -/
  bootstrap : s1.bootstrap = s0.bootstrap
  /-- The address. -/
  address : s1.address = s0.address
  /-- The remote. -/
  remote : s1.remote = s0.remote

/-- A socket keeps its own port, permission, address and remote. -/
theorem SameSocket.refl (s : Socket M P) : SameSocket s s := ⟨rfl, rfl, rfl, rfl⟩

theorem SameSocket.portOfSock {s1 s0 : Socket M P} (h : SameSocket s1 s0) :
    UdpLayerSim.portOfSock s1 = UdpLayerSim.portOfSock s0 := by
  simp [UdpLayerSim.portOfSock, h.port, h.address, h.remote]

variable {mem} in
/-- `Sim.boot` holds of rows whose sockets correspond one for one, each
keeping its port, permission, address and remote. -/
theorem boot_congr
    {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c t B n) (hB : B' = B)
    (hfw : ∀ i s0, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0) → ∃ s1, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1) ∧
      SameSocket s1 s0)
    (hbw : ∀ i s1, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1) → ∃ s0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0) ∧
      SameSocket s1 s0) :
    BootOk mem c t' B' n := by
  subst hB
  refine ⟨h.mode, fun p => ?_, fun i s1 hi hs1 hb1 => ?_⟩
  · rw [h.ports p]
    constructor
    · rintro ⟨i, s0, hi, rfl⟩
      obtain ⟨s1, hs1, e⟩ := hfw i s0 hi.lt hi.row
      exact ⟨i, s1, { lt := hi.lt, row := hs1, bound := (by rw [e.port]; exact hi.bound),
                      acquiring := (by rw [e.bootstrap]; exact hi.acquiring), boot := hi.boot }, e.portOfSock.symm⟩
    · rintro ⟨i, s1, hi, rfl⟩
      obtain ⟨s0, hs0, e⟩ := hbw i s1 hi.lt hi.row
      exact ⟨i, s0, { lt := hi.lt, row := hs0, bound := (by rw [← e.port]; exact hi.bound),
                      acquiring := (by rw [← e.bootstrap]; exact hi.acquiring), boot := hi.boot }, e.portOfSock⟩
  · obtain ⟨s0, hs0, e⟩ := hbw i s1 hi hs1
    obtain ⟨a, b, c'⟩ := h.acquiring i s0 hi hs0 (by rw [← e.bootstrap]; exact hb1)
    exact ⟨by rw [e.port]; exact a, by rw [e.address]; exact b, by rw [e.remote]; exact c'⟩

/-- With nothing deferred (`deferred` is the end of time), no datagram of the
first `n` rows of `t` waits. -/
def NoneWaits (t : R) (deferred : U64) (n : Usize) : Prop :=
  deferred = core.num.U64.MAX → ∀ i s', i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s') → s'.waiting = 0#usize

variable {mem} in
/-- `NoneWaits` holds of rows none of whose sockets has datagrams wait where it
had none before. -/
theorem NoneWaits.congr {t t' : R} {deferred : U64} {n : Usize} (h : NoneWaits mem t deferred n)
    (back : ∀ i s1, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1) →
      ∃ s0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0) ∧ (s0.waiting = 0#usize → s1.waiting = 0#usize)) :
    NoneWaits mem t' deferred n := fun quiet i s1 inside read =>
  let ⟨s0, before, keeps⟩ := back i s1 inside read
  keeps (h quiet i s0 inside before)

/-- The layer's interface addresses `s4`, `s6` and host addresses `ad` hold the
configuration `c`: the same addresses, and `c` valid. -/
structure SimConfig (c : Cfg) (s4 : U32) (s6 : U128) (ad : AD) : Prop where
  /-- The IPv4 interface address. -/
  source4 : s4 = c.s4
  /-- The IPv6 interface address. -/
  source6 : s6 = c.s6
  /-- The host's other addresses. -/
  addresses : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs
  /-- The configuration is valid. -/
  cfg_ok : CfgOk c

/-- The layer's state `s`, with its `n` rows, stands for the reading's state
`q`, what it handed up so far being `ups`: the configuration's addresses; each bound socket is one receive port, no two
overlapping, and no other receive port exists; every held datagram is for a receive port; the pending IP SEND error (if any)
matches `q.errors` and is bounded by `q.host.sent`; the ephemeral-port key and counter match `q.ephemeralBinds`; the rows hold
the sockets of `q.sockets` (`SocketsAre`); each row stands for its part (`Row`), the sends of all rows together being the sends
taken; a handle past the rows, or of a place with no row, names none; with nothing deferred no datagram waits (`NoneWaits`); the
memory's bound is the configuration's, and the receive ports that hold the bootstrap permission are the bound sockets that hold
it, each bound to no address and no remote. -/
structure Sim
    (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.addresses
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 64
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n
  sockets : SocketsAre mem s.rows q.sockets
  ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.host.ports.Nodup
  apart : ∀ i j si sj, i.val < n.val → j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some si) →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 → i ≠ j →
    ¬ (portOfSock si).Overlaps (portOfSock sj)
  heldPorts : ∀ h ∈ q.host.held, h.port ∈ q.host.ports
  errs : q.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  sentBound : q.errors.length ≤ q.host.sent
  rows : ∃ g : Nat → List Udp.Host.Taken,
    (∀ i s', i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some s') → Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i s' (g i.val)) ∧
    (∀ i, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none → g i.val = [] ∧ handlePort ups i = nullPort) ∧
    ((List.range n.val).flatMap g).Perm q.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem c s.rows q.host.bootstrap n
  bootstrapMode : s.bootstrap.mode = c.boot
  waits : NoneWaits mem s.rows s.deferred_at n

/-- The rows read back what is written back (`RowsLaw`); a place past the
count holds no row (core's `Rows`: "a place that holds no row of this kind
answers `None`"); and writing back no row where there was none changes
nothing. -/
structure RowsOk : Prop where
  /-- The rows read back what is written back. -/
  law : RowsLaw rowsI
  /-- A place past the count holds no row. -/
  past : ∀ t n i, rowsI.count t = ok n → n.val ≤ i.val → rowsI.row t i = ok none
  /-- Writing back no row where there was none changes nothing. -/
  none_back : ∀ t i back, rowsI.row_mut t i = ok (none, back) → back none = t

end UdpLayerSim
