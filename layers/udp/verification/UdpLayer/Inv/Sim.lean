import RfcFormUdp
import RfcFormUdpReading
import StorageLaws
import LayerRfc
import UdpLayer.Lemmas.Queue
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Inv.EveryUnicast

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

/-- The ICMP message type of the errors IP hands up. -/
abbrev Msg := fictionet_interface_datagrams.IcmpMessage
/-- What IP hands UDP. -/
abbrev Bl := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))
/-- What UDP hands up at an arrival. -/
abbrev Ab := fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) Msg
/-- UDP's refusal of an arrival: Port Unreachable. -/
abbrev Rf := fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8))
/-- A refusal from above. -/
abbrev Ur := fictionet_interface_datagrams_with_ports.RecvError
/-- What UDP asks of IP. -/
abbrev Rd := fictionet_interface_datagrams.IpSend U32 Unit
/-- The error IP answers a SEND it can never carry out with. -/
abbrev Nr := fictionet_interface_datagrams.SendRefusal
/-- A call of the API, with the buffer a receive copies into. -/
abbrev Qy := fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8
/-- The answer to a call, with the buffer after it. -/
abbrev An := Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg) × Slice U8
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
  | .MaxSizes l r t => .maxSizes (toAddress l) (toAddress r) ⟨t.bv⟩
  | .Advise p l r t => .advise p (toAddress l) (toAddress r) ⟨t.bv⟩

/-- The reply a record gives. -/
def replyOf : fictionet_interface_datagrams.Reply fictionet_core.addresses.Address → Udp.Host.Reply
  | .SrcAddr l => .srcAddr (l.map toAddress)
  | .MaxSizes r s => .maxSizes r.val s.val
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
request `req` taken. -/
@[mk_iff sentUp_fields]
structure SentUp (o : fictionet_interface_datagrams.IpSend Unit Unit)
    (rep : Option fictionet_core.addresses.Address) (u : Udp.Host.Up Msg)
    (req : Udp.Host.SendRequest) : Prop where
  /-- `rfc/udp` takes the request. -/
  taken : u = .taken req (rep.map toAddress)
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
  | (some (.Bound o _), _), u => u = .result (.bind (outcomeOf o))
  | (some (.Closed _), _), u => u = .result .closed
  | (some (.Sent (.Sent o rep)), _), u => ∃ req, SentUp o rep u req
  | (some (.Sent (.Refused r)), _), u => u = .result (.send (.refused (udpSendRefusalOf r)))
  | (some (.Reply r), _), u => u = .result (.reply (replyOf r))
  | (some (.Received _ none), _), u => u = .result (.received none)
  | (some (.Received _ (some hl)), out), u => u = .result (.received (some (heldOf hl out.val)))
  | (some (.ReceiveTooSmall _ needed), _), u => u = .result (.receiveTooSmall needed.val)
  | (some (.Bootstrap _ o), _), u => u = .result (.bootstrap (bootstrapOf o))
  | _, _ => False

/-- The configuration: the interface's addresses and sizes (`source4`,
`source6`, `MMS_S` of each family), the octets each receive/send queue holds
at least, the RFC 6056 ephemeral-port key, the populated socket slot count,
and the host's other addresses (`Udp.addresses`). -/
structure Cfg where
  s4 : U32
  s6 : U128
  z4 : Usize
  z6 : Usize
  cap : Nat
  ephemeralKey : Std.Array U8 32#usize
  slotCount : Nat
  addrs : UdpEffect.AddressLists
  boot : Bootstrap

/-- Valid configuration of the UDP layer: each receive queue holds at least
the RFC minimum receive buffer size (`Udp.Host.minReceiveBuffer false`,
RFC 1122 3.3.2 / RFC 8200 5), and any configured interface address is not a
group address (RFC 1122 3.2.1.3), nor any of the host's other addresses,
and the host lists no other IPv4 address while the interface has none. The
addresses may carry `any_ip` or not: `Udp::new` refuses it, and a later
change of the host's addresses may bring it. -/
structure CfgOk (c : Cfg) : Prop where
  /-- Each receive queue holds at least the RFC minimum receive buffer size. -/
  min_receive_buffer : Udp.Host.minReceiveBuffer false ≤ c.cap
  /-- A configured IPv4 interface address is not a group address. -/
  s4_not_group : c.s4 ≠ 0#u32 → group4 c.s4 = ok false
  /-- A configured IPv6 interface address is not a group address. -/
  s6_not_group : c.s6 ≠ 0#u128 → group6 c.s6 = ok false
  /-- Each other IPv4 address of the host is not a group address, and the host
  holds none while the interface has no IPv4 address. -/
  addrs4 : ∀ x ∈ c.addrs.v4.val, group4 x = ok false ∧ (c.s4 = 0#u32 → x = 0#u32)
  /-- Each other IPv6 address of the host is not a group address. -/
  addrs6_not_group : ∀ x ∈ c.addrs.v6.val, group6 x = ok false

/-- The addresses `c` names one by one: the interface's, and the host's
other addresses that are not `0`. -/
def listedAddressesOf (c : Cfg) : List Udp.Host.Address :=
  (if c.s4 = 0#u32 then [] else [toAddress (.V4 (core.num.U32.to_be_bytes c.s4))]) ++
  (if c.s6 = 0#u128 then [] else [toAddress (.V6 (core.num.U128.to_be_bytes c.s6))]) ++
  (c.addrs.v4.val.filter (· != 0#u32)).map (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) ++
  (c.addrs.v6.val.filter (· != 0#u128)).map (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x)))

/-- The host's addresses as UDP has them in its own copy: those `c` names
(`listedAddressesOf`), and with `any_ip` on in that copy every address that
is not zero and not a group address (`everyUnicast`). -/
def hostAddressesOf (c : Cfg) : List Udp.Host.Address :=
  match c.addrs.any_ip with
  | false => listedAddressesOf c
  | true => listedAddressesOf c ++ (everyUnicast ()).map toAddress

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

/-- The host view configured for `c`: `GET_SRCADDR` returns `c.s4` or `c.s6`
when nonzero; `GET_MAXSIZES` returns `(65515, c.z4)` for IPv4 and
`(65535, c.z6)` for IPv6. -/
def hostViewOf (c : Cfg) : Udp.Host.HostView where
  addresses := hostAddressesOf c
  services :=
    { getSrcAddr := fun remote _ =>
        if remote.isV4 then
          if c.s4 = 0#u32 then none else some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))
        else
          if c.s6 = 0#u128 then none else some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))
      getMaxSizes := fun _ remote _ =>
        if remote.isV4 then (Udp.Host.lengthLimit true 0, c.z4.val)
        else (Udp.Host.lengthLimit false 0, c.z6.val) }

/-- The send facts configured for `c`, with `boots` the receive ports that
hold the bootstrap permission: the host's addresses, whether a port of
`boots` is the send's source port, `GET_SRCADDR`'s choice, first-hop `MMS_S`
for the destination's family, and configured send-buffer and IP-options
limits. -/
def sendFactsOf (c : Cfg) (_ports : List Udp.Host.ReceivePort) (boots : List Udp.Host.ReceivePort)
    (req : Udp.Host.SendRequest) : Udp.Host.SendFacts where
  hostAddresses := hostAddressesOf c
  bootstrap := boots.any (fun p => p.port == req.srcPort)
  ownsSourcePort := true
  chosenSource :=
    if req.destination.isV4 then
      if c.s4 = 0#u32 then none else some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))
    else
      if c.s6 = 0#u128 then none else some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))
  mmsS := if req.destination.isV4 then c.z4.val else c.z6.val
  localFragmentation := false
  sendBuffer := some c.cap
  maxOptions := some 0

/-- The RFC 6056 Algorithm 1 ephemeral-port configuration used by `Udp::bind`. -/
def ephemeralFacts : Udp.Ephemeral.Facts :=
  { range := Udp.Ephemeral.Range.whole, algorithm := .simple }

/-- Environment draw corresponding to `ephemeral_draw key (k % 2^64)`. -/
noncomputable def ephemeralDrawOf (key : Std.Array U8 32#usize) (k : Nat) (_ : List Udp.Host.ReceivePort)
    (_ : Udp.Host.BindRequest) : Udp.Ephemeral.Draw := by
  classical
  let step : U64 := UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))
  exact if h : ∃ r, ephemeral_draw key step = ok r then
    { rand := (Classical.choose h).val }
  else { rand := 0 }

/-- The octets of IP options in front of a received datagram's data. -/
def optLen (m : Meta) : Nat :=
  match m.entry with
  | .Datagram _ _ k => k.val
  | .Outbound .. => 0

/-- The datagram a receive queue's entry holds, for the socket `s`, its run
in `pay` holding its IP options then its data. -/
def heldOfEntry {M P : Type} (s : Socket M P) (pay : List U8) (m : Meta) : Udp.Host.Held :=
  { port := portOfSock s
    datagram :=
      { srcPort := if m.port.val = 0 then none else some m.port.val
        dstPort := s.port.val
        data := octs ((octetsOf pay m).drop (optLen m))
        addrs := ipPair m.remote m.local
        checksummed := (match m.entry with
          | .Datagram _ .Checked _ => true
          | _ => false)
        specificDestination := (match m.entry with
          | .Datagram sp _ _ => sp.map addrOcts
          | _ => none) }
    options := octs ((octetsOf pay m).take (optLen m))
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

/-- The entry `m` of a send queue names a source the layer checked: its
source check `check` neither `SourceCheck::Unspecified` nor
`SourceCheck::Revoked`, its source resolved, and
held (`source_ok`) or another of the host's addresses (`SourceCheck::Held`). -/
structure CheckedSource (c : Cfg) (m : Meta) (check : SourceCheck) : Prop where
  /-- The entry carries a source check. -/
  specified : check ≠ SourceCheck.Unspecified
  /-- It was not queued under a bootstrap permission. -/
  not_revoked : check ≠ SourceCheck.Revoked
  /-- Its source resolves to itself. -/
  resolved : resolved m.local c.s4 c.s6 = ok m.local
  /-- The source is held, or another of the host's addresses. -/
  held : source_ok m.local m.remote c.s4 c.s6 = ok true ∨
    (OtherAddr c.addrs m.local m.remote ∧ check = SourceCheck.Held)

/-- The entry `m` carries the parts `o` of the send `req`: its Source Port,
TOS, TTL and DF flag, and its synchronously validated and resolved source
address (`m.local`): one `source_ok` accepts, or another of the host's
addresses, its source check then set; or the bootstrap source (`BootSource`),
or that source under a permission that has ended (`RevokedSource`). -/
structure OutboundOk (c : Cfg) (m : Meta) (req : Udp.Host.SendRequest) (o : Outbound) : Prop where
  /-- The entry is `Entry::Outbound` with the parts `o`. -/
  entry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df
  /-- Its Source Port. -/
  src_port : o.srcPort.val = req.srcPort
  /-- Its TOS. -/
  tos : o.tos.val = Udp.Host.sendTos req.tos
  /-- Its TTL. -/
  ttl : o.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = req.ttl
  /-- Its DF flag. -/
  df : Udp.Host.udpDfMode o.df = req.dfMode
  /-- Its source: checked and resolved, the bootstrap source, or the bootstrap
  source under a permission that has ended. -/
  source : CheckedSource c m o.check ∨ BootSource c m req o.check ∨ RevokedSource c m req o.check

/-- Whether the entry `m` was queued from 0.0.0.0 under a bootstrap permission
that has since ended (`SourceCheck::Revoked`). -/
def revokedEntry (m : Meta) : Bool :=
  match m.entry with
  | .Outbound _ .Revoked _ _ _ => true
  | _ => false

/-- An `Entry::Outbound` entry is revoked exactly when its source check is. -/
theorem revokedEntry_iff {m : Meta} {sp : U16} {sc : SourceCheck} {tos : U8} {ttl : Option U8}
    {df : fictionet_interface_datagrams.DfMode} (h : m.entry = .Outbound sp sc tos ttl df) :
    revokedEntry m = true ↔ sc = SourceCheck.Revoked := by
  unfold revokedEntry; rw [h]; cases sc <;> simp

/-- An `Entry::Outbound` entry whose source check is not `Revoked` is not revoked. -/
theorem revokedEntry_false {m : Meta} {sp : U16} {sc : SourceCheck} {tos : U8} {ttl : Option U8}
    {df : fictionet_interface_datagrams.DfMode} (h : m.entry = .Outbound sp sc tos ttl df)
    (hr : sc ≠ SourceCheck.Revoked) : false = revokedEntry m := by
  symm
  rw [Bool.eq_false_iff]
  exact fun h' => hr ((revokedEntry_iff h).1 h')

/-- A send queue's entry, its run in `pay`, stands for the accepted send `p`
(its request, reported source, and whether its permission ended): its Source
Port, TOS, TTL, and DF flag (`OutboundOk`), destination and port, data, empty
IP options, its synchronously validated and resolved source address
(`m.local`, `Entry::Outbound`'s `source`), and its permission ended exactly
when the entry is `SourceCheck::Revoked`. -/
structure SendOf (c : Cfg) (pay : List U8) (m : Meta)
    (p : Udp.Host.Taken) : Prop where
  /-- The entry is `Entry::Outbound` and carries the send's parts. -/
  outbound : ∃ o : Outbound, OutboundOk c m p.req o
  /-- Its destination. -/
  destination : toAddress m.remote = p.req.destination
  /-- Its Destination Port. -/
  dst_port : m.port.val = p.req.dstPort
  /-- Its data. -/
  data : octs (octetsOf pay m) = p.req.data
  /-- No IP options and no receiver limit. -/
  no_options : p.req.options = [] ∧ p.req.receiverLimit = none
  /-- The reported source. -/
  reported : p.source = some (toAddress m.local)
  /-- `rfc/udp`'s source for the send. -/
  source : Udp.Host.sendSource (sendFactsOf c [] [] p.req) p.req = some (toAddress m.local)
  /-- The datagram fits UDP's length. -/
  fits : m.len.val + 8 ≤ Udp.maxLength
  /-- Its bootstrap permission ended exactly when the entry is revoked. -/
  ended : p.ended = revokedEntry m

/-- The entry `m` is `Entry::Datagram` from `sp`, with the checksum flag
`ch` and `k` octets of IP options, which fit in the entry. -/
structure DatagramAt (m : Meta) (sp : Option fictionet_core.addresses.Address) (ch : Checksummed)
    (k : Usize) : Prop where
  /-- The entry is a datagram. -/
  entry : m.entry = .Datagram sp ch k
  /-- Its IP options fit in it. -/
  options_le : k.val ≤ m.len.val

/-- A socket's receive queue `s.rx` reads as the entries `es`, `met`, `pay`
and stands for its part of the datagrams `kept` that `rfc/udp` holds: at
least `c.cap` octets; each entry a datagram; none when unbound; oldest
first, the datagrams of `kept` for its port. -/
structure RxQueue (c : Cfg) (kept : List Udp.Host.Held) (s : Socket M P) (es : List Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop where
  /-- The queue reads as `es`, `met`, `pay`. -/
  view : View refM refP s.rx es met pay
  /-- It holds at least `c.cap` octets. -/
  cap : c.cap ≤ pay.length
  /-- Each entry is a datagram whose IP options fit in it. -/
  datagrams : ∀ m ∈ es, ∃ sp ch k, DatagramAt m sp ch k
  /-- An unbound socket holds no datagram. -/
  unbound : s.port = 0#u16 → es = []
  /-- A bound socket holds, oldest first, the datagrams `rfc/udp` holds for its port. -/
  held : s.port ≠ 0#u16 →
    kept.filter (fun h => decide (h.port = portOfSock s)) = es.map (heldOfEntry s pay.val)

/-- A send queue `tx` reads as the entries `es`, `met`, `pay`, holds at least
`c.cap` octets, and stands for the sends `g`, one entry each. -/
structure TxQueue (c : Cfg) (tx : Queue M P) (g : List Udp.Host.Taken)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  /-- The queue reads as `es`, `met`, `pay`. -/
  view : View refM refP tx es met pay
  /-- It holds at least `c.cap` octets. -/
  cap : c.cap ≤ pay.length
  /-- Each entry stands for one send of `g`. -/
  sends : List.Forall₂ (SendOf c pay.val) es g

variable {refM} {refP} in
/-- `RxQueue` reads only the socket's receive queue, port, address and remote. -/
theorem RxQueue.socket {c : Cfg} {kept : List Udp.Host.Held} {s s' : Socket M P}
    (h : ∃ es met pay, RxQueue refM refP c kept s es met pay) (e1 : s'.rx = s.rx)
    (e2 : s'.port = s.port) (e3 : s'.address = s.address) (e4 : s'.remote = s.remote) :
    ∃ es met pay, RxQueue refM refP c kept s' es met pay := by
  obtain ⟨es, met, pay, h⟩ := h
  have hp : portOfSock s' = portOfSock s := by simp [portOfSock, e2, e3, e4]
  have he : heldOfEntry s' pay.val = heldOfEntry s pay.val := by
    funext m; simp [heldOfEntry, hp, e2]
  exact ⟨es, met, pay,
    { view := by rw [e1]; exact h.view, cap := h.cap, datagrams := h.datagrams,
      unbound := fun e => h.unbound (by rw [← e2]; exact e),
      held := fun e => by rw [hp, he]; exact h.held (by rw [← e2]; exact e) }⟩

/-- One socket stands for its part of the reading's state: its handle names
its receive port (none when unbound); its receive queue holds, oldest first,
the datagrams `rfc/udp` holds for that port (none when unbound), in at least
`c.cap` octets; its send queue holds the sends `g`, one entry each, in at
least `c.cap` octets. -/
structure Row
    (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
    (i : Usize) (s : Socket M P) (g : List Udp.Host.Taken) :
    Prop where
  handle : handlePort ups i = if s.port = 0#u16 then nullPort else portOfSock s
  rx : ∃ es met pay, RxQueue refM refP c q.host.held s es met pay
  tx : ∃ es met pay, TxQueue refM refP c s.tx g es met pay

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

/-- The layer's interface addresses `s4`, `s6`, sizes `z4`, `z6`, host
addresses `ad`, and pending IP SEND error `se` at `seAt` hold the
configuration `c`: the same addresses and sizes, an error not at `UNFIT` (or
none), and `c` valid. -/
structure SimConfig (c : Cfg) (s4 : U32) (s6 : U128) (z4 z6 : Usize) (ad : AD) (se : Option Nr)
    (seAt : Usize) : Prop where
  /-- The IPv4 interface address. -/
  source4 : s4 = c.s4
  /-- The IPv6 interface address. -/
  source6 : s6 = c.s6
  /-- IPv4's `MMS_S`. -/
  size4_max : z4 = c.z4
  /-- IPv6's `MMS_S`. -/
  size6_max : z6 = c.z6
  /-- The host's other addresses. -/
  addresses : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs
  /-- No pending IP SEND error, or one not at `UNFIT`. -/
  send_error : se = none ∨ seAt ≠ UNFIT
  /-- The configuration is valid. -/
  cfg_ok : CfgOk c

/-- The layer's state `s`, with its `n` rows, stands for the reading's state
`q`, what it handed up so far being `ups`: the configuration's addresses and
sizes; each bound socket is one receive port, no two overlapping, and no
other receive port exists; every held datagram is for a receive port; the
pending IP SEND error (if any) matches `q.errors` and is bounded by
`q.host.sent`; the ephemeral-port key and counter match `q.ephemeralBinds`;
the populated socket slot count matches `c.slotCount`; each row stands for
its part (`Row`), the sends of all rows together being the sends taken; a
handle past the rows, or of a place with no row, names none; the memory's
bound is the configuration's, and the receive ports that hold the bootstrap
permission are the bound sockets that hold it, each bound to no address and
no remote. -/
structure Sim
    (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses s.send_error
    s.send_error_at
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 64
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n
  slots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows = c.slotCount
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
