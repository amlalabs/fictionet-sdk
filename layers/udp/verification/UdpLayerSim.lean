import UdpQueue
import UdpEphemeral
import UdpLayerCalls
import RfcFormUdp
import RfcFormUdpReading
import StorageLaws
import LayerRfc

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
* `Sim`: the layer's state stands for the reading's: each bound socket is one
  receive port, no two overlapping, and no other receive port exists; each
  receive queue holds, oldest first, the datagrams `rfc/udp` holds for its
  port (an unbound socket holds none); the send queues together hold the sends
  taken (`Run.sending`), each entry standing for one send; each handle names
  the receive port of its socket, or none.
* `bind_sim`: a bind the layer admits (a socket is free) is `rfc/udp`'s bind
  rule, and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxErrors 3000

namespace UdpLayerSim

/-! ## The layer's items -/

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

/-! ## Reading the items as `rfc/udp`'s -/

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
    dontFragment := r.dont_fragment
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
  | .TooLarge => .tooLarge
  | .LocalNetwork => .localNetwork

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

/-- An answer to a call stands for this result of `rfc/udp`. -/
def answerUp : An → Udp.Host.Up Msg → Prop
  | (some (.Bound o _), _), u => u = .result (.bind (outcomeOf o))
  | (some (.Closed _), _), u => u = .result .closed
  | (some (.Sent (.Sent o rep)), _), u => ∃ req, u = .taken req (rep.map toAddress) ∧
      toAddress o.destination = req.destination ∧ o.tos.val = Udp.Host.sendTos req.tos ∧
      o.hop_limit.map (·.val) = req.ttl.map UInt8.toNat ∧
      o.dont_fragment = req.dontFragment
  | (some (.Sent (.Refused r)), _), u => u = .result (.send (.refused (udpSendRefusalOf r)))
  | (some (.Reply r), _), u => u = .result (.reply (replyOf r))
  | (some (.Received _ none), _), u => u = .result (.received none)
  | (some (.Received _ (some hl)), out), u => u = .result (.received (some (heldOf hl out.val)))
  | (some (.ReceiveTooSmall _ needed), _), u => u = .result (.receiveTooSmall needed.val)
  | (some (.Bootstrap _ o), _), u => u = .result (.bootstrap (bootstrapOf o))
  | _, _ => False

/-! ## The configuration and the queues read as `rfc/udp`'s -/

/-- The configuration: the interface's addresses and sizes (`source4`,
`source6`, `MMS_S` of each family), the octets each receive/send queue holds
at least, the key of the RFC 6056 ephemeral ports, the populated socket slot count,
and the host's other addresses (`Udp.addresses`). -/
structure Cfg where
  s4 : U32
  s6 : U128
  z4 : Usize
  z6 : Usize
  cap : Nat
  ephemeralKey : Std.Array U8 32#usize
  slotCount : Nat
  addrs : memory.Addresses (Slice U32) (Slice U128)
  boot : Bootstrap

/-- Valid configuration of the UDP layer: each receive queue holds at least
the RFC minimum receive buffer size (`Udp.Host.minReceiveBuffer false`,
RFC 1122 3.3.2 / RFC 8200 5), and any configured interface address is not a
group address (RFC 1122 3.2.1.3), nor any of the host's other addresses,
and the host holds no other IPv4 address while the interface has none. -/
def CfgOk (c : Cfg) : Prop :=
  Udp.Host.minReceiveBuffer false ≤ c.cap ∧
  (c.s4 ≠ 0#u32 → group4 c.s4 = ok false) ∧
  (c.s6 ≠ 0#u128 → group6 c.s6 = ok false) ∧
  (∀ x ∈ c.addrs.v4.val, group4 x = ok false ∧ (c.s4 = 0#u32 → x = 0#u32)) ∧
  (∀ x ∈ c.addrs.v6.val, group6 x = ok false)

/-- The host view configured for `c`: `GET_SRCADDR` returns `c.s4` or `c.s6`
when nonzero; `GET_MAXSIZES` returns `(65515, c.z4)` for IPv4 and
`(65535, c.z6)` for IPv6. -/
def hostAddressesOf (c : Cfg) : List Udp.Host.Address :=
  (if c.s4 = 0#u32 then [] else [toAddress (.V4 (core.num.U32.to_be_bytes c.s4))]) ++
  (if c.s6 = 0#u128 then [] else [toAddress (.V6 (core.num.U128.to_be_bytes c.s6))]) ++
  (c.addrs.v4.val.filter (· != 0#u32)).map (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) ++
  (c.addrs.v6.val.filter (· != 0#u128)).map (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x)))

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

/-- A send queue's entry, its run in `pay`, stands for the accepted send `p`
`(req, reportedSource)`: its Source Port, TOS, TTL, and DF flag, destination
and port, data, empty IP options, and its synchronously validated and resolved
source address (`m.local`): one `source_ok` accepts, or another of the host's
addresses, its source check then set (`Entry::Outbound`'s `source`). -/
def SendOf (c : Cfg) (pay : List U8) (m : Meta)
    (p : Udp.Host.SendRequest × Option Udp.Host.Address) : Prop :=
  let req := p.1
  (∃ sp sc tos hl df, m.entry = .Outbound sp sc tos hl df ∧ sp.val = req.srcPort ∧
    tos.val = Udp.Host.sendTos req.tos ∧ hl.map (fun t => (⟨t.bv⟩ : UInt8)) = req.ttl ∧
    df = req.dontFragment ∧
    ((sc ≠ SourceCheck.Unspecified ∧ resolved m.local c.s4 c.s6 = ok m.local ∧
      (source_ok m.local m.remote c.s4 c.s6 = ok true ∨
        (OtherAddr c.addrs.v4 c.addrs.v6 m.local m.remote ∧ sc = SourceCheck.Held))) ∨
     (sc = SourceCheck.Unspecified ∧ c.boot = .Acquiring ∧
      (toAddress m.local).isV4 = true ∧ (toAddress m.local).zero = true ∧
      bootSendOf .Acquiring m.local m.remote = true ∧ req.source = some (toAddress m.local)))) ∧
  toAddress m.remote = req.destination ∧ m.port.val = req.dstPort ∧
  octs (octetsOf pay m) = req.data ∧ (req.options = [] ∧ req.receiverLimit = none) ∧
  p.2 = some (toAddress m.local) ∧
  Udp.Host.sendSource (sendFactsOf c [] [] req) req = some (toAddress m.local) ∧
  m.len.val + 8 ≤ Udp.maxLength

/-- One socket stands for its part of the reading's state: its handle names
its receive port (none when unbound); its receive queue holds, oldest first,
the datagrams `rfc/udp` holds for that port (none when unbound), in at least
`c.cap` octets; its send queue holds the sends `g`, one entry each, in at
least `c.cap` octets. -/
structure Row {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
    (i : Usize) (s : Socket M P) (g : List (Udp.Host.SendRequest × Option Udp.Host.Address)) :
    Prop where
  handle : handlePort ups i = if s.port = 0#u16 then nullPort else portOfSock s
  rx : ∃ es met pay, View refM refP s.rx es met pay ∧ c.cap ≤ pay.length ∧
    (∀ m ∈ es, ∃ sp ch k, m.entry = .Datagram sp ch k ∧ k.val ≤ m.len.val) ∧
    (s.port = 0#u16 → es = []) ∧
    (s.port ≠ 0#u16 →
      q.host.held.filter (fun h => decide (h.port = portOfSock s)) = es.map (heldOfEntry s pay.val))
  tx : ∃ es met pay, View refM refP s.tx es met pay ∧ c.cap ≤ pay.length ∧
    List.Forall₂ (SendOf c pay.val) es g

/-- What `Sim.boot` says of rows `t` and the bootstrap ports `B`. -/
abbrev BootOk {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (BOOT : Result Bootstrap)
    (c : Cfg) (t : R) (B : List Udp.Host.ReceivePort) (n : Usize) : Prop :=
  BOOT = ok c.boot ∧
    (∀ p, p ∈ B ↔ ∃ i s', i.val < n.val ∧ rowsI.row t i = ok (some s') ∧
      s'.port ≠ 0#u16 ∧ s'.bootstrap = .Acquiring ∧ c.boot = .Acquiring ∧ p = portOfSock s') ∧
    (∀ i s', i.val < n.val → rowsI.row t i = ok (some s') → s'.bootstrap = .Acquiring →
      s'.port ≠ 0#u16 ∧ s'.address = none ∧ s'.remote = none)

/-- `Sim.boot` holds of rows whose sockets, one place replaced, keep their
port, permission, address and remote. -/
theorem boot_replace {M P R : Type} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {BOOT : Result Bootstrap} {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk rowsI BOOT c t B n) (hB : B' = B) (i : Usize) (s0 s1 : Socket M P)
    (hi : rowsI.row t i = ok (some s0))
    (hrow' : ∀ j, rowsI.row t' j = if j = i then ok (some s1) else rowsI.row t j)
    (hp : s1.port = s0.port) (hb : s1.bootstrap = s0.bootstrap) (ha : s1.address = s0.address)
    (hr : s1.remote = s0.remote) : BootOk rowsI BOOT c t' B' n := by
  have hps : portOfSock s1 = portOfSock s0 := by simp [portOfSock, hp, ha, hr]
  refine ⟨h.1, fun p => ?_, fun j sj hj hsj hbj => ?_⟩
  · rw [hB, h.2.1 p]
    constructor
    · rintro ⟨j, sj, hj, hsj, hpj, hbj, hc, rfl⟩
      by_cases e : j = i
      · subst e
        rw [hi, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        exact ⟨j, s1, hj, by rw [hrow']; simp, by rw [hp]; exact hpj, by rw [hb]; exact hbj, hc, hps.symm⟩
      · exact ⟨j, sj, hj, by rw [hrow', ite_eq_right e]; exact hsj, hpj, hbj, hc, rfl⟩
    · rintro ⟨j, sj, hj, hsj, hpj, hbj, hc, rfl⟩
      rw [hrow'] at hsj
      by_cases e : j = i
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; subst e
        exact ⟨j, s0, hj, hi, by rw [← hp]; exact hpj, by rw [← hb]; exact hbj, hc, hps⟩
      · rw [ite_eq_right e] at hsj
        exact ⟨j, sj, hj, hsj, hpj, hbj, hc, rfl⟩
  · rw [hrow'] at hsj
    by_cases e : j = i
    · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
      subst hsj; subst e
      obtain ⟨h1, h2, h3⟩ := h.2.2 j s0 hj hi (by rw [← hb]; exact hbj)
      exact ⟨by rw [hp]; exact h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩
    · rw [ite_eq_right e] at hsj
      exact h.2.2 j sj hj hsj hbj

/-- `Sim.boot` after the socket at `i` is closed: its permission goes, and
the ports holding the permission lose its port. -/
theorem boot_close {M P R : Type} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {BOOT : Result Bootstrap} {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk rowsI BOOT c t B n) (i : Usize) (s0 s1 : Socket M P)
    (hi : rowsI.row t i = ok (some s0))
    (hrow' : ∀ j, rowsI.row t' j = if j = i then ok (some s1) else rowsI.row t j)
    (h1b : s1.bootstrap = .Off)
    (hother : ∀ j sj, j.val < n.val → rowsI.row t j = ok (some sj) → sj.port ≠ 0#u16 → j ≠ i →
      portOfSock sj ≠ portOfSock s0)
    (hB : ∀ p, p ∈ B' ↔ p ∈ B ∧ p ≠ portOfSock s0) : BootOk rowsI BOOT c t' B' n := by
  refine ⟨h.1, fun p => ?_, fun j sj hj hsj hbj => ?_⟩
  · rw [hB, h.2.1 p]
    constructor
    · rintro ⟨⟨j, sj, hj, hsj, hpj, hbj, hc, rfl⟩, hne⟩
      have e : j ≠ i := by
        intro e; subst e
        rw [hi, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; exact hne rfl
      exact ⟨j, sj, hj, by rw [hrow', ite_eq_right e]; exact hsj, hpj, hbj, hc, rfl⟩
    · rintro ⟨j, sj, hj, hsj, hpj, hbj, hc, rfl⟩
      rw [hrow'] at hsj
      by_cases e : j = i
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; rw [h1b] at hbj; cases hbj
      · rw [ite_eq_right e] at hsj
        exact ⟨⟨j, sj, hj, hsj, hpj, hbj, hc, rfl⟩, hother j sj hj hsj hpj e⟩
  · rw [hrow'] at hsj
    by_cases e : j = i
    · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
      subst hsj; rw [h1b] at hbj; cases hbj
    · rw [ite_eq_right e] at hsj
      exact h.2.2 j sj hj hsj hbj

/-- `Sim.boot` holds of rows that read the same at every place. -/
theorem boot_same {M P R : Type} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {BOOT : Result Bootstrap} {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk rowsI BOOT c t B n) (hB : B' = B) (hsame : ∀ j, rowsI.row t' j = rowsI.row t j) :
    BootOk rowsI BOOT c t' B' n := by
  subst hB
  refine ⟨h.1, fun p => by rw [h.2.1 p]; simp [hsame], fun j sj hj hsj hbj => ?_⟩
  rw [hsame] at hsj
  exact h.2.2 j sj hj hsj hbj

/-- `Sim.boot` holds of rows whose sockets correspond one for one, each
keeping its port, permission, address and remote. -/
theorem boot_congr {M P R : Type} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {BOOT : Result Bootstrap} {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk rowsI BOOT c t B n) (hB : B' = B)
    (hfw : ∀ i s0, i.val < n.val → rowsI.row t i = ok (some s0) → ∃ s1, rowsI.row t' i = ok (some s1) ∧
      s1.port = s0.port ∧ s1.bootstrap = s0.bootstrap ∧ s1.address = s0.address ∧ s1.remote = s0.remote)
    (hbw : ∀ i s1, i.val < n.val → rowsI.row t' i = ok (some s1) → ∃ s0, rowsI.row t i = ok (some s0) ∧
      s1.port = s0.port ∧ s1.bootstrap = s0.bootstrap ∧ s1.address = s0.address ∧ s1.remote = s0.remote) :
    BootOk rowsI BOOT c t' B' n := by
  subst hB
  refine ⟨h.1, fun p => ?_, fun i s1 hi hs1 hb1 => ?_⟩
  · rw [h.2.1 p]
    constructor
    · rintro ⟨i, s0, hi, hs0, hp, hb, hc, rfl⟩
      obtain ⟨s1, hs1, e1, e2, e3, e4⟩ := hfw i s0 hi hs0
      exact ⟨i, s1, hi, hs1, by rw [e1]; exact hp, by rw [e2]; exact hb, hc,
        by simp [portOfSock, e1, e3, e4]⟩
    · rintro ⟨i, s1, hi, hs1, hp, hb, hc, rfl⟩
      obtain ⟨s0, hs0, e1, e2, e3, e4⟩ := hbw i s1 hi hs1
      exact ⟨i, s0, hi, hs0, by rw [← e1]; exact hp, by rw [← e2]; exact hb, hc,
        by simp [portOfSock, e1, e3, e4]⟩
  · obtain ⟨s0, hs0, e1, e2, e3, e4⟩ := hbw i s1 hi hs1
    obtain ⟨a, b, c'⟩ := h.2.2 i s0 hi hs0 (by rw [← e2]; exact hb1)
    exact ⟨by rw [e1]; exact a, by rw [e3]; exact b, by rw [e4]; exact c'⟩

/-- The layer's state `s`, with its `n` rows, stands for the reading's state
`q`, what it handed up so far being `ups`: the configuration's addresses and
sizes; each bound socket is one receive port, no two overlapping, and no
other receive port exists; every held datagram is for a receive port; the
pending IP SEND error (if any) matches `q.errors` and is bounded by
`q.host.sent`; the ephemeral-port seed and counter match `q.ephemeralBinds`;
the populated socket slot count matches `c.slotCount`; each row stands for
its part (`Row`), the sends of all rows together being the sends taken; a
handle past the rows, or of a place with no row, names none; the memory's
bound is the configuration's, and the receive ports that hold the bootstrap
permission are the bound sockets that hold it, each bound to no address and
no remote. -/
structure Sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : s.source4 = c.s4 ∧ s.source6 = c.s6 ∧
    s.size4_max = c.z4 ∧ s.size6_max = c.z6 ∧
    (addrL.ipv4 s.addresses = ok c.addrs.v4 ∧ addrL.ipv6 s.addresses = ok c.addrs.v6) ∧ (s.send_error = none ∨ s.send_error_at ≠ UNFIT) ∧
    CfgOk c
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 64
  count : rowsI.count s.rows = ok n
  slots : Udp.Host.udpSlotCount rowsI s.rows = c.slotCount
  ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', i.val < n.val ∧ rowsI.row s.rows i = ok (some s') ∧
    s'.port ≠ 0#u16 ∧ p = portOfSock s'
  nodup : q.host.ports.Nodup
  apart : ∀ i j si sj, i.val < n.val → j.val < n.val → rowsI.row s.rows i = ok (some si) →
    rowsI.row s.rows j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 → i ≠ j →
    ¬ (portOfSock si).Overlaps (portOfSock sj)
  heldPorts : ∀ h ∈ q.host.held, h.port ∈ q.host.ports
  errs : q.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  sentBound : q.errors.length ≤ q.host.sent
  rows : ∃ g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address),
    (∀ i s', i.val < n.val → rowsI.row s.rows i = ok (some s') → Row refM refP c q ups i s' (g i.val)) ∧
    (∀ i, i.val < n.val → rowsI.row s.rows i = ok none → g i.val = [] ∧ handlePort ups i = nullPort) ∧
    ((List.range n.val).flatMap g).Perm q.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk rowsI BOOT c s.rows q.host.bootstrap n
  bootstrapMode : s.bootstrap.mode = c.boot

/-- The rows read back what is written back (`RowsLaw`); a place past the
count holds no row (core's `Rows`: "a place that holds no row of this kind
answers `None`"); and writing back no row where there was none changes
nothing. -/
def RowsOk {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) : Prop :=
  RowsLaw rowsI ∧ (∀ t n i, rowsI.count t = ok n → n.val ≤ i.val → rowsI.row t i = ok none) ∧
    ∀ t i back, rowsI.row_mut t i = ok (none, back) → back none = t

/-! ## Facts about the readings -/

theorem toAddress_octets' (x : fictionet_core.addresses.Address) :
    (toAddress x).octets = addrOcts x := by
  cases x <;> rfl

theorem toAddress_inj {x y : fictionet_core.addresses.Address} (h : toAddress x = toAddress y) :
    x = y := by
  apply addrOcts_inj
  rw [← toAddress_octets', ← toAddress_octets', h]

theorem map_toAddress_inj {x y : Option fictionet_core.addresses.Address}
    (h : x.map toAddress = y.map toAddress) : x = y := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp at h ⊢
  exact toAddress_inj h

theorem remoteOf_inj {x y : Option (fictionet_core.addresses.Address × U16)}
    (h : remoteOf x = remoteOf y) : x = y := by
  rcases x with _ | ⟨a, p⟩ <;> rcases y with _ | ⟨b, r⟩ <;> simp [remoteOf] at h ⊢
  exact ⟨toAddress_inj h.1, UScalar.eq_of_val_eq h.2⟩

theorem bound_to_some (a d : fictionet_core.addresses.Address) :
    ∃ b, bound_to (some a) d = ok b ∧ (b = true ↔ a = d) := by
  obtain ⟨b, hb, hbv⟩ := bound_to_spec (some a) d
  refine ⟨b, hb, ?_⟩
  simp only [localOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or] at hbv
  rw [hbv]
  exact ⟨addrOcts_inj, fun e => by rw [e]⟩

@[simp] theorem toAddress_inj_iff {x y : fictionet_core.addresses.Address} :
    toAddress x = toAddress y ↔ x = y :=
  ⟨toAddress_inj, fun e => by rw [e]⟩

theorem u16_val_inj {x y : U16} : x.val = y.val ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq h, fun e => by rw [e]⟩

open Classical in
theorem bound_to_some_eq (a d : fictionet_core.addresses.Address) :
    bound_to (some a) d = ok (decide (a = d)) := by
  obtain ⟨b, hb, hbv⟩ := bound_to_some a d
  rw [hb]
  cases b
  · have : ¬ a = d := fun e => absurd (hbv.2 e) (by simp)
    simp [this]
  · simp [hbv.1 rfl]

theorem port_family_spec (address : Option fictionet_core.addresses.Address)
    (remote : Option (fictionet_core.addresses.Address × U16)) :
    port_family address remote =
      ok (Udp.Host.ReceivePort.family ⟨address.map toAddress, 0, remoteOf remote⟩) := by
  rcases address with _ | ⟨_⟩ | ⟨_⟩ <;> rcases remote with _ | ⟨⟨_⟩ | ⟨_⟩, _⟩ <;> rfl

/-- `overlaps` is `rfc/udp`'s `ReceivePort.Overlaps`. -/
theorem overlaps_spec (rp : fictionet_interface_datagrams_with_ports.ReceivePort)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ b, overlaps rp req = ok b ∧
      (b = true ↔ (portOfRec rp).Overlaps (bindOf req).receivePort) := by
  rcases rp with ⟨ra, rport, rr⟩
  rcases req with ⟨qa, qport, qr⟩
  let mAddr : Result Bool :=
    match ra with
    | none => ok true
    | some _ => match qa with
      | none => ok true
      | some asked => bound_to ra asked
  let mRem : Result Bool :=
    match rr with
    | none => ok true
    | some p => match qr with
      | none => ok true
      | some p1 => do
          let (mine, mine_port) := p
          let (asked, asked_port) := p1
          let b ← bound_to (some mine) asked
          ok ((mine_port = asked_port) && b)
  let f1 := (portOfRec ⟨ra, rport, rr⟩).family
  let f2 := (bindOf ⟨qa, qport, qr⟩).receivePort.family
  let mFam : Result Bool :=
    match f1 with
    | none => ok true
    | some a => match f2 with
      | none => ok true
      | some b => ok (a = b)
  have haddr : ∃ b1, mAddr = ok b1 ∧
      (b1 = true ↔ ra.map toAddress = none ∨ qa.map toAddress = none ∨
        ra.map toAddress = qa.map toAddress) := by
    dsimp only [mAddr]
    rcases ra with _ | a <;> rcases qa with _ | b <;> simp [bound_to_some_eq]
  have hrem : ∃ b2, mRem = ok b2 ∧
      (b2 = true ↔ remoteOf rr = none ∨ remoteOf qr = none ∨ remoteOf rr = remoteOf qr) := by
    dsimp only [mRem]
    rcases rr with _ | ⟨x, xp⟩ <;> rcases qr with _ | ⟨y, yp⟩ <;>
      simp [bound_to_some_eq, remoteOf, u16_val_inj]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hf1 : port_family ra rr = ok f1 := port_family_spec ra rr
  have hf2 : port_family qa qr = ok f2 := port_family_spec qa qr
  have hfam : ∃ b3, mFam = ok b3 ∧ (b3 = true ↔ f1 = none ∨ f2 = none ∨ f1 = f2) := by
    dsimp only [mFam]
    cases f1 <;> cases f2 <;> simp
  obtain ⟨b1, hb1, hb1v⟩ := haddr
  obtain ⟨b2, hb2, hb2v⟩ := hrem
  obtain ⟨b3, hb3, hb3v⟩ := hfam
  refine ⟨(((rport = qport) && b1) && b2) && b3, ?_, ?_⟩
  · have hstep : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β},
        x = ok a → f a = y → (x >>= f) = y := fun h1 h2 => by simp [h1, h2]
    unfold overlaps
    dsimp only
    apply hstep (by rcases ra with _ | a <;> rcases qa with _ | b <;> exact hb1)
    apply hstep (by rcases rr with _ | ⟨x, xp⟩ <;> rcases qr with _ | ⟨y, yp⟩ <;> exact hb2)
    apply hstep hf1
    apply hstep hf2
    apply hstep (a := b3) (by
      dsimp only [mFam] at hb3
      cases hf1' : f1 <;> cases hf2' : f2 <;> rw [hf1', hf2'] at hb3 <;> exact hb3)
    rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hb1v, hb2v, hb3v, Udp.Host.ReceivePort.Overlaps]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨congrArg UScalar.val h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨UScalar.eq_of_val_eq h1, h2⟩, h3⟩, h4⟩⟩


/-! ## Bind -/

/-- A free socket: one bound to no port. -/
def Free {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (j : Usize) :
    Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port = 0#u16

/-- A bound socket whose receive port overlaps the one `req` asks for. -/
def Clash {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (j : Usize) : Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port ≠ 0#u16 ∧
    (portOfSock s).Overlaps (bindOf req).receivePort

theorem max_val : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _

theorem socket_bind_ok {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ o s', Socket.bind refM mutM refP mutP s req = ok (o, s') := by
  unfold Socket.bind
  split <;> simp [Socket.receive_port]

theorem usize_succ (at' count : Usize) (h : at'.val < count.val) :
    ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
  have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
  obtain ⟨v, hv, hvv⟩ := ok_of_spec this
  exact ⟨v, hv, by simpa using hvv⟩

theorem to_from_u32 (a : Std.Array U8 4#usize) :
    core.num.U32.to_be_bytes (core.num.U32.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes, CodecMeaning.u32_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

theorem to_from_u128 (a : Std.Array U8 16#usize) :
    core.num.U128.to_be_bytes (core.num.U128.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u128_to_be_bytes, CodecMeaning.u128_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

theorem same_family_spec (a b : fictionet_core.addresses.Address) :
    same_family a b = ok ((toAddress a).sameFamily (toAddress b)) := by
  cases a <;> cases b <;> rfl

theorem matches_remote_spec (rem : Option (fictionet_core.addresses.Address × U16))
    (dst : fictionet_core.addresses.Address) (dp : U16) :
    ∃ b, matches_remote rem dst dp = ok b ∧
      (b = true ↔ match remoteOf rem with
        | none => True
        | some (ra, rp) => ra.octets = addrOcts dst ∧ rp = dp.val) := by
  cases rem with
  | none => exact ⟨true, rfl, by simp [remoteOf]⟩
  | some p =>
    rcases p with ⟨a, port⟩
    obtain ⟨b, hb, hbv⟩ := bound_to_some a dst
    refine ⟨(port = dp) && b, by simp [matches_remote, hb], ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, hbv, remoteOf, Option.map_some,
      toAddress_octets', u16_val_inj]
    exact ⟨fun ⟨hp, ha⟩ => ⟨by rw [ha], hp⟩, fun ⟨ha, hp⟩ => ⟨hp, addrOcts_inj ha⟩⟩

theorem own_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6) (hA : (addrL.ipv4 s.addresses = ok c.addrs.v4 ∧ addrL.ipv6 s.addresses = ok c.addrs.v6))
    (a : fictionet_core.addresses.Address) :
    ∃ b, Udp.own (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s a = ok b ∧
      (b = true ↔ toAddress a ∈ hostAddressesOf c) := by
  cases a with
  | V4 o =>
    obtain ⟨g, hg, -⟩ := group4_spec c.s4
    obtain ⟨hb, hh, hhv⟩ := held4_spec c.addrs.v4 (core.num.U32.from_be_bytes o)
    refine ⟨(((c.s4 != 0#u32) && !g) && (core.num.U32.from_be_bytes o = c.s4)) || hb,
      by unfold Udp.own holds; simp [hs4, hs6, hg, lift, hA, hh], ?_⟩
    have hv4 : toAddress (.V4 o) ∈ (c.addrs.v4.val.filter (· != 0#u32)).map
          (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) ↔
        core.num.U32.from_be_bytes o ≠ 0#u32 ∧ core.num.U32.from_be_bytes o ∈ c.addrs.v4.val := by
      simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, toAddress_inj_iff,
        fictionet_core.addresses.Address.V4.injEq]
      constructor
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        rw [from_to_u32]; exact ⟨hx0, hx⟩
      · rintro ⟨h0, hm⟩
        exact ⟨_, ⟨hm, h0⟩, to_from_u32 o⟩
    have hv6 : toAddress (.V4 o) ∉ (c.addrs.v6.val.filter (· != 0#u128)).map
        (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x))) := by
      simp [toAddress_inj_iff]
    unfold hostAddressesOf
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      decide_eq_true_eq, List.mem_append, hhv, hv4]
    constructor
    · rintro (⟨⟨hne, -⟩, heq⟩ | hoth)
      · left; left; left
        simp only [hne, ↓reduceIte, List.mem_singleton]
        rw [← heq, to_from_u32]
      · left; right; exact hoth
    · rintro (((h4 | h6) | hoth) | h6')
      · left
        by_cases h40 : c.s4 = 0#u32
        · simp [h40] at h4
        · simp only [h40, ↓reduceIte, List.mem_singleton] at h4
          have hgf := hcfg.2.1 h40
          rw [hg, Result.ok.injEq] at hgf
          have ho : o = core.num.U32.to_be_bytes c.s4 := by
            have := toAddress_inj h4; cases this; rfl
          exact ⟨⟨h40, hgf⟩, by rw [ho, from_to_u32]⟩
      · exfalso
        by_cases h60 : c.s6 = 0#u128
        · simp [h60] at h6
        · simp only [h60, ↓reduceIte, List.mem_singleton] at h6
          have := toAddress_inj h6; cases this
      · right; exact hoth
      · exact absurd h6' hv6
  | V6 o =>
    obtain ⟨g, hg, -⟩ := group6_spec c.s6
    obtain ⟨hb, hh, hhv⟩ := held6_spec c.addrs.v6 (core.num.U128.from_be_bytes o)
    refine ⟨(((c.s6 != 0#u128) && !g) && (core.num.U128.from_be_bytes o = c.s6)) || hb,
      by unfold Udp.own holds; simp [hs4, hs6, hg, lift, hA, hh], ?_⟩
    have hv6 : toAddress (.V6 o) ∈ (c.addrs.v6.val.filter (· != 0#u128)).map
          (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x))) ↔
        core.num.U128.from_be_bytes o ≠ 0#u128 ∧ core.num.U128.from_be_bytes o ∈ c.addrs.v6.val := by
      simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, toAddress_inj_iff,
        fictionet_core.addresses.Address.V6.injEq]
      constructor
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        rw [from_to_u128]; exact ⟨hx0, hx⟩
      · rintro ⟨h0, hm⟩
        exact ⟨_, ⟨hm, h0⟩, to_from_u128 o⟩
    have hv4 : toAddress (.V6 o) ∉ (c.addrs.v4.val.filter (· != 0#u32)).map
        (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) := by
      simp [toAddress_inj_iff]
    unfold hostAddressesOf
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      decide_eq_true_eq, List.mem_append, hhv, hv6]
    constructor
    · rintro (⟨⟨hne, -⟩, heq⟩ | hoth)
      · left; left; right
        simp only [hne, ↓reduceIte, List.mem_singleton]
        rw [← heq, to_from_u128]
      · right; exact hoth
    · rintro (((h4 | h6) | h4') | hoth)
      · exfalso
        by_cases h40 : c.s4 = 0#u32
        · simp [h40] at h4
        · simp only [h40, ↓reduceIte, List.mem_singleton] at h4
          have := toAddress_inj h4; cases this
      · left
        by_cases h60 : c.s6 = 0#u128
        · simp [h60] at h6
        · simp only [h60, ↓reduceIte, List.mem_singleton] at h6
          have hgf := hcfg.2.2.1 h60
          rw [hg, Result.ok.injEq] at hgf
          have ho : o = core.num.U128.to_be_bytes c.s6 := by
            have := toAddress_inj h6; cases this; rfl
          exact ⟨⟨h60, hgf⟩, by rw [ho, from_to_u128]⟩
      · exact absurd h4' hv4
      · right; exact hoth

/-- An IPv4 address is one of the host's: the interface's, or a nonzero one
among its other addresses. -/
theorem mem_hostAddressesOf_v4 (c : Cfg) (o : Std.Array U8 4#usize) :
    toAddress (.V4 o) ∈ hostAddressesOf c ↔
      (c.s4 ≠ 0#u32 ∧ core.num.U32.from_be_bytes o = c.s4) ∨
      (core.num.U32.from_be_bytes o ≠ 0#u32 ∧ core.num.U32.from_be_bytes o ∈ c.addrs.v4.val) := by
  unfold hostAddressesOf
  simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro (((h4 | h6) | ⟨x, ⟨hx, hx0⟩, he⟩) | ⟨x, -, he⟩)
    · left
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at h4
      · simp only [hc4, ↓reduceIte, List.mem_singleton, toAddress_inj_iff,
          fictionet_core.addresses.Address.V4.injEq] at h4
        exact ⟨hc4, by rw [h4, from_to_u32]⟩
    · exfalso
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at h6
      · simp [hc6] at h6
    · right
      simp only [toAddress_inj_iff, fictionet_core.addresses.Address.V4.injEq] at he
      subst he
      rw [from_to_u32]; exact ⟨hx0, hx⟩
    · simp at he
  · rintro (⟨hc4, he⟩ | ⟨h0, hm⟩)
    · left; left; left
      simp only [hc4, ↓reduceIte, List.mem_singleton]
      rw [← he, to_from_u32]
    · left; right
      exact ⟨_, ⟨hm, h0⟩, by rw [to_from_u32]⟩

/-- The same for IPv6. -/
theorem mem_hostAddressesOf_v6 (c : Cfg) (o : Std.Array U8 16#usize) :
    toAddress (.V6 o) ∈ hostAddressesOf c ↔
      (c.s6 ≠ 0#u128 ∧ core.num.U128.from_be_bytes o = c.s6) ∨
      (core.num.U128.from_be_bytes o ≠ 0#u128 ∧ core.num.U128.from_be_bytes o ∈ c.addrs.v6.val) := by
  unfold hostAddressesOf
  simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro (((h4 | h6) | ⟨x, -, he⟩) | ⟨x, ⟨hx, hx0⟩, he⟩)
    · exfalso
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at h4
      · simp [hc4] at h4
    · left
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at h6
      · simp only [hc6, ↓reduceIte, List.mem_singleton, toAddress_inj_iff,
          fictionet_core.addresses.Address.V6.injEq] at h6
        exact ⟨hc6, by rw [h6, from_to_u128]⟩
    · simp at he
    · right
      simp only [toAddress_inj_iff, fictionet_core.addresses.Address.V6.injEq] at he
      subst he
      rw [from_to_u128]; exact ⟨hx0, hx⟩
  · rintro (⟨hc6, he⟩ | ⟨h0, hm⟩)
    · left; left; right
      simp only [hc6, ↓reduceIte, List.mem_singleton]
      rw [← he, to_from_u128]
    · right
      exact ⟨_, ⟨hm, h0⟩, by rw [to_from_u128]⟩

theorem overlaps_refl (p : Udp.Host.ReceivePort) : p.Overlaps p :=
  ⟨rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

theorem overlaps_symm {p q : Udp.Host.ReceivePort} (h : p.Overlaps q) : q.Overlaps p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.symm, ?_, ?_, ?_⟩
  · rcases h2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases h3 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases h4 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

/-- `View` determines its entry list and slices uniquely. -/
theorem view_det {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {q : Queue M P}
    {es1 es2 : List Meta} {met1 met2 : Slice Meta} {pay1 pay2 : Slice U8}
    (v1 : View refM refP q es1 met1 pay1) (v2 : View refM refP q es2 met2 pay2) :
    es1 = es2 ∧ met1 = met2 ∧ pay1 = pay2 := by
  have hm : met1 = met2 := by
    have := v1.hmeta.symm.trans v2.hmeta; rwa [Result.ok.injEq] at this
  have hp : pay1 = pay2 := by
    have := v1.hpay.symm.trans v2.hpay; rwa [Result.ok.injEq] at this
  subst hm hp
  refine ⟨List.ext_getElem (by have := v1.len; have := v2.len; omega) fun k hk1 hk2 => ?_, rfl, rfl⟩
  have s1 := v1.slots k hk1
  have s2 := v2.slots k hk2
  rw [s1, Option.some.injEq] at s2
  exact s2

/-- `udpSlotCount` when `rowsI.count rows = ok n`. -/
theorem udpSlotCount_eq {R T : Type} (rowsI : fictionet_core.layer.Rows R T) (rows : R) (n : Usize)
    (hc : rowsI.count rows = ok n) :
    Udp.Host.udpSlotCount rowsI rows =
      ((List.range n.val).filter fun i =>
        @decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (s : T),
          rowsI.row rows (UScalar.ofNatCore i hi) = ok (some s)) (Classical.propDecidable _)).length := by
  unfold Udp.Host.udpSlotCount
  have hex : ∃ m, rowsI.count rows = ok m := ⟨n, hc⟩
  have hch : Classical.choose hex = n := by
    have := (Classical.choose_spec hex).symm.trans hc
    rwa [Result.ok.injEq] at this
  simp only [hex, ↓reduceDIte, hch]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [decide_eq_decide]

/-- Replacing a populated row with another `some` socket preserves `udpSlotCount`. -/
theorem udpSlotCount_replace {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
    {t t' : R} {n : Usize}
    (hc : rowsI.count t = ok n) (hc' : rowsI.count t' = ok n)
    (hsame : ∀ i : Usize, i.val < n.val →
      ((∃ s, rowsI.row t' i = ok (some s)) ↔ (∃ s, rowsI.row t i = ok (some s)))) :
    Udp.Host.udpSlotCount rowsI t' = Udp.Host.udpSlotCount rowsI t := by
  rw [udpSlotCount_eq rowsI t' n hc', udpSlotCount_eq rowsI t n hc]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  have hlt : i < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; omega
  have hval : (UScalar.ofNatCore i hlt : Usize).val = i := UScalar.ofNatCore_val_eq hlt
  have hiff : (∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (s : Socket M P),
        rowsI.row t' (UScalar.ofNatCore i h) = ok (some s)) ↔
      (∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (s : Socket M P),
        rowsI.row t (UScalar.ofNatCore i h) = ok (some s)) := by
    constructor
    · rintro ⟨_, s, hs⟩
      obtain ⟨s0, hs0⟩ := (hsame (UScalar.ofNatCore i hlt) (by omega)).1 ⟨s, hs⟩
      exact ⟨hlt, s0, hs0⟩
    · rintro ⟨_, s, hs⟩
      obtain ⟨s0, hs0⟩ := (hsame (UScalar.ofNatCore i hlt) (by omega)).2 ⟨s, hs⟩
      exact ⟨hlt, s0, hs0⟩
  by_cases hp : ∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (s : Socket M P),
      rowsI.row t (UScalar.ofNatCore i h) = ok (some s)
  · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.2 hp),
        @decide_eq_true _ (Classical.propDecidable _) hp]
  · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hp (hiff.1 h)),
        @decide_eq_false _ (Classical.propDecidable _) hp]

/-- If a `row_mut` writes back `some s1` where there was `some s0`, `udpSlotCount` is unchanged. -/
theorem udpSlotCount_row_mut {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {t : R} {n idx : Usize} {s0 s1 : Socket M P}
    {back : Option (Socket M P) → R}
    (hc : rowsI.count t = ok n)
    (hro : rowsI.row t idx = ok (some s0))
    (hrm : rowsI.row_mut t idx = ok (some s0, back)) :
    Udp.Host.udpSlotCount rowsI (back (some s1)) = Udp.Host.udpSlotCount rowsI t := by
  obtain ⟨hcnt, hrow'⟩ := hRows.1.2 t idx s0 back hrm s1
  refine udpSlotCount_replace rowsI hc (by rw [hcnt, hc]) fun i _ => ?_
  rw [hrow']
  by_cases e : i = idx
  · subst e
    simp only [↓reduceIte]
    exact ⟨fun _ => ⟨s0, hro⟩, fun _ => ⟨s1, rfl⟩⟩
  · simp [e]

/-- Pigeonhole: if every populated socket row is bound (`s.port ≠ 0`), then
`c.slotCount ≤ q.host.ports.length`. -/
theorem no_free_row_slotCount_le {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (hnofree : ∀ j : Usize, j.val < n.val → ¬ Free rowsI s.rows j) :
    c.slotCount ≤ q.host.ports.length := by
  classical
  rw [← hs.slots, udpSlotCount_eq rowsI s.rows n hs.count]
  let idxList : List Nat :=
    (List.range n.val).filter fun i =>
      @decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore i hi) = ok (some sk)) (Classical.propDecidable _)
  let portOfIdx : Nat → Udp.Host.ReceivePort := fun i =>
    if h : ∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore i hi) = ok (some sk) then
      portOfSock (Classical.choose (Classical.choose_spec h))
    else nullPort
  have hnodup_idx : idxList.Nodup := (List.nodup_range).filter _
  have hnodup_map : (idxList.map portOfIdx).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup_idx]
    intro i hi j hj heq
    rw [List.mem_filter] at hi hj
    have hi_lt : i < n.val := List.mem_range.1 hi.1
    have hj_lt : j < n.val := List.mem_range.1 hj.1
    have hpi : ∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore i h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hi.2
    have hpj : ∃ (h : j < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore j h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hj.2
    simp only [portOfIdx, hpi, hpj, ↓reduceDIte] at heq
    let ui : Usize := UScalar.ofNatCore i (Classical.choose hpi)
    let uj : Usize := UScalar.ofNatCore j (Classical.choose hpj)
    let si := Classical.choose (Classical.choose_spec hpi)
    let sj := Classical.choose (Classical.choose_spec hpj)
    have hsi : rowsI.row s.rows ui = ok (some si) := Classical.choose_spec (Classical.choose_spec hpi)
    have hsj : rowsI.row s.rows uj = ok (some sj) := Classical.choose_spec (Classical.choose_spec hpj)
    have huiv : ui.val = i := UScalar.ofNatCore_val_eq _
    have hujv : uj.val = j := UScalar.ofNatCore_val_eq _
    have hne_i : si.port ≠ 0#u16 := fun h0 => hnofree ui (by omega) ⟨si, hsi, h0⟩
    have hne_j : sj.port ≠ 0#u16 := fun h0 => hnofree uj (by omega) ⟨sj, hsj, h0⟩
    by_contra hij
    have huij : ui ≠ uj := fun h => hij (by rw [← huiv, ← hujv, h])
    exact hs.apart ui uj si sj (by omega) (by omega) hsi hsj hne_i hne_j huij
      (by rw [heq]; exact overlaps_refl _)
  have hsub : ∀ p ∈ idxList.map portOfIdx, p ∈ q.host.ports := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    rw [List.mem_filter] at hi
    have hi_lt : i < n.val := List.mem_range.1 hi.1
    have hpi : ∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore i h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hi.2
    simp only [portOfIdx, hpi, ↓reduceDIte]
    let ui : Usize := UScalar.ofNatCore i (Classical.choose hpi)
    let si := Classical.choose (Classical.choose_spec hpi)
    have hsi : rowsI.row s.rows ui = ok (some si) := Classical.choose_spec (Classical.choose_spec hpi)
    have huiv : ui.val = i := UScalar.ofNatCore_val_eq _
    have hne_i : si.port ≠ 0#u16 := fun h0 => hnofree ui (by omega) ⟨si, hsi, h0⟩
    exact (hs.ports _).2 ⟨ui, si, by omega, hsi, hne_i, rfl⟩
  have hle := hnodup_map.length_le_of_subset hsub
  simpa [idxList] using hle

theorem ephemeralDrawOf_eq (key : Std.Array U8 32#usize) (k : Nat) (ports : List Udp.Host.ReceivePort)
    (req : Udp.Host.BindRequest) (step : U64) (r : U32)
    (hstep : step.val = k % 2 ^ 64) (hr : ephemeral_draw key step = ok r) :
    ephemeralDrawOf key k ports req = { rand := r.val } := by
  unfold ephemeralDrawOf
  have hst : UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide)) = step :=
    UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, hstep])
  have hr' : ephemeral_draw key (UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))) = ok r := by
    rw [hst]; exact hr
  have hex : ∃ r', ephemeral_draw key (UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))) = ok r' :=
    ⟨r, hr'⟩
  have hch : Classical.choose hex = r := by
    have := (Classical.choose_spec hex).symm.trans hr'
    rwa [Result.ok.injEq] at this
  simp only [hex, ↓reduceDIte, hch]

theorem find_free_row_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (t : R) (n : Usize) (hR : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ r, Udp.find_free_row_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          t n at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < n.val ∧ Free rowsI t j
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → ¬ Free rowsI t j := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨none, by rw [Udp.find_free_row_loop]; simp [hlt], fun j h1 h2 => by omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s
    · obtain ⟨r, hr, hm⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by rw [Udp.find_free_row_loop]; simp [hlt, hro, hat1, hr], ?_⟩
      rcases r with _ | j
      · intro j hj1 hj2 hfr
        by_cases e : j = at'
        · subst e; obtain ⟨s', hs', -⟩ := hfr; rw [hro] at hs'; simp at hs'
        · exact hm j (by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega) hj2 hfr
      · exact ⟨by omega, hm.2.1, hm.2.2⟩
    · by_cases hp0 : s.port = 0#u16
      · refine ⟨some at', by rw [Udp.find_free_row_loop]; simp [hlt, hro, hp0],
          le_refl _, hltv, ⟨s, hro, hp0⟩⟩
      · obtain ⟨r, hr, hm⟩ := ih at1 (by omega) (by omega)
        refine ⟨r, by rw [Udp.find_free_row_loop]; simp [hlt, hro, hp0, hat1, hr], ?_⟩
        rcases r with _ | j
        · intro j hj1 hj2 hfr
          by_cases e : j = at'
          · subst e; obtain ⟨s', hs', hp'⟩ := hfr
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'; exact hp0 hp'
          · exact hm j (by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega) hj2 hfr
        · exact ⟨by omega, hm.2.1, hm.2.2⟩

theorem port_overlaps_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (n : Usize)
    (hR : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ b, Udp.port_overlaps_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          t req n at' = ok b ∧
        (b = true ↔ ∃ j : Usize, at'.val ≤ j.val ∧ j.val < n.val ∧ Clash rowsI t req j) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨false, by rw [Udp.port_overlaps_loop]; simp [hlt], by simp; intro j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s
    · obtain ⟨b, hb, hbv⟩ := ih at1 (by omega) (by omega)
      refine ⟨b, by rw [Udp.port_overlaps_loop]; simp [hlt, hro, hat1, hb], ?_⟩
      rw [hbv]
      constructor
      · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
      · rintro ⟨j, hj1, hj2, hc⟩
        by_cases e : j = at'
        · subst e; obtain ⟨s', hs', -⟩ := hc; rw [hro] at hs'; simp at hs'
        · exact ⟨j, by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega, hj2, hc⟩
    · by_cases hp0 : s.port = 0#u16
      · obtain ⟨b, hb, hbv⟩ := ih at1 (by omega) (by omega)
        refine ⟨b, by rw [Udp.port_overlaps_loop]; simp [hlt, hro, hp0, hat1, hb], ?_⟩
        rw [hbv]
        constructor
        · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
        · rintro ⟨j, hj1, hj2, hc⟩
          by_cases e : j = at'
          · subst e; obtain ⟨s', hs', hp', -⟩ := hc
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'; exact absurd hp0 hp'
          · exact ⟨j, by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega, hj2, hc⟩
      · obtain ⟨ov, hov, hovv⟩ := overlaps_spec ⟨s.address, s.port, s.remote⟩ req
        have hrp : Socket.receive_port refM mutM refP mutP s = ok ⟨s.address, s.port, s.remote⟩ := rfl
        have hne0 : (s.port != 0#u16) = true := by simp [hp0]
        cases ov
        · obtain ⟨b, hb, hbv⟩ := ih at1 (by omega) (by omega)
          refine ⟨b, by rw [Udp.port_overlaps_loop]; simp [hlt, hro, hne0, hrp, hov, hat1, hb], ?_⟩
          rw [hbv]
          constructor
          · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
          · rintro ⟨j, hj1, hj2, hc⟩
            by_cases e : j = at'
            · subst e; obtain ⟨s', hs', _, ho⟩ := hc
              rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'
              have := hovv.2 ho; cases this
            · exact ⟨j, by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega, hj2, hc⟩
        · refine ⟨true, by
              rw [Udp.port_overlaps_loop]
              simp only [hlt, ↓reduceIte, hro, bind_ok, hne0, hrp, hov], ?_⟩
          simp only [true_iff]
          exact ⟨at', le_refl _, hltv, ⟨s, hro, hp0, hovv.1 rfl⟩⟩

theorem select_ephemeral_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o)
    (addr : Option fictionet_core.addresses.Address)
    (rem : Option (fictionet_core.addresses.Address × U16))
    (start : Nat) :
    let check : Nat → Bool := fun port =>
      @decide (Udp.Host.ReceivePort.Unique q.host.ports
        ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port))
        (Classical.propDecidable _)
    ∀ (k : Nat) (port : U16) (remaining : U32),
      remaining.val = k → k ≤ 64512 →
      port.val = 1024 + (start + (64512 - k)) % 64512 →
      ∃ r : Option U16,
        Udp.select_ephemeral_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          s addr rem port remaining = ok r ∧
        r.map (·.val) = ((List.range k).map fun j =>
          1024 + (start + (64512 - k + j)) % 64512).find? check ∧
        (∀ p, r = some p → 1024 ≤ p.val ∧
          ∀ j : Usize, j.val < n.val → ¬ Clash rowsI s.rows ⟨addr, p, rem⟩ j) := by
  classical
  dsimp only
  intro k
  induction k with
  | zero =>
    intro port remaining hrem hk hport
    have hgt : ¬ remaining > 0#u32 := by
      show ¬ (0#u32).val < remaining.val; rw [hrem]; simp
    refine ⟨none, by rw [Udp.select_ephemeral_loop]; simp [hgt], by simp, fun _ h => by cases h⟩
  | succ k ih =>
    intro port remaining hrem hk hport
    have hgt : remaining > 0#u32 := by
      show (0#u32).val < remaining.val; rw [hrem]; simp
    obtain ⟨b, hb, hbv⟩ := port_overlaps_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT s.rows
      ⟨addr, port, rem⟩ n hR n.val 0#usize (by simp) (by simp)
    have hpov : Udp.port_overlaps (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
        s ⟨addr, port, rem⟩ = ok b := by
      unfold Udp.port_overlaps; simp [hs.count, hb]
    have hclash_iff : (b = true) ↔ ¬ Udp.Host.ReceivePort.Unique q.host.ports
        ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) := by
      rw [hbv]
      simp only [Udp.Host.ReceivePort.Unique, not_forall, not_not]
      constructor
      · rintro ⟨j, -, hj, sj, hsj, hpj, hov⟩
        exact ⟨portOfSock sj, (hs.ports _).2 ⟨j, sj, hj, hsj, hpj, rfl⟩, hov⟩
      · rintro ⟨p, hpm, hov⟩
        obtain ⟨j, sj, hj, hsj, hpj, rfl⟩ := (hs.ports p).1 hpm
        exact ⟨j, by simp, hj, sj, hsj, hpj, hov⟩
    have hrange_succ : ((List.range (k + 1)).map fun j =>
        1024 + (start + (64512 - (k + 1) + j)) % 64512) =
        port.val :: ((List.range k).map fun j => 1024 + (start + (64512 - k + j)) % 64512) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hport]
      refine congrArg₂ List.cons (by simp) ?_
      apply List.map_congr_left
      intro j _
      show 1024 + (start + (64512 - (k + 1) + (j + 1))) % 64512 =
        1024 + (start + (64512 - k + j)) % 64512
      have hidx : 64512 - (k + 1) + (j + 1) = 64512 - k + j := by clear * - hk; omega
      rw [hidx]
    rw [hrange_succ, List.find?_cons]
    cases b
    · have huniq : Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) := by
        by_contra hnot
        have := hclash_iff.2 hnot; cases this
      have hchk : @decide (Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val))
          (Classical.propDecidable _) = true := decide_eq_true huniq
      refine ⟨some port, by rw [Udp.select_ephemeral_loop]; simp [hgt, hpov], by simp [hchk], ?_⟩
      intro p hp
      rw [Option.some.injEq] at hp; subst hp
      refine ⟨by omega, fun j hj hcl => ?_⟩
      have := hbv.2 ⟨j, by simp, hj, hcl⟩; cases this
    · have hnuniq : ¬ Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) :=
        hclash_iff.1 rfl
      have hchk : @decide (Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val))
          (Classical.propDecidable _) = false := decide_eq_false hnuniq
      obtain ⟨rem1, hrem1, hrem1v, -⟩ := ok_of_spec (U32.sub_spec (x := remaining) (y := 1#u32) (by
        rw [hrem]; show 1 ≤ k + 1; omega))
      have hrem1' : rem1.val = k := by rw [hrem1v, hrem]; show k + 1 - 1 = k; omega
      have hport_lt : port.val ≤ 65535 := by have := port.hBounds; scalar_tac
      have hstep_port : ∃ port1 : U16,
          (if port = EPHEMERAL_MAX then ok EPHEMERAL_MIN else port + 1#u16) = ok port1 ∧
          port1.val = 1024 + (start + (64512 - k)) % 64512 := by
        have hminv : EPHEMERAL_MIN.val = 1024 := by unfold EPHEMERAL_MIN; rfl
        have hmaxv : EPHEMERAL_MAX.val = 65535 := by unfold EPHEMERAL_MAX; rfl
        by_cases hmx : port = EPHEMERAL_MAX
        · refine ⟨EPHEMERAL_MIN, by simp [hmx], ?_⟩
          have hp65535 : port.val = 65535 := by rw [hmx]; exact hmaxv
          have hmod : (start + (64512 - (k + 1))) % 64512 = 64511 := by omega
          have hmod' : (start + (64512 - k)) % 64512 = 0 := by
            have h1 : start + (64512 - k) = (start + (64512 - (k + 1))) + 1 := by clear * - hk; omega
            rw [h1, Nat.add_mod, hmod]
          rw [hminv, hmod']
        · have hlt65535 : port.val < 65535 := by
            have : port.val ≠ 65535 := fun h => hmx (UScalar.eq_of_val_eq (by rw [hmaxv]; exact h))
            omega
          obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by
            show port.val + 1 ≤ U16.max; scalar_tac))
          refine ⟨p1, by simp [hmx, hp1], ?_⟩
          have hmodlt : (start + (64512 - (k + 1))) % 64512 < 64511 := by omega
          have hmod' : (start + (64512 - k)) % 64512 = (start + (64512 - (k + 1))) % 64512 + 1 := by
            have h1 : start + (64512 - k) = (start + (64512 - (k + 1))) + 1 := by clear * - hk; omega
            rw [h1, Nat.add_mod]
            have hlt' : (start + (64512 - (k + 1))) % 64512 + 1 % 64512 < 64512 := by omega
            rw [Nat.mod_eq_of_lt hlt']
          rw [hp1v, hport, hmod']
          show 1024 + (start + (64512 - (k + 1))) % 64512 + 1 = _
          omega
      obtain ⟨port1, hport1, hport1v⟩ := hstep_port
      obtain ⟨r, hr, hfind, hres⟩ := ih port1 rem1 hrem1' (by omega) hport1v
      refine ⟨r, ?_, by simp [hchk, hfind], hres⟩
      rw [Udp.select_ephemeral_loop]
      simp only [hgt, ↓reduceIte, hpov, bind_ok, hport1, hrem1, hr]

theorem select_ephemeral_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (rand : U32) :
    ∃ r : Option U16,
      Udp.select_ephemeral (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
        s req.address req.remote rand = ok r ∧
      Udp.Host.EphemeralSelects ephemeralFacts { rand := rand.val } q.host.ports
        { (bindOf req) with port := 0 } (r.map (·.val)) ∧
      (∀ p, r = some p → 1024 ≤ p.val ∧ p ≠ 0#u16 ∧
        ∀ j : Usize, j.val < n.val → ¬ Clash rowsI s.rows { req with port := p } j) := by
  classical
  have hcntv : EPHEMERAL_COUNT.val = 64512 := by unfold EPHEMERAL_COUNT; rfl
  have hminv : EPHEMERAL_MIN.val = 1024 := by unfold EPHEMERAL_MIN; rfl
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (U32.rem_spec (x := rand) (y := EPHEMERAL_COUNT) (by rw [hcntv]; decide))
  have hremv' : rem.val = rand.val % 64512 := by rw [hremv, hcntv]
  have hcastv : (UScalar.cast .U16 rem).val = rand.val % 64512 := by
    rw [UScalar.cast_val_eq, hremv']
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨port0, hport0, hport0v⟩ := ok_of_spec (U16.add_spec (x := EPHEMERAL_MIN)
    (y := UScalar.cast .U16 rem) (by
      rw [hminv, hcastv]
      have : rand.val % 64512 < 64512 := Nat.mod_lt _ (by decide)
      show 1024 + rand.val % 64512 ≤ U16.max; scalar_tac))
  have hport0' : port0.val = 1024 + (rand.val % 64512 + (64512 - 64512)) % 64512 := by
    rw [hport0v, hminv, hcastv, Nat.sub_self, Nat.add_zero, Nat.mod_mod]
  obtain ⟨r, hr, hfind, hres⟩ := select_ephemeral_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hs hR
    req.address req.remote (rand.val % 64512) 64512 port0 EPHEMERAL_COUNT hcntv (le_refl _) hport0'
  refine ⟨r, ?_, ?_, fun p hp => ?_⟩
  · unfold Udp.select_ephemeral
    simp only [hrem, lift, bind_ok, hport0, hr]
  · refine ⟨fun _ => ⟨by decide, by decide⟩, ?_, ?_, ?_⟩
    · intro h _
      rcases h with h | h
      · cases h
      · exact absurd (h 1024 ⟨by decide, by decide⟩) (by simp [ephemeralFacts])
    · show rand.val < 2 ^ 32; exact rand.bv.isLt
    · refine ⟨fun port => @decide (Udp.Host.ReceivePort.Unique q.host.ports
          ({ (bindOf req) with port := 0 }.withPort port)) (Classical.propDecidable _),
        ⟨fun _ h => of_decide_eq_true h, fun _ h => Or.inl (of_decide_eq_false h)⟩, ?_⟩
      rw [hfind]
      have hlist : ((List.range 64512).map fun j =>
          1024 + (rand.val % 64512 + (64512 - 64512 + j)) % 64512) =
          Udp.Ephemeral.candidatesFor ephemeralFacts { rand := rand.val } := by
        change ((List.range 64512).map fun j =>
            1024 + (rand.val % 64512 + (64512 - 64512 + j)) % 64512) =
          (List.range 64512).map fun j => 1024 + (rand.val % 64512 + j) % 64512
        apply List.map_congr_left
        intro j _
        simp
      rw [hlist]
      rfl
  · obtain ⟨hge, hnc⟩ := hres p hp
    exact ⟨hge, fun h0 => by subst h0; simp at hge, hnc⟩

/-- Shared specification for `bind_loop0`, `bind_loop1`, `bind_loop2`, and
`bind_loop3`: it refuses at the first bound socket that overlaps `req`; with
none, it binds the first free socket, or refuses with `TableFull` when every
socket row is already bound. -/
theorem bind_loop_generic {M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI)
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (count : Usize)
    (hcnt : rowsI.count t = ok count)
    (chk : Socket M P → Result (Socket M P))
    (loop : Usize → Usize →
      Result (fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R))
    (hunfold : ∀ free at', loop free at' = do
      if at' < count then
        let o ← rowsI.row t at'
        match o with
        | none =>
          let at1 ← at' + 1#usize
          loop free at1
        | some s =>
          if s.port = 0#u16 then
            let free1 ← if free = core.num.Usize.MAX then ok at' else ok free
            let at1 ← at' + 1#usize
            loop free1 at1
          else
            let rp ← Socket.receive_port refM mutM refP mutP s
            let b ← overlaps rp req
            if b then
              ok (.Refused .InUse, none, t)
            else
              let at1 ← at' + 1#usize
              loop free at1
      else
        let (o, back) ← rowsI.row_mut t free
        match o with
        | none => ok (.Refused .TableFull, none, back none)
        | some s =>
          let (outcome, s1) ← Socket.bind refM mutM refP mutP s req
          let s2 ← chk s1
          ok (outcome, some free, back (some s2)))
    (hchk : ∀ F s0, F.val < count.val → rowsI.row t F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind refM mutM refP mutP s0 req = ok (o, s1) →
        ∃ s2, chk s1 = ok s2) :
    ∀ (k : Nat) (at' free : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      ((free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at'.val → ¬ Free rowsI t j) ∨
        (free.val < at'.val ∧ Free rowsI t free ∧
          ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j)) →
      ∃ r, loop free at' = ok r ∧
        ((∃ j : Usize, at'.val ≤ j.val ∧ j.val < count.val ∧ Clash rowsI t req j ∧
            r = (.Refused .InUse, none, t)) ∨
         ((∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j) ∧
          (((∀ j : Usize, j.val < count.val → ¬ Free rowsI t j) ∧
              r = (.Refused .TableFull, none, t)) ∨
           (∃ F : Usize, F.val < count.val ∧ Free rowsI t F ∧
              (∀ j : Usize, j.val < F.val → ¬ Free rowsI t j) ∧
              ∃ s back, rowsI.row_mut t F = ok (some s, back) ∧ ∃ o s1 s2,
                Socket.bind refM mutM refP mutP s req = ok (o, s1) ∧ chk s1 = ok s2 ∧
                r = (o, some F, back (some s2)))))) := by
  intro k
  induction k with
  | zero =>
    intro at' free hk hle hfree
    have hat : ¬ at' < count := by scalar_tac
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 t free
    rcases hfree with ⟨hmax, hnone⟩ | ⟨hlt, hfr, hfirst'⟩
    · have hno : o = none := by
        have hle_max : count.val ≤ free.val := by rw [hmax, max_val]; scalar_tac
        have hnone' := hRows.2.1 t count free hcnt hle_max
        rw [hro, Result.ok.injEq] at hnone'
        exact hnone'
      subst hno
      have hback := hRows.2.2 t free back hrm
      refine ⟨(.Refused .TableFull, none, t), ?_, Or.inr ⟨fun j h1 h2 => by omega, Or.inl ⟨fun j hj => hnone j (by omega), rfl⟩⟩⟩
      rw [hunfold]
      simp [hat, hrm, hback]
    · rcases hfr with ⟨s, hs, hp0⟩
      rw [hs, Result.ok.injEq] at hro; subst hro
      obtain ⟨ob, s1, hb⟩ := socket_bind_ok refM mutM refP mutP s req
      obtain ⟨s2, hck⟩ := hchk free s (by omega) hs hp0 ob s1 hb
      refine ⟨(ob, some free, back (some s2)), ?_,
        Or.inr ⟨fun j h1 h2 => by omega, Or.inr ⟨free, by omega, ⟨s, hs, hp0⟩, hfirst', s, back, hrm, ob,
          s1, s2, hb, hck, rfl⟩⟩⟩
      rw [hunfold]
      simp [hat, hrm, hb, hck]
  | succ k ih =>
    intro at' free hk hle hfree
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hro, -⟩ := hRows.1.1 t at'
    have step : ∀ (free1 : Usize) (nf : ¬ Clash rowsI t req at')
        (inv : (free1 = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
          (free1.val < at1.val ∧ Free rowsI t free1 ∧
            ∀ j : Usize, j.val < free1.val → ¬ Free rowsI t j)),
        ∃ r, loop free1 at1 = ok r ∧
          ((∃ j : Usize, at'.val ≤ j.val ∧ j.val < count.val ∧ Clash rowsI t req j ∧
              r = (.Refused .InUse, none, t)) ∨
           ((∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j) ∧
            (((∀ j : Usize, j.val < count.val → ¬ Free rowsI t j) ∧
                r = (.Refused .TableFull, none, t)) ∨
             (∃ F : Usize, F.val < count.val ∧ Free rowsI t F ∧
                (∀ j : Usize, j.val < F.val → ¬ Free rowsI t j) ∧
                ∃ s back, rowsI.row_mut t F = ok (some s, back) ∧ ∃ o s1 s2,
                  Socket.bind refM mutM refP mutP s req = ok (o, s1) ∧ chk s1 = ok s2 ∧
                  r = (o, some F, back (some s2)))))) := by
      intro free1 nf inv
      obtain ⟨r, hr, hm⟩ := ih at1 free1 (by omega) (by omega) inv
      refine ⟨r, hr, ?_⟩
      rcases hm with ⟨j, hj, hj', hc, hrj⟩ | ⟨hnc, hfin⟩
      · exact Or.inl ⟨j, by omega, hj', hc, hrj⟩
      · refine Or.inr ⟨fun j hj hj' hc => ?_, hfin⟩
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact nf hc
        · exact hnc j (by omega) hj' hc
    rcases o with _ | s
    · have nf : ¬ Clash rowsI t req at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have nfr : ¬ Free rowsI t at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have inv : (free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
          (free.val < at1.val ∧ Free rowsI t free ∧
            ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j) := by
        rcases hfree with ⟨hmax, hnone⟩ | ⟨hl, hF, hfirst⟩
        · refine Or.inl ⟨hmax, fun j hj => ?_⟩
          by_cases e : j.val = at'.val
          · have : j = at' := UScalar.eq_of_val_eq e
            subst this; exact nfr
          · exact hnone j (by omega)
        · exact Or.inr ⟨by omega, hF, hfirst⟩
      obtain ⟨r, hr, hm⟩ := step free nf inv
      refine ⟨r, ?_, hm⟩
      rw [hunfold]
      simp only [hlt, ↓reduceIte, hro, bind_ok, hat1, hr]
    · by_cases hp0 : s.port = 0#u16
      · have nf : ¬ Clash rowsI t req at' := fun ⟨s', hs, hp, _⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp hp0
        have hfr : Free rowsI t at' := ⟨s, hro, hp0⟩
        by_cases hmx : free = core.num.Usize.MAX
        · have inv : (at' = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
              (at'.val < at1.val ∧ Free rowsI t at' ∧
                ∀ j : Usize, j.val < at'.val → ¬ Free rowsI t j) := by
            refine Or.inr ⟨by omega, hfr, fun j hj => ?_⟩
            rcases hfree with ⟨-, hnone⟩ | ⟨hl, -, -⟩
            · exact hnone j hj
            · have := max_val; rw [hmx] at hl; scalar_tac
          obtain ⟨r, hr, hm⟩ := step at' nf inv
          refine ⟨r, ?_, hm⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hr]
        · have inv : (free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
              (free.val < at1.val ∧ Free rowsI t free ∧
                ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j) := by
            rcases hfree with ⟨hmax, -⟩ | ⟨hl, hF, hfirst⟩
            · exact absurd hmax hmx
            · exact Or.inr ⟨by omega, hF, hfirst⟩
          obtain ⟨r, hr, hm⟩ := step free nf inv
          refine ⟨r, ?_, hm⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hr]
      · obtain ⟨b, hb, hbv⟩ := overlaps_spec ⟨s.address, s.port, s.remote⟩ req
        have hrp : Socket.receive_port refM mutM refP mutP s = ok ⟨s.address, s.port, s.remote⟩ := rfl
        have nfr : ¬ Free rowsI t at' := fun ⟨s', hs, hp⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp0 hp
        cases b
        · have nf : ¬ Clash rowsI t req at' := fun ⟨s', hs, _, ho⟩ => by
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact absurd (hbv.2 ho) (by simp)
          have inv : (free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
              (free.val < at1.val ∧ Free rowsI t free ∧
                ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j) := by
            rcases hfree with ⟨hmax, hnone⟩ | ⟨hl, hF, hfirst⟩
            · refine Or.inl ⟨hmax, fun j hj => ?_⟩
              by_cases e : j.val = at'.val
              · have : j = at' := UScalar.eq_of_val_eq e
                subst this; exact nfr
              · exact hnone j (by omega)
            · exact Or.inr ⟨by omega, hF, hfirst⟩
          obtain ⟨r, hr, hm⟩ := step free nf inv
          refine ⟨r, ?_, hm⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb, hat1, hr, Bool.false_eq_true]
        · refine ⟨_, ?_, Or.inl ⟨at', le_refl _, hltv, ⟨s, hro, hp0, hbv.1 rfl⟩, rfl⟩⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb]


/-! ## `Sim` under small changes -/

theorem row_congr {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {c : Cfg} {q q' : Udp.Host.Run} {ups ups' : List Up'}
    {i : Usize} {s : Socket M P} {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (h : Row refM refP c q ups i s g) (hh : q'.host.held = q.host.held)
    (hu : handlePort ups' i = handlePort ups i) : Row refM refP c q' ups' i s g :=
  ⟨by rw [hu]; exact h.handle, by rw [hh]; exact h.rx, h.tx⟩

/-- An answer that names no handle leaves what every handle names. -/
theorem sim_ups {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    (h : Sim refM refP rowsI addrL BOOT c s q ups n) (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim refM refP rowsI addrL BOOT c s q ups' n := by
  obtain ⟨g, hg, hn, hp⟩ := h.rows
  exact ⟨h.config, h.ephemeral, h.count, h.slots, h.ports, h.nodup, h.apart, h.heldPorts, h.errs,
    h.sentBound, ⟨g, fun i s' hi hs => row_congr (hg i s' hi hs) rfl (hu i),
      fun i hi hs => by rw [hu]; exact hn i hi hs, hp⟩, fun i hi => by rw [hu]; exact h.far i hi,
    h.boot, h.bootstrapMode⟩

theorem first_free {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (n : Usize) (h : ∃ i : Usize, i.val < n.val ∧ Free rowsI t i) :
    ∃ F : Usize, F.val < n.val ∧ Free rowsI t F ∧ ∀ j : Usize, j.val < F.val → ¬ Free rowsI t j := by
  classical
  have hP : ∃ k, ∃ i : Usize, i.val = k ∧ i.val < n.val ∧ Free rowsI t i := by
    obtain ⟨i, hi, hf⟩ := h
    exact ⟨i.val, i, rfl, hi, hf⟩
  obtain ⟨F, hFk, hFn, hFf⟩ := Nat.find_spec hP
  refine ⟨F, hFn, hFf, fun j hj hjf => ?_⟩
  have := Nat.find_min hP (m := j.val) (by omega)
  exact this ⟨j, rfl, by omega, hjf⟩

theorem socket_bind_bound {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (h0 : req.port ≠ 0#u16) :
    Socket.bind refM mutM refP mutP s req =
      ok (.Bound { address := req.address, port := req.port, remote := req.remote },
        { s with
          port := req.port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off }) := by
  simp [Socket.bind, Socket.receive_port, h0]

/-- A source among the host's other addresses passes `check`. -/
theorem check_held_of_other {T : Type} (addrL : memory.AddressList T) (s4 : U32) (s6 : U128)
    (a : T) (ad : memory.Addresses (Slice U32) (Slice U128))
    (hA : addrL.ipv4 a = ok ad.v4 ∧ addrL.ipv6 a = ok ad.v6)
    (l r : fictionet_core.addresses.Address) (h : OtherAddr ad.v4 ad.v6 l r) :
    check addrL s4 s6 a l = ok SourceCheck.Held ∧ same_family l r = ok true := by
  rcases l with u | u <;> rcases r with y | y <;> simp only [OtherAddr] at h
  · obtain ⟨h0, hm⟩ := h
    obtain ⟨b, hb, hbv⟩ := held4_spec ad.v4 (core.num.U32.from_be_bytes u)
    have hb' : b = true := hbv.2 ⟨h0, hm⟩
    subst hb'
    obtain ⟨g, hg, -⟩ := group4_spec s4
    refine ⟨?_, rfl⟩
    unfold check holds
    simp [lift, h0, hg, hb, hA.1, hA.2]
  · obtain ⟨h0, hm⟩ := h
    obtain ⟨b, hb, hbv⟩ := held6_spec ad.v6 (core.num.U128.from_be_bytes u)
    have hb' : b = true := hbv.2 ⟨h0, hm⟩
    subst hb'
    obtain ⟨g, hg, -⟩ := group6_spec s6
    refine ⟨?_, rfl⟩
    unfold check holds
    simp [lift, h0, hg, hb, hA.1, hA.2]

/-- `check` never answers the bootstrap mark. -/
theorem check_not_unspecified {T : Type} (addrL : memory.AddressList T) (s4 : U32) (s6 : U128)
    (ad : T) (hA : UdpQueue.AddrReads addrL ad)
    (a : fictionet_core.addresses.Address) : check addrL s4 s6 ad a ≠ ok SourceCheck.Unspecified := by
  intro h
  rcases a with o | o
  · obtain ⟨b, hb⟩ := holds_total addrL s4 s6 ad hA (.V4 o)
    obtain ⟨g, hg, -⟩ := group4_spec s4
    unfold check at h
    by_cases h0 : core.num.U32.from_be_bytes o = 0#u32 <;>
      simp only [lift, bind_ok, h0, ↓reduceIte, hb, hg] at h <;> split at h <;> simp at h
  · obtain ⟨b, hb⟩ := holds_total addrL s4 s6 ad hA (.V6 o)
    obtain ⟨g, hg, -⟩ := group6_spec s6
    unfold check at h
    by_cases h0 : core.num.U128.from_be_bytes o = 0#u128 <;>
      simp only [lift, bind_ok, h0, ↓reduceIte, hb, hg] at h <;> split at h <;> simp at h

/-- A queued entry with only its source check changed stands for the same send. -/
theorem sendOf_sameBut {c : Cfg} {pay : List U8} {m m' : Meta}
    {p : Udp.Host.SendRequest × Option Udp.Host.Address} {T : Type} {addrL : memory.AddressList T}
    {a : T} (hA : addrL.ipv4 a = ok c.addrs.v4 ∧ addrL.ipv6 a = ok c.addrs.v6)
    (hm : UdpQueue.SameBut addrL c.s4 c.s6 a m m')
    (h : SendOf c pay m p) : SendOf c pay m' p := by
  obtain ⟨e, rfl, he⟩ := hm
  obtain ⟨⟨sp, sc, tos, hl, df, hent, h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, h6, h7, h8, h9, h10, h11, h12⟩
  rcases he with rfl | ⟨sp', sc', tos', hl', df', sc'', he1, hnu, rfl, hchk⟩
  · exact ⟨sp, sc, tos, hl, df, hent, h1, h2, h3, h4, h5⟩
  · rw [hent] at he1
    cases he1
    refine ⟨sp, sc'', tos, hl, df, rfl, h1, h2, h3, h4, ?_⟩
    rcases h5 with ⟨-, hres, h5 | ⟨ho, -⟩⟩ | ⟨hU, -⟩
    · refine Or.inl ⟨?_, hres, Or.inl h5⟩
      intro hU
      subst hU
      have hsf : same_family m.local m.remote = ok true := by
        revert h5; unfold source_ok
        rcases m.local with x | x <;> rcases m.remote with y | y <;> simp [same_family]
      have := hchk hsf
      exact absurd this (check_not_unspecified addrL c.s4 c.s6 a ⟨⟨_, hA.1⟩, ⟨_, hA.2⟩⟩ m.local)
    · obtain ⟨hck, hsf⟩ := check_held_of_other addrL c.s4 c.s6 a c.addrs hA m.local m.remote ho
      have := hchk hsf
      rw [hck, Result.ok.injEq] at this
      exact Or.inl ⟨(by rw [← this]; intro h; cases h), hres, Or.inr ⟨ho, this.symm⟩⟩
    · exact absurd hU hnu

theorem forall₂_sendOf_sameBut {c : Cfg} {pay : List U8} {T : Type} {addrL : memory.AddressList T}
    {a : T} (hA : addrL.ipv4 a = ok c.addrs.v4 ∧ addrL.ipv6 a = ok c.addrs.v6) :
    ∀ {es es' : List Meta} {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)},
      List.Forall₂ (UdpQueue.SameBut addrL c.s4 c.s6 a) es es' → List.Forall₂ (SendOf c pay) es g →
      List.Forall₂ (SendOf c pay) es' g
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 h2, .cons h3 h4 =>
    .cons (sendOf_sameBut hA h1 h3) (forall₂_sendOf_sameBut hA h2 h4)

/-- `Socket::check_source` on a socket whose send queue stands for the sends
`g` leaves one whose send queue stands for them too, its port, addresses
and receive queue unchanged. -/
theorem check_source_row {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) {c : Cfg} (s : Socket M P)
    {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (htx : ∃ es met pay, View refM refP s.tx es met pay ∧ c.cap ≤ pay.length ∧
      List.Forall₂ (SendOf c pay.val) es g)
    (s4 : U32) (s6 : U128) (h4 : s4 = c.s4) (h6 : s6 = c.s6) {T : Type} (addrL : memory.AddressList T)
    (a : T) (hA : addrL.ipv4 a = ok c.addrs.v4 ∧ addrL.ipv6 a = ok c.addrs.v6) :
    ∃ s', Socket.check_source refM mutM refP mutP addrL s s4 s6 a = ok s' ∧ s'.port = s.port ∧
      s'.address = s.address ∧ s'.remote = s.remote ∧ s'.rx = s.rx ∧ s'.deferred = s.deferred ∧
      s'.bootstrap = s.bootstrap ∧
      ∃ es met pay, View refM refP s'.tx es met pay ∧ c.cap ≤ pay.length ∧
        List.Forall₂ (SendOf c pay.val) es g := by
  obtain ⟨es, met, pay, v, hcap, hf⟩ := htx
  obtain ⟨s', es', met', hck, hp, ha, hr, hrx, hd, hb, -, -, -, -, v', hsb⟩ :=
    UdpQueue.check_source_view refM mutM refP mutP hM s v addrL s4 s6 a ⟨⟨_, hA.1⟩, ⟨_, hA.2⟩⟩
  subst h4 h6
  exact ⟨s', hck, hp, ha, hr, hrx, hd, hb, es', met', pay, v', hcap, forall₂_sendOf_sameBut hA hsb hf⟩


private theorem udp_bind_some_ne_zero {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s : Udp X M P R AD)
    (addr : Option fictionet_core.addresses.Address) (port : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (hrp0 : rp ≠ 0#u16) :
    Udp.bind mem s ⟨addr, port, some (ra, rp)⟩ =
      (match addr with
      | none =>
        if port = 0#u16 then Udp.bind_ephemeral mem s ⟨none, port, some (ra, rp)⟩
        else do
          let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
          let (bo, o, t) ← Udp.bind_loop2 mem s.rows s.source4 s.source6 s.addresses port ra rp count
            core.num.Usize.MAX 0#usize
          ok (.Bound bo o, { s with rows := t })
      | some a => do
        let b ← Udp.own mem s a
        if b then
          let b1 ← same_family a ra
          if b1 then
            if port = 0#u16 then Udp.bind_ephemeral mem s ⟨some a, port, some (ra, rp)⟩
            else do
              let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
              let (bo, o, t) ← Udp.bind_loop3 mem s.rows s.source4 s.source6 s.addresses a port ra rp
                count core.num.Usize.MAX 0#usize
              ok (.Bound bo o, { s with rows := t })
          else
            ok (.Bound (.Refused .FamilyMismatch) none, s)
        else
          ok (.Bound (.Refused .NotLocal) none, s)) := by
  rcases rp with ⟨⟨⟨n, hn⟩⟩⟩
  cases n with
  | zero =>
    exfalso; exact hrp0 (UScalar.eq_of_val_eq rfl)
  | succ k =>
    cases addr <;> (unfold Udp.bind; rfl)

/-- Shared `Sim` preservation when binding a non-clashing nonzero port into free row `F`. -/
private theorem sim_bind_free {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n F : Usize} {s0 : Socket M P} {back : Option (Socket M P) → R}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (chosen : fictionet_interface_datagrams_with_ports.BindRequest)
    (out : Slice U8) (h0 : chosen.port ≠ 0#u16)
    (hFn : F.val < n.val) (hs0 : rowsI.row s.rows F = ok (some s0)) (hp0 : s0.port = 0#u16)
    (hrm : rowsI.row_mut s.rows F = ok (some s0, back))
    (hnc : ∀ j : Usize, j.val < n.val → ¬ Clash rowsI s.rows chosen j)
    (eb' : U64) (qeb' : Nat) (heb : eb'.val = qeb' % 2 ^ 64)
    (s1 : Socket M P) (h1p : s1.port = chosen.port) (h1a : s1.address = chosen.address)
    (h1r : s1.remote = chosen.remote) (h1rx : s1.rx = s0.rx) (h1b : s1.bootstrap = .Off)
    (h1tx : ∀ g : List (Udp.Host.SendRequest × Option Udp.Host.Address),
      (∃ es met pay, View refM refP s0.tx es met pay ∧ c.cap ≤ pay.length ∧
        List.Forall₂ (SendOf c pay.val) es g) →
      ∃ es met pay, View refM refP s1.tx es met pay ∧ c.cap ≤ pay.length ∧
        List.Forall₂ (SendOf c pay.val) es g) :
    let p := (bindOf chosen).receivePort
    p ∉ q.host.ports ∧
    Sim refM refP rowsI addrL BOOT c
      ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD)
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb' }
      (ups ++ [.answer (some (.Bound (.Bound ⟨chosen.address, chosen.port, chosen.remote⟩) (some F)), out)]) n := by
  dsimp only
  set p := (bindOf chosen).receivePort with hpdef
  have hp1 : portOfSock s1 = p := by
    simp only [portOfSock, h1p, h1a, h1r, hpdef, bindOf, Udp.Host.BindRequest.receivePort]
  have hs1p : s1.port = chosen.port := h1p
  obtain ⟨hcnt, hrows⟩ := hRows.1.2 s.rows F s0 back hrm s1
  have hslots : Udp.Host.udpSlotCount rowsI (back (some s1)) = c.slotCount := by
    rw [udpSlotCount_row_mut rowsI hRows hs.count hs0 hrm, hs.slots]
  have hold : ∀ j : Usize, j.val < n.val → ∀ sj, rowsI.row s.rows j = ok (some sj) →
      sj.port ≠ 0#u16 → j ≠ F := by
    intro j _ sj hsj hpj e
    subst e
    rw [hs0, Result.ok.injEq, Option.some.injEq] at hsj
    subst hsj
    exact hpj hp0
  have hnotin : p ∉ q.host.ports := by
    intro hin
    obtain ⟨j, sj, hj, hsj, hpj, he⟩ := (hs.ports p).1 hin
    exact hnc j hj ⟨sj, hsj, hpj, by rw [← he]; exact overlaps_refl p⟩
  have hrow' : ∀ j, rowsI.row (back (some s1)) j =
      if j = F then ok (some s1) else rowsI.row s.rows j := hrows
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hupF : handlePort (ups ++ [.answer (some (.Bound (.Bound
      { address := chosen.address, port := chosen.port, remote := chosen.remote }) (some F)), out)]) F = p := by
    rw [handlePort_append]; simp only [↓reduceIte]; rfl
  have hupj : ∀ j, j ≠ F → handlePort (ups ++ [.answer (some (.Bound (.Bound
      { address := chosen.address, port := chosen.port, remote := chosen.remote }) (some F)), out)]) j =
      handlePort ups j := by
    intro j hj; rw [handlePort_append]; simp only [show F ≠ j from fun e => hj e.symm, ↓reduceIte]
  refine ⟨hnotin, hs.config, ⟨hs.ephemeral.1, heb⟩,
    by rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows =
      back (some s1) from rfl, hcnt, hs.count],
    hslots, ?_, List.nodup_cons.2 ⟨hnotin, hs.nodup⟩, ?_,
    fun h hh' => List.mem_cons_of_mem _ (hs.heldPorts h hh'), hs.errs, hs.sentBound, ?_, ?_, ?_, hs.bootstrapMode⟩
  · intro p'
    show p' ∈ p :: q.host.ports ↔ _
    rw [List.mem_cons, hs.ports p']
    constructor
    · rintro (rfl | ⟨j, sj, hj, hsj, hpj, rfl⟩)
      · exact ⟨F, s1, hFn, by rw [hrow']; simp, by rw [hs1p]; exact h0, hp1.symm⟩
      · refine ⟨j, sj, hj, ?_, hpj, rfl⟩
        rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]; exact hsj
    · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
      rw [hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; exact Or.inl hp1
      · rw [ite_eq_right e] at hsj; exact Or.inr ⟨j, sj, hj, hsj, hpj, rfl⟩
  · intro i j si sj hi hj hsi hsj hpi hpj hij
    show ¬ (portOfSock si).Overlaps (portOfSock sj)
    rw [hrow'] at hsi hsj
    by_cases ei : i = F
    · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi
      subst hsi
      have ej : j ≠ F := fun e => hij (by rw [ei, e])
      rw [ite_eq_right ej] at hsj
      intro ho
      rw [hp1] at ho
      exact hnc j hj ⟨sj, hsj, hpj, overlaps_symm ho⟩
    · rw [ite_eq_right ei] at hsi
      by_cases ej : j = F
      · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        exact fun ho => hnc i hi ⟨si, hsi, hpi, by rw [hp1] at ho; exact ho⟩
      · rw [ite_eq_right ej] at hsj
        exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
  · refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
    · show Row refM refP c { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb' } _ j sj (g j.val)
      rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows = back (some s1) from rfl,
        hrow'] at hsj
      by_cases e : j = F
      · subst e
        rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        have h0' := hg j s0 hFn hs0
        refine ⟨by rw [hupF, hs1p]; simp [h0, hp1], ?_, h1tx _ h0'.tx⟩
        obtain ⟨es, met, pay, hv, hcap, hdg, hes0, -⟩ := h0'.rx
        rw [← h1rx] at hv
        refine ⟨es, met, pay, hv, hcap, hdg, fun e => absurd e (by rw [hs1p]; exact h0), fun _ => ?_⟩
        rw [hes0 hp0, List.map_nil]
        show q.host.held.filter (fun h => decide (h.port = portOfSock s1)) = []
        rw [List.filter_eq_nil_iff]
        intro h hm e
        have := hs.heldPorts h hm
        rw [of_decide_eq_true e, hp1] at this
        exact hnotin this
      · rw [ite_eq_right e] at hsj
        exact row_congr (hg j sj hj hsj) rfl (hupj j e)
    · rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows = back (some s1) from rfl,
        hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e] at hsj; simp at hsj
      · rw [ite_eq_right e] at hsj
        obtain ⟨h1, h2⟩ := hgn j hj hsj
        exact ⟨h1, by rw [hupj j e]; exact h2⟩
  · intro i hi
    have e : i ≠ F := fun e => by rw [e] at hi; omega
    rw [hupj i e]
    exact hs.far i hi
  · rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows =
      back (some s1) from rfl]
    refine ⟨hs.boot.1, fun p' => ?_, fun j sj hj hsj hb => ?_⟩
    · show p' ∈ q.host.bootstrap ↔ _
      rw [hs.boot.2.1 p']
      constructor
      · rintro ⟨j, sj, hj, hsj, hpj, hb, hc, rfl⟩
        refine ⟨j, sj, hj, ?_, hpj, hb, hc, rfl⟩
        rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]; exact hsj
      · rintro ⟨j, sj, hj, hsj, hpj, hb, hc, rfl⟩
        rw [hrow'] at hsj
        by_cases e : j = F
        · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
          subst hsj; rw [h1b] at hb; cases hb
        · rw [ite_eq_right e] at hsj; exact ⟨j, sj, hj, hsj, hpj, hb, hc, rfl⟩
    · rw [hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; rw [h1b] at hb; cases hb
      · rw [ite_eq_right e] at hsj; exact hs.boot.2.2 j sj hj hsj hb

/-- Ephemeral bind (`req.port = 0`, RFC 6056 Algorithm 1) after address and
remote-port checks have passed. -/
private theorem bind_ephemeral_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (hp0 : req.port = 0#u16)
    (hloc : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (hrem : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Udp.bind_ephemeral (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
        ok (x, s') ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host
          (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount))
          (.bind r) host' ∧
        answerUp (some x, out) (.result (.bind r)) ∧
        Sim refM refP rowsI addrL BOOT c s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (some x, out)]) n := by
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hddef
  have hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  obtain ⟨fo, hflo, hflm⟩ := find_free_row_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT s.rows n hR
    n.val 0#usize (by simp) (by simp)
  have hffr : Udp.find_free_row (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s = ok fo := by
    unfold Udp.find_free_row; simp [hs.count, hflo]
  have hreq0 : (bindOf req).port = 0 := by simp [bindOf, hp0]
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  rcases fo with _ | F
  · have hle := no_free_row_slotCount_le hs (fun j hj => hflm j (by simp) hj)
    refine ⟨.Bound (.Refused .TableFull) none, s, by unfold Udp.bind_ephemeral; simp [hffr],
      .refused .tableFull, q.host, ⟨⟨c.slotCount, rfl, hle⟩, hh.symm⟩, rfl, ?_⟩
    exact sim_ups hs (fun j => by rw [handlePort_append])
  · obtain ⟨-, hFn, s0, hs0, hs0p⟩ := hflm
    obtain ⟨rand, hrand⟩ := UdpEphemeral.ephemeral_draw_total s.ephemeral_key s.ephemeral_binds
    have hrand_c : ephemeral_draw c.ephemeralKey s.ephemeral_binds = ok rand := by
      rw [← hs.ephemeral.1]; exact hrand
    have hd_eq : d = { rand := rand.val } :=
      ephemeralDrawOf_eq c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
        s.ephemeral_binds rand hs.ephemeral.2 hrand_c
    set eb1 : U64 := core.num.U64.wrapping_add s.ephemeral_binds 1#u64 with heb1
    have heb1_val : eb1.val = (q.ephemeralBinds + 1) % 2 ^ 64 := by
      have hwrap : eb1.val = (s.ephemeral_binds.val + 1) % 2 ^ 64 := by
        rw [heb1, core.num.U64.wrapping_add_val_eq]
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
        rw [hsz]
        rfl
      rw [hwrap, hs.ephemeral.2, Nat.mod_add_mod]
    obtain ⟨g0, hg0, hgn0, hperm0⟩ := hs.rows
    have hs_eb : Sim refM refP rowsI addrL BOOT c ({ s with ephemeral_binds := eb1 } : Udp X M P R AD)
        { q with ephemeralBinds := q.ephemeralBinds + 1 } ups n :=
      ⟨hs.config, ⟨hs.ephemeral.1, heb1_val⟩, hs.count, hs.slots, hs.ports, hs.nodup, hs.apart,
        hs.heldPorts, hs.errs, hs.sentBound,
        ⟨g0, fun i si hi hsi => row_congr (hg0 i si hi hsi) rfl rfl, hgn0, hperm0⟩, hs.far, hs.boot, hs.bootstrapMode⟩
    obtain ⟨po, hsel, heph, hpo⟩ := select_ephemeral_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hs_eb hR req rand
    have hreq_eq : ({ (bindOf req) with port := 0 } : Udp.Host.BindRequest) = bindOf req := by
      rcases req with ⟨addr, port, rem⟩
      simp only [bindOf] at *
      rw [hp0]; rfl
    rw [hreq_eq, ← hd_eq] at heph
    rcases po with _ | port
    · refine ⟨.Bound (.Refused .NoEphemeralPort) none, { s with ephemeral_binds := eb1 },
        by unfold Udp.bind_ephemeral; simp [hffr, hrand, lift, ← heb1, hsel],
        .refused .noEphemeralPort, q.host, ⟨⟨hreq0, heph⟩, hh.symm⟩, rfl, ?_⟩
      simpa [Udp.Host.nextEphemeralBinds, hreq0] using
        sim_ups hs_eb (fun j => by rw [handlePort_append])
    · obtain ⟨hge, hpne0, hnc⟩ := hpo port rfl
      obtain ⟨o', back, hro', hrm⟩ := hRows.1.1 s.rows F
      rw [hs0, Result.ok.injEq] at hro'; subst hro'
      have hsb := socket_bind_bound refM mutM refP mutP s0 { req with port := port } hpne0
      obtain ⟨s2, hck, h2p, h2a, h2r, h2rx, -, h2b, h2tx⟩ := check_source_row refM mutM refP mutP hM
        { s0 with
          port := port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off } (hg0 F s0 hFn hs0).tx s.source4 s.source6 hs.config.1 hs.config.2.1 addrL _ hs.config.2.2.2.2.1
      obtain ⟨hnotin, hsim'⟩ := sim_bind_free refM refP rowsI addrL BOOT hRows hs { req with port := port } out
        hpne0 hFn hs0 hs0p hrm hnc eb1 (q.ephemeralBinds + 1) heb1_val s2 h2p h2a h2r h2rx h2b
        (fun g' htx => by
          obtain ⟨es, met, pay, v, hcap, hf⟩ := htx
          obtain ⟨s3, hck3, -, -, -, -, -, -, h3tx⟩ := check_source_row (c := c) refM mutM refP mutP hM
            { s0 with
              port := port
              address := req.address
              checked4 := SourceCheck.Unchecked
              checked6 := SourceCheck.Unchecked
              remote := req.remote
              bootstrap := Bootstrap.Off } ⟨es, met, pay, v, hcap, hf⟩ s.source4 s.source6 hs.config.1 hs.config.2.1 addrL _ hs.config.2.2.2.2.1
          rw [hck, Result.ok.injEq] at hck3
          subst hck3
          exact h3tx)
      set chosen := ({ req with port := port } : fictionet_interface_datagrams_with_ports.BindRequest)
      have hbe : Udp.bind_ephemeral (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
          ok (.Bound (.Bound ⟨req.address, port, req.remote⟩) (some F),
            { s with rows := back (some s2), ephemeral_binds := eb1 }) := by
        unfold Udp.bind_ephemeral
        dsimp only [chosen] at hsb
        simp [hffr, hrand, lift, ← heb1, hsel, hrm, hsb, hs.config.2.2.2.2.1, hck]
      refine ⟨_, _, hbe, .bound (bindOf chosen).receivePort,
        { q.host with ports := (bindOf chosen).receivePort :: q.host.ports },
        ⟨⟨hloc, hrem, hnotin, Or.inr ⟨hreq0, port.val, rfl, heph⟩⟩, rfl⟩, rfl, ?_⟩
      simpa [Udp.Host.nextEphemeralBinds, hreq0, chosen] using hsim'

/-- Any bind call (`admits := True`) is `rfc/udp`'s bind rule (`Step` on
`.bind`): refused for remote port zero (RFC 8085 5.1), for a local address not
belonging to the host (RFC 1122 4.1.5), for a family mismatch between local and
remote addresses, when every socket row is already bound (`TableFull`), when an
ephemeral bind finds no suitable port (`NoEphemeralPort`), or when an explicit
port overlaps an existing receive port (`InUse`); otherwise the receive port
created (ephemeral via RFC 6056 Algorithm 1 when `req.port = 0`, or explicit),
keeping `Sim`. -/
theorem bind_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hRows : RowsOk rowsI) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now (.Bind req)
        out = ok (x, s', out) ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host
          (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount))
          (.bind r) host' ∧
        answerUp (x, out) (.result (.bind r)) ∧
        Sim refM refP rowsI addrL BOOT c s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (x, out)]) n := by
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hddef
  have hcall : ∀ x s', Udp.bind (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
      ok (x, s') → Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.Bind req) out = ok (some x, s', out) := by
    intro x s' h; simp [Udp.call, h]
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  -- Shared finish for an explicit nonzero port once the scan loop returns `(bo, oh, rt)`.
  have finish : ∀ (h0 : req.port ≠ 0#u16)
      (bo : fictionet_interface_datagrams_with_ports.BindOutcome) (oh : Option Usize) (rt : R),
      Udp.bind (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
        ok (.Bound bo oh, { s with rows := rt }) →
      (∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c) →
      (∀ ra rp, (bindOf req).remote = some (ra, rp) →
        1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) →
      ((∃ j : Usize, (0#usize).val ≤ j.val ∧ j.val < n.val ∧ Clash rowsI s.rows req j ∧
          (bo, oh, rt) = (.Refused .InUse, none, s.rows)) ∨
       ((∀ j : Usize, (0#usize).val ≤ j.val → j.val < n.val → ¬ Clash rowsI s.rows req j) ∧
        (((∀ j : Usize, j.val < n.val → ¬ Free rowsI s.rows j) ∧
            (bo, oh, rt) = (.Refused .TableFull, none, s.rows)) ∨
         (∃ F : Usize, F.val < n.val ∧ Free rowsI s.rows F ∧
            (∀ j : Usize, j.val < F.val → ¬ Free rowsI s.rows j) ∧
            ∃ s0 back, rowsI.row_mut s.rows F = ok (some s0, back) ∧ ∃ o s1 s2,
              Socket.bind refM mutM refP mutP s0 req = ok (o, s1) ∧
              Socket.check_source refM mutM refP mutP addrL s1 s.source4 s.source6 s.addresses = ok s2 ∧
              (bo, oh, rt) = (o, some F, back (some s2)))))) →
      ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now (.Bind req)
          out = ok (x, s', out) ∧
        ∃ r host', Udp.Host.Step (Message := Msg) q.host
            (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount))
            (.bind r) host' ∧
          answerUp (x, out) (.result (.bind r)) ∧
          Sim refM refP rowsI addrL BOOT c s'
            { q with host := host',
                     ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                       (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
            (ups ++ [.answer (x, out)]) n := by
    intro h0 bo oh rt hbind hloc hrem hm
    have hreq_ne0 : (bindOf req).port ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    rcases hm with ⟨j, -, hj, ⟨sj, hsj, hpj, hoj⟩, hEq⟩ | ⟨hnc, ⟨hnofree, hEq⟩ | ⟨F, hFn, hFree, -, s0, back, hrm, o, s1, s2, hb, hck, hEq⟩⟩
    · cases hEq
      refine ⟨some (.Bound (.Refused .InUse) none), _, hcall _ _ hbind, .refused .inUse, q.host,
        ⟨⟨portOfSock sj, (hs.ports _).2 ⟨j, sj, hj, hsj, hpj, rfl⟩, hoj⟩, hh.symm⟩, rfl, ?_⟩
      exact sim_ups hs (fun hd => by rw [handlePort_append])
    · cases hEq
      have hle := no_free_row_slotCount_le hs hnofree
      refine ⟨some (.Bound (.Refused .TableFull) none), _, hcall _ _ hbind, .refused .tableFull, q.host,
        ⟨⟨c.slotCount, rfl, hle⟩, hh.symm⟩, rfl, ?_⟩
      exact sim_ups hs (fun hd => by rw [handlePort_append])
    · cases hEq
      rw [socket_bind_bound refM mutM refP mutP s0 req h0, Result.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨s0', hs0, hp0⟩ := hFree
      obtain ⟨o', back', hro, hrm'⟩ := hRows.1.1 s.rows F
      rw [hrm, Result.ok.injEq, Prod.mk.injEq] at hrm'
      obtain ⟨rfl, -⟩ := hrm'
      rw [hs0, Result.ok.injEq, Option.some.injEq] at hro; subst s0'
      have hrow0 := (hs.rows.choose_spec.1 F s0 hFn hs0).tx
      obtain ⟨s3, hck3, h3p, h3a, h3r, h3rx, -, h3b, -⟩ := check_source_row refM mutM refP mutP hM
        { s0 with
          port := req.port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off } hrow0 s.source4 s.source6 hs.config.1 hs.config.2.1 addrL _ hs.config.2.2.2.2.1
      rw [hck, Result.ok.injEq] at hck3
      subst hck3
      obtain ⟨hnotin, hsim'⟩ := sim_bind_free refM refP rowsI addrL BOOT hRows hs req out h0 hFn hs0 hp0 hrm
        (fun j hj => hnc j (by simp) hj) s.ephemeral_binds q.ephemeralBinds hs.ephemeral.2 s2 h3p h3a h3r
        h3rx h3b (fun g' htx => by
          obtain ⟨s4, hck4, -, -, -, -, -, -, h4tx⟩ := check_source_row (c := c) refM mutM refP mutP hM
            { s0 with
              port := req.port
              address := req.address
              checked4 := SourceCheck.Unchecked
              checked6 := SourceCheck.Unchecked
              remote := req.remote
              bootstrap := Bootstrap.Off } htx s.source4 s.source6 hs.config.1 hs.config.2.1 addrL _ hs.config.2.2.2.2.1
          rw [hck, Result.ok.injEq] at hck4
          subst hck4
          exact h4tx)
      refine ⟨_, _, hcall _ _ hbind, .bound (bindOf req).receivePort,
        { q.host with ports := (bindOf req).receivePort :: q.host.ports },
        ⟨⟨hloc, hrem, hnotin, Or.inl ⟨rfl, by simp [bindOf, Udp.Host.BindRequest.receivePort]; scalar_tac⟩⟩,
          rfl⟩, rfl, ?_⟩
      simpa [Udp.Host.nextEphemeralBinds, hreq_ne0] using hsim'
  have hchkAll : ∀ (rq : fictionet_interface_datagrams_with_ports.BindRequest), rq.port ≠ 0#u16 →
      ∀ F s0, F.val < n.val → rowsI.row s.rows F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind refM mutM refP mutP s0 rq = ok (o, s1) →
        ∃ s2, Socket.check_source refM mutM refP mutP addrL s1 s.source4 s.source6 s.addresses = ok s2 := by
    intro rq hrq F s0 hF hs0 _ o s1 hb
    rw [socket_bind_bound refM mutM refP mutP s0 rq hrq, Result.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨s2, hck, -⟩ := check_source_row refM mutM refP mutP hM
      { s0 with
        port := rq.port
        address := rq.address
        checked4 := SourceCheck.Unchecked
        checked6 := SourceCheck.Unchecked
        remote := rq.remote
        bootstrap := Bootstrap.Off } (hs.rows.choose_spec.1 F s0 hF hs0).tx s.source4 s.source6 hs.config.1 hs.config.2.1 addrL _ hs.config.2.2.2.2.1
    exact ⟨s2, hck⟩
  rcases req with ⟨addr, port, rem⟩
  cases rem with
  | none =>
    cases addr with
    | none =>
      by_cases h0 : port = 0#u16
      · subst h0
        obtain ⟨x, s', hbe, r, host', hst, hans, hsim'⟩ :=
          bind_ephemeral_sim refM mutM refP mutP rowsI addrL BOOT hM hRows hs ⟨none, 0#u16, none⟩ out rfl
            (fun a h => by simp [bindOf] at h) (fun _ _ h => by simp [bindOf, remoteOf] at h)
        exact ⟨some x, s', hcall _ _ (by unfold Udp.bind; simp [hbe]), r, host', hst, hans, hsim'⟩
      · obtain ⟨⟨bo, oh, rt⟩, hr, hm⟩ := bind_loop_generic refM mutM refP mutP rowsI hRows s.rows
          ⟨none, port, none⟩ n hs.count
          (fun s1 => Socket.check_source refM mutM refP mutP addrL s1 s.source4 s.source6 s.addresses)
          (fun free at' => Udp.bind_loop0 (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
            s.rows s.source4 s.source6 s.addresses port n free at')
          (fun free at' => by rw [Udp.bind_loop0]; rfl)
          (hchkAll _ h0)
          n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
          (Or.inl ⟨rfl, fun j hj => by simp at hj⟩)
        exact finish h0 bo oh rt (by unfold Udp.bind; simp [h0, hs.count, hr])
          (fun a h => by simp [bindOf] at h)
          (fun _ _ h => by simp [bindOf, remoteOf] at h) hm
    | some a =>
      obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hcfg
        hs.config.1 hs.config.2.1 hs.config.2.2.2.2.1 a
      cases bown
      · refine ⟨some (.Bound (.Refused .NotLocal) none), s,
          hcall _ _ (by unfold Udp.bind; simp [hown]),
          .refused .notLocal, q.host, ⟨⟨toAddress a, by simp [bindOf], fun h => by
            have := hownv.2 h; cases this⟩, hh.symm⟩, rfl,
          sim_ups hs (fun hd => by rw [handlePort_append])⟩
      · have haloc : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
        by_cases h0 : port = 0#u16
        · subst h0
          obtain ⟨x, s', hbe, r, host', hst, hans, hsim'⟩ :=
            bind_ephemeral_sim refM mutM refP mutP rowsI addrL BOOT hM hRows hs ⟨some a, 0#u16, none⟩ out rfl
              (fun a' h => by simp [bindOf] at h; subst h; exact haloc)
              (fun _ _ h => by simp [bindOf, remoteOf] at h)
          exact ⟨some x, s', hcall _ _ (by unfold Udp.bind; simp [hown, hbe]), r, host', hst, hans, hsim'⟩
        · obtain ⟨⟨bo, oh, rt⟩, hr, hm⟩ := bind_loop_generic refM mutM refP mutP rowsI hRows s.rows
            ⟨some a, port, none⟩ n hs.count
            (fun s1 => Socket.check_source refM mutM refP mutP addrL s1 s.source4 s.source6 s.addresses)
            (fun free at' => Udp.bind_loop1 (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
              s.rows s.source4 s.source6 s.addresses a port n free at')
            (fun free at' => by rw [Udp.bind_loop1]; rfl)
            (hchkAll _ h0)
            n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
            (Or.inl ⟨rfl, fun j hj => by simp at hj⟩)
          exact finish h0 bo oh rt (by unfold Udp.bind; simp [hown, h0, hs.count, hr])
            (fun a' h => by simp [bindOf] at h; subst h; exact haloc)
            (fun _ _ h => by simp [bindOf, remoteOf] at h) hm
  | some p =>
    rcases p with ⟨ra, rp⟩
    by_cases hrp0 : rp = 0#u16
    · subst hrp0
      refine ⟨some (.Bound (.Refused .PortZero) none), s,
        hcall _ _ (by unfold Udp.bind; rfl),
        .refused .portZero, q.host,
        ⟨Or.inr ⟨toAddress ra, by simp [bindOf, remoteOf]⟩, hh.symm⟩, rfl,
        sim_ups hs (fun hd => by rw [handlePort_append])⟩
    · have hrp_pos : 1 ≤ rp.val := by
        have : rp.val ≠ 0 := fun h => hrp0 (UScalar.eq_of_val_eq h)
        omega
      cases addr with
      | none =>
        by_cases h0 : port = 0#u16
        · subst h0
          obtain ⟨x, s', hbe, r, host', hst, hans, hsim'⟩ :=
            bind_ephemeral_sim refM mutM refP mutP rowsI addrL BOOT hM hRows hs ⟨none, 0#u16, some (ra, rp)⟩ out rfl
              (fun a h => by simp [bindOf] at h) (fun ra' rp' hrem => by
                simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
                obtain ⟨rfl, rfl⟩ := hrem
                exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla⟩)
          exact ⟨some x, s', hcall _ _ (by
              rw [udp_bind_some_ne_zero _ s none 0#u16 ra rp hrp0]; simp [hbe]),
            r, host', hst, hans, hsim'⟩
        · obtain ⟨⟨bo, oh, rt⟩, hr, hm⟩ := bind_loop_generic refM mutM refP mutP rowsI hRows s.rows
            ⟨none, port, some (ra, rp)⟩ n hs.count
            (fun s1 => Socket.check_source refM mutM refP mutP addrL s1 s.source4 s.source6 s.addresses)
            (fun free at' => Udp.bind_loop2 (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
              s.rows s.source4 s.source6 s.addresses port ra rp n free at')
            (fun free at' => by rw [Udp.bind_loop2]; rfl)
            (hchkAll _ h0)
            n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
            (Or.inl ⟨rfl, fun j hj => by simp at hj⟩)
          refine finish h0 bo oh rt (by
              rw [udp_bind_some_ne_zero _ s none port ra rp hrp0]
              simp only [h0, ↓reduceIte, hs.count, bind_ok, hr]; rfl)
            (fun a h => by simp [bindOf] at h) (fun ra' rp' hrem => ?_) hm
          simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
          obtain ⟨rfl, rfl⟩ := hrem
          exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla⟩
      | some a =>
        obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hcfg
          hs.config.1 hs.config.2.1 hs.config.2.2.2.2.1 a
        cases bown
        · refine ⟨some (.Bound (.Refused .NotLocal) none), s,
            hcall _ _ (by
              rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]
              simp only [hown, bind_ok, Bool.false_eq_true, ↓reduceIte]),
            .refused .notLocal, q.host, ⟨⟨toAddress a, by simp [bindOf], fun h => by
              have := hownv.2 h; cases this⟩, hh.symm⟩, rfl,
            sim_ups hs (fun hd => by rw [handlePort_append])⟩
        · have haloc : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
          have hsf := same_family_spec a ra
          cases hsfv : (toAddress a).sameFamily (toAddress ra)
          · rw [hsfv] at hsf
            refine ⟨some (.Bound (.Refused .FamilyMismatch) none), s,
              hcall _ _ (by
                rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]
                simp only [hown, hsf, bind_ok, Bool.false_eq_true, ↓reduceIte]),
              .refused .familyMismatch, q.host,
              ⟨⟨toAddress a, toAddress ra, rp.val, by simp [bindOf], by simp [bindOf, remoteOf], hsfv⟩,
                hh.symm⟩, rfl,
              sim_ups hs (fun hd => by rw [handlePort_append])⟩
          · rw [hsfv] at hsf
            by_cases h0 : port = 0#u16
            · subst h0
              obtain ⟨x, s', hbe, r, host', hst, hans, hsim'⟩ :=
                bind_ephemeral_sim refM mutM refP mutP rowsI addrL BOOT hM hRows hs ⟨some a, 0#u16, some (ra, rp)⟩ out rfl
                  (fun a' h => by simp [bindOf] at h; subst h; exact haloc) (fun ra' rp' hrem => by
                    simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
                    obtain ⟨rfl, rfl⟩ := hrem
                    exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla; subst hla; exact hsfv⟩)
              exact ⟨some x, s', hcall _ _ (by
                  rw [udp_bind_some_ne_zero _ s (some a) 0#u16 ra rp hrp0]
                  simp [hown, hsf, hbe]),
                r, host', hst, hans, hsim'⟩
            · obtain ⟨⟨bo, oh, rt⟩, hr, hm⟩ := bind_loop_generic refM mutM refP mutP rowsI hRows s.rows
                ⟨some a, port, some (ra, rp)⟩ n hs.count
                (fun s1 => Socket.check_source refM mutM refP mutP addrL s1 s.source4 s.source6 s.addresses)
                (fun free at' => Udp.bind_loop3 (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                  s.rows s.source4 s.source6 s.addresses a port ra rp n free at')
                (fun free at' => by rw [Udp.bind_loop3]; rfl)
                (hchkAll _ h0)
                n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
                (Or.inl ⟨rfl, fun j hj => by simp at hj⟩)
              refine finish h0 bo oh rt (by
                  rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]
                  simp only [hown, hsf, h0, ↓reduceIte, hs.count, bind_ok, hr]; rfl)
                (fun a' h => by simp [bindOf] at h; subst h; exact haloc) (fun ra' rp' hrem => ?_) hm
              simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
              obtain ⟨rfl, rfl⟩ := hrem
              exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla; subst hla; exact hsfv⟩


/-! ## Close -/

theorem handle_closed (ups : List Up') (hd : Usize) (out : Slice U8) (j : Usize) :
    handlePort (ups ++ [.answer (some (.Closed hd), out)]) j =
      if hd = j then nullPort else handlePort ups j := by
  rw [handlePort_append]

/-- Every receive port is on a port other than zero. -/
theorem port_ne_zero {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n) {p : Udp.Host.ReceivePort} (hp : p ∈ q.host.ports) :
    p ≠ nullPort := by
  obtain ⟨i, s', -, -, h0, rfl⟩ := (hs.ports p).1 hp
  intro e
  have : s'.port.val = 0 := congrArg Udp.Host.ReceivePort.port e
  exact h0 (UScalar.eq_of_val_eq this)

/-- Closing what is no receive port changes nothing of the host. -/
theorem close_null {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n) :
    (Udp.Host.State.mk (q.host.ports.erase nullPort)
      (q.host.held.filter (fun h => h.port != nullPort))
      q.host.sent (q.host.bootstrap.filter (fun p => p != nullPort))) = q.host := by
  have h1 : q.host.ports.erase nullPort = q.host.ports :=
    List.erase_of_not_mem (fun h => port_ne_zero hs h rfl)
  have h2 : q.host.held.filter (fun h => h.port != nullPort) = q.host.held := by
    rw [List.filter_eq_self]
    intro h hm
    simpa using port_ne_zero hs (hs.heldPorts h hm)
  have h3 : q.host.bootstrap.filter (fun p => p != nullPort) = q.host.bootstrap := by
    rw [List.filter_eq_self]
    intro p hm
    obtain ⟨i, s', -, -, h0, -, -, rfl⟩ := (hs.boot.2.1 p).1 hm
    have : portOfSock s' ≠ nullPort := by
      intro e
      exact h0 (UScalar.eq_of_val_eq (congrArg Udp.Host.ReceivePort.port e))
    simpa using this
  rw [h1, h2, h3]

/-- A close is `rfc/udp`'s close of the receive port its handle names: the
port goes, and the datagrams held for it. -/
theorem close_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now (.Close hd)
        out = ok (x, s', out) ∧
      ∃ host', Udp.Host.Step (Message := Msg) q.host (.close (handlePort ups hd)) .closed host' ∧
        answerUp (x, out) (.result .closed) ∧
        Sim refM refP rowsI addrL BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hupj : ∀ j, j ≠ hd → handlePort (ups ++ [.answer (some (.Closed hd), out)]) j =
      handlePort ups j := fun j hj => by rw [handle_closed, ite_eq_right (Ne.symm hj)]
  have hupd : handlePort (ups ++ [.answer (some (.Closed hd), out)]) hd = nullPort := by
    rw [handle_closed, ite_eq_left rfl]
  rcases o with _ | s0
  · -- No row: nothing changes.
    have hback := hRows.2.2 s.rows hd back hrm
    have hnull : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Closed hd), s, by simp [Udp.call, hrm, hback], _, rfl, rfl, ?_⟩
    rw [hnull, close_null hs]
    exact sim_ups hs (fun j => by
      by_cases e : j = hd
      · subst e; rw [hupd, hnull]
      · exact hupj j e)
  · have hn : hd.val < n.val := by
      by_cases h : hd.val < n.val
      · exact h
      · rw [hRows.2.1 s.rows n hd hs.count (by omega)] at hro; simp at hro
    have hrows := hRows.1.2 s.rows hd s0 back hrm
    have h0 := hg hd s0 hn hro
    obtain ⟨es, met, pay, hv, hcap, hdg, hes0, hheld⟩ := h0.rx
    obtain ⟨hcl, hv'⟩ := clear_view refM mutM refP mutP hv
    set s1 : Socket M P :=
      { s0 with
        port := 0#u16
        address := none
        checked4 := SourceCheck.Unchecked
        checked6 := SourceCheck.Unchecked
        remote := none
        bootstrap := Bootstrap.Off
        rx := { s0.rx with start := 0#usize, len := 0#usize, tail := 0#usize, fragment := none } } with hs1
    have hclose : Socket.close refM mutM refP mutP s0 = ok s1 := by
      simp [Socket.close, hcl, s1]
    have hcall : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.Close hd) out = ok (some (.Closed hd), { s with rows := back (some s1) }, out) := by
      simp [Udp.call, hrm, hclose]
    have hrow' : ∀ j, rowsI.row (back (some s1)) j =
        if j = hd then ok (some s1) else rowsI.row s.rows j := (hrows s1).2
    -- The row is unbound after, its receive queue empty.
    have hrowd : ∀ q' : Udp.Host.Run,
        Row refM refP c q' (ups ++ [.answer (some (.Closed hd), out)]) hd s1 (g hd.val) := by
      intro q'
      refine ⟨by rw [hupd]; simp [s1], ⟨[], met, pay, hv', hcap, by simp, fun _ => rfl,
        fun h => absurd rfl h⟩, h0.tx⟩
    by_cases hp0 : s0.port = 0#u16
    · -- An unbound socket: the host does not change.
      have hnull : handlePort ups hd = nullPort := by rw [h0.handle]; simp [hp0]
      refine ⟨_, _, hcall, _, rfl, rfl, ?_⟩
      rw [hnull, close_null hs]
      refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows =
          back (some s1) from rfl, (hrows s1).1, hs.count],
        by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
          udpSlotCount_row_mut rowsI hRows hs.count hro hrm, hs.slots],
        fun p' => ?_, hs.nodup, ?_,
        hs.heldPorts, hs.errs, hs.sentBound,
        ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩, fun i hi => ?_,
        boot_close hs.boot hd s0 s1 hro hrow' rfl (fun j sj hj hsj hpj e he => by
          have := congrArg Udp.Host.ReceivePort.port he
          simp only [portOfSock, hp0] at this
          exact hpj (UScalar.eq_of_val_eq this)) (fun p' => ⟨fun hm => ⟨hm, fun he => by
            obtain ⟨j, sj, -, -, hpj, -, -, rfl⟩ := (hs.boot.2.1 _).1 hm
            have := congrArg Udp.Host.ReceivePort.port he
            simp only [portOfSock, hp0] at this
            exact hpj (UScalar.eq_of_val_eq this)⟩, fun h => h.1⟩), hs.bootstrapMode⟩
      · rw [hs.ports p']
        constructor
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          have e : j ≠ hd := by
            intro e
            subst e
            rw [hro, Result.ok.injEq, Option.some.injEq] at hsj
            subst hsj
            exact hpj hp0
          refine ⟨j, sj, hj, ?_, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow', ite_eq_right e]
          exact hsj
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right e] at hsj; exact ⟨j, sj, hj, hsj, hpj, rfl⟩
      · intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsi hsj
        by_cases ei : i = hd
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact absurd rfl hpi
        · by_cases ej : j = hd
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right ei] at hsi; rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact hrowd _
        · rw [ite_eq_right e] at hsj
          exact row_congr (hg j sj hj hsj) rfl (hupj j e)
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · rw [ite_eq_left e] at hsj; simp at hsj
        · rw [ite_eq_right e] at hsj
          obtain ⟨h1, h2⟩ := hgn j hj hsj
          exact ⟨h1, by rw [hupj j e]; exact h2⟩
      · rw [hupj i (fun e => by rw [e] at hi; omega)]
        exact hs.far i hi
    · -- A bound socket: its receive port goes, and what is held for it.
      set p := portOfSock s0 with hpdef
      have hpn : handlePort ups hd = p := by rw [h0.handle]; simp [hp0, hpdef]
      have hpin : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, hn, hro, hp0, rfl⟩
      have hother : ∀ j sj, j.val < n.val → rowsI.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
          j ≠ hd → portOfSock sj ≠ p := by
        intro j sj hj hsj hpj e he
        exact hs.apart j hd sj s0 hj hn hsj hro hpj hp0 e (by rw [he]; exact overlaps_refl p)
      refine ⟨_, _, hcall, _, rfl, rfl, ?_⟩
      rw [hpn]
      refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows =
          back (some s1) from rfl, (hrows s1).1, hs.count],
        by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
          udpSlotCount_row_mut rowsI hRows hs.count hro hrm, hs.slots],
        fun p' => ?_,
        hs.nodup.erase p, ?_, ?_, hs.errs, hs.sentBound,
        ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩,
        fun i hi => ?_,
        boot_close hs.boot hd s0 s1 hro hrow' rfl hother (fun p' => by
          show p' ∈ q.host.bootstrap.filter (fun q' => q' != p) ↔ _
          simp [List.mem_filter, hpdef]), hs.bootstrapMode⟩
      · show p' ∈ q.host.ports.erase p ↔ _
        rw [hs.nodup.mem_erase_iff, hs.ports p']
        constructor
        · rintro ⟨hne, j, sj, hj, hsj, hpj, rfl⟩
          have e : j ≠ hd := fun e => by
            subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
          refine ⟨j, sj, hj, ?_, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow', ite_eq_right e]
          exact hsj
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right e] at hsj
            exact ⟨hother j sj hj hsj hpj e, j, sj, hj, hsj, hpj, rfl⟩
      · intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsi hsj
        by_cases ei : i = hd
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact absurd rfl hpi
        · by_cases ej : j = hd
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right ei] at hsi; rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      · intro h hm
        rw [List.mem_filter] at hm
        obtain ⟨hm, hne⟩ := hm
        exact (List.mem_erase_of_ne (by simpa using hne)).2 (hs.heldPorts h hm)
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact hrowd _
        · rw [ite_eq_right e] at hsj
          have hr := hg j sj hj hsj
          refine ⟨by rw [hupj j e]; exact hr.handle, ?_, hr.tx⟩
          obtain ⟨es', met', pay', hv'', hcap', hdg', hes0', hheld'⟩ := hr.rx
          refine ⟨es', met', pay', hv'', hcap', hdg', hes0', fun hpj => ?_⟩
          show (q.host.held.filter (fun h => h.port != p)).filter
            (fun h => decide (h.port = portOfSock sj)) = _
          rw [← hheld' hpj, List.filter_filter]
          apply List.filter_congr
          intro h _
          have hne := hother j sj hj hsj hpj e
          by_cases ep : h.port = portOfSock sj
          · simp [ep, hne]
          · simp [ep]
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · rw [ite_eq_left e] at hsj; simp at hsj
        · rw [ite_eq_right e] at hsj
          obtain ⟨h1, h2⟩ := hgn j hj hsj
          exact ⟨h1, by rw [hupj j e]; exact h2⟩
      · rw [hupj i (fun e => by rw [e] at hi; omega)]
        exact hs.far i hi


/-! ## Receive -/

/-- Setting one socket's bootstrap permission keeps `Sim`, the reading's
state now with bootstrap ports `B'` that the new rows hold (`BootOk`). -/
theorem sim_set_boot {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) {at' : Usize} {s0 : Socket M P}
    {back : Option (Socket M P) → R} (hrow : rowsI.row s.rows at' = ok (some s0))
    (hrm : rowsI.row_mut s.rows at' = ok (some s0, back)) (b : Bootstrap)
    {B' : List Udp.Host.ReceivePort}
    (hB : BootOk rowsI BOOT c (back (some { s0 with bootstrap := b })) B' n)
    {ups' : List Up'} (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim refM refP rowsI addrL BOOT c ({ s with rows := back (some { s0 with bootstrap := b }) } :
      Udp X M P R AD) { q with host := { q.host with bootstrap := B' } } ups' n := by
  set s1 : Socket M P := { s0 with bootstrap := b } with hs1
  obtain ⟨hcnt, hrows⟩ := hRows.1.2 s.rows at' s0 back hrm s1
  have hpo : portOfSock s1 = portOfSock s0 := rfl
  have conv : ∀ k sk, rowsI.row (back (some s1)) k = ok (some sk) →
      ∃ sk0, rowsI.row s.rows k = ok (some sk0) ∧ portOfSock sk = portOfSock sk0 ∧
        sk.port = sk0.port := by
    intro k sk h
    rw [hrows] at h
    by_cases e : k = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨s0, hrow, hpo, rfl⟩
    · rw [ite_eq_right e] at h; exact ⟨sk, h, rfl, rfl⟩
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  refine ⟨hs.config, hs.ephemeral,
    by show rowsI.count (back (some s1)) = ok n; rw [hcnt, hs.count],
    by show Udp.Host.udpSlotCount rowsI (back (some s1)) = c.slotCount
       rw [udpSlotCount_row_mut rowsI hRows hs.count hrow hrm, hs.slots],
    fun p => ?_, hs.nodup, fun i j si sj hi hj hsi hsj hpi hpj hij => ?_, hs.heldPorts, hs.errs,
    hs.sentBound, ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩,
    fun i hi => by rw [hu]; exact hs.far i hi, hB, hs.bootstrapMode⟩
  · show p ∈ q.host.ports ↔ _
    rw [hs.ports p]
    constructor
    · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
      by_cases e : i = at'
      · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨i, s1, hi, by show rowsI.row (back (some s1)) i = _; rw [hrows]; simp, hpi, hpo.symm⟩
      · exact ⟨i, si, hi, by show rowsI.row (back (some s1)) i = _; rw [hrows, ite_eq_right e]; exact hsi,
          hpi, rfl⟩
    · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
      obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
      exact ⟨i, si0, hi, hsi0, by rw [← hpi']; exact hpi, hpoi⟩
  · show ¬ (portOfSock si).Overlaps (portOfSock sj)
    obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
    obtain ⟨sj0, hsj0, hpoj, hpj'⟩ := conv j sj hsj
    rw [hpoi, hpoj]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← hpi']; exact hpi) (by rw [← hpj']; exact hpj) hij
  · change rowsI.row (back (some s1)) j = ok (some sj) at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
      have hr0 := hg j s0 hj hrow
      exact ⟨by rw [hu]; exact hr0.handle, hr0.rx, hr0.tx⟩
    · rw [ite_eq_right e] at hsj
      exact row_congr (hg j sj hj hsj) rfl (hu j)
  · change rowsI.row (back (some s1)) j = ok none at hsj
    rw [hrows] at hsj
    by_cases e : j = at'
    · subst e; simp at hsj
    · rw [ite_eq_right e] at hsj
      obtain ⟨h1, h2⟩ := hgn j hj hsj
      exact ⟨h1, by rw [hu]; exact h2⟩

/-- `permit_bootstrap`'s loop over the other rows: refused `PortShared` when
another socket is bound to `port`, else the permission is set on the socket
at `at'`. -/
theorem permit_loop_spec {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : R) (at' : Usize) (port : U16) (count : Usize) (s0 : Socket M P)
    (back : Option (Socket M P) → R)
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t at' = ok (some s0, back)) :
    ∀ (k : Nat) (other : Usize), count.val - other.val = k →
      ∃ r t', Udp.permit_bootstrap_loop mem t at' port count other = ok (r, t') ∧
        ((r = .Err .PortShared ∧ t' = t) ∨
          (r = .Ok () ∧ t' = back (some { s0 with bootstrap := .Acquiring }) ∧
            ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ o,
              mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some o) →
              j ≠ at' → o.port ≠ port)) := by
  intro k
  induction k with
  | zero =>
    intro other hk
    have hlt : ¬ other < count := by scalar_tac
    refine ⟨.Ok (), back (some { s0 with bootstrap := .Acquiring }), ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · rw [Udp.permit_bootstrap_loop]; simp [hlt, hrm]
    · intro j hj hj'; omega
  | succ k ih =>
    intro other hk
    have hlt : other < count := by scalar_tac
    obtain ⟨o, -, ho, -⟩ := hlaw.1 t other
    obtain ⟨o1, ho1, ho1v⟩ : ∃ o1 : Usize, other + 1#usize = ok o1 ∧ o1.val = other.val + 1 := by
      have := Usize.add_spec (x := other) (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, t', hr, hm⟩ := ih o1 (by omega)
    have hnext : ∀ (hn : ∀ x, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t other = ok (some x) →
          other ≠ at' → x.port ≠ port),
        (r = .Err .PortShared ∧ t' = t) ∨
          (r = .Ok () ∧ t' = back (some { s0 with bootstrap := .Acquiring }) ∧
            ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ o,
              mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some o) →
              j ≠ at' → o.port ≠ port) := by
      intro hn
      rcases hm with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, fun j hj hj' x hx hne => ?_⟩
        by_cases e : j.val = other.val
        · have : j = other := UScalar.eq_of_val_eq e
          subst this; exact hn x hx hne
        · exact h3 j (by omega) hj' x hx hne
    rcases o with _ | x
    · refine ⟨r, t', ?_, hnext (fun x hx => by rw [ho] at hx; simp at hx)⟩
      rw [Udp.permit_bootstrap_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, ho1, hr]
    · by_cases hT : other ≠ at' ∧ x.port = port
      · refine ⟨.Err .PortShared, t, ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [Udp.permit_bootstrap_loop]
        simp [hlt, ho, hT.1, hT.2]
      · refine ⟨r, t', ?_, hnext (fun x' hx' hne => by
          rw [ho, Result.ok.injEq, Option.some.injEq] at hx'; subst hx'
          exact fun h => hT ⟨hne, h⟩)⟩
        rw [Udp.permit_bootstrap_loop]
        have hc : ¬ ((other != at') && (x.port == port)) = true := by
          intro h; apply hT; simpa using h
        simp only [hlt, ↓reduceIte, ho, bind_ok]
        rw [ite_eq_right (by simpa using hc)]
        simp only [ho1, bind_ok, hr]

/-- The application's call permitting a socket's bootstrap permission
(`ToUdp::PermitBootstrap`), handled as `rfc/udp`'s `permitBootstrap`:
permitted for a socket bound to a port, to every IPv4 address and to no
remote, that no other socket shares the port of, in a memory whose sockets
may hold it; refused otherwise. -/
theorem permit_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.PermitBootstrap hd) out = ok (x, s', out) ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
          (.bootstrap r) host' ∧
        answerUp (x, out) (.result (.bootstrap r)) ∧
        Sim refM refP rowsI addrL BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  have hu : ∀ o j, handlePort (ups ++ [.answer (some (.Bootstrap hd o), out)]) j = handlePort ups j :=
    fun o j => by simp only [handlePort_append]
  have hrefused : Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
      (.bootstrap .refused) q.host := by simp [Udp.Host.Step]
  have hqh : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  obtain ⟨hB, hBp, hBa⟩ := hs.boot
  have hrefuse : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s
      now (.PermitBootstrap hd) out = ok (some (.Bootstrap hd .Refused), s, out) →
      ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
          (.PermitBootstrap hd) out = ok (x, s', out) ∧
        ∃ r host', Udp.Host.Step (Message := Msg) q.host (.permitBootstrap (handlePort ups hd))
            (.bootstrap r) host' ∧
          answerUp (x, out) (.result (.bootstrap r)) ∧
          Sim refM refP rowsI addrL BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n :=
    fun hc => ⟨_, s, hc, .refused, q.host, hrefused, rfl, by rw [hqh]; exact sim_ups hs (hu .Refused)⟩
  have acquiring : BootstrapMode.acquiring
      (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s.bootstrap =
        ok (acquiringOf c.boot) := by
    rw [hB]
    exact bootstrap_acquiring_spec c.boot refM mutM refP mutP rowsI addrL s.bootstrap hs.bootstrapMode
  cases hcb : c.boot with
  | Off =>
    simp only [hB, hcb, acquiringOf] at acquiring
    apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hB, hcb]
  | Acquiring =>
  rw [hcb, acquiringOf] at acquiring
  have hB' := hB
  rw [hcb] at hB'
  subst hB'
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  rcases o with _ | s0
  · apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hro]
  by_cases hp0 : s0.port = 0#u16
  · apply hrefuse
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hro, hp0]
  by_cases har : (core.option.Option.is_some s0.address || core.option.Option.is_some s0.remote) = true
  · apply hrefuse
    have har2 : s0.address.isSome = true ∨ s0.remote.isSome = true := by
      simpa [core.option.Option.is_some] using har
    unfold Udp.call; simp [Udp.permit_bootstrap, acquiring, hro, hp0, har2]
  have hna : s0.address = none := by
    cases h : s0.address
    · rfl
    · simp [h, core.option.Option.is_some] at har
  have hnr : s0.remote = none := by
    cases h : s0.remote
    · rfl
    · simp [h, core.option.Option.is_some] at har
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.2.1 s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨r, t', hloop, hm⟩ := permit_loop_spec (⟨ok .Acquiring, refM, mutM, refP, mutP, rowsI, addrL⟩ :
    memory.Memory X M P R AD) hRows.1 s.rows hd s0.port n s0 back hrm n.val 0#usize (by simp)
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hother⟩
  · apply hrefuse
    unfold Udp.call
    simp only [Udp.permit_bootstrap, acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
    simp [hna, hnr, hs.count, hloop]
  · have hcall0 : Udp.call (⟨ok .Acquiring, refM, mutM, refP, mutP, rowsI, addrL⟩ :
        memory.Memory X M P R AD) s now (.PermitBootstrap hd) out =
        ok (some (.Bootstrap hd .Permitted),
          { s with rows := back (some { s0 with bootstrap := .Acquiring }) }, out) := by
      unfold Udp.call
      simp only [Udp.permit_bootstrap, acquiring, bind_ok, Bool.false_eq_true, ↓reduceIte, hro, hp0]
      simp [hna, hnr, hs.count, hloop]
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    have hhd : handlePort ups hd = portOfSock s0 := by
      rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    set p := portOfSock s0 with hpdef
    have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, hn, hro, hp0, rfl⟩
    have hpv : ∀ x : Socket M P, (portOfSock x).port = p.port → x.port = s0.port := fun x h =>
      UScalar.eq_of_val_eq h
    have hbind : Udp.Host.BootstrapBinding q.host.ports p := by
      refine ⟨fun h => hp0 (UScalar.eq_of_val_eq (by simpa [hpdef, portOfSock] using h)),
        Or.inl (by simp [hpdef, portOfSock, hna]), by simp [hpdef, portOfSock, hnr, remoteOf], ?_⟩
      intro q' hq' hne
      obtain ⟨j, sj, hj, hsj, hsj0, rfl⟩ := (hs.ports q').1 hq'
      intro hpe
      by_cases e : j = hd
      · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
      · exact hother j (by simp) hj sj hsj e (hpv sj hpe)
    set s1 : Socket M P := { s0 with bootstrap := .Acquiring } with hs1
    obtain ⟨-, hrows⟩ := hRows.1.2 s.rows hd s0 back hrm s1
    set B' := p :: q.host.bootstrap.filter (fun x => x != p) with hB'
    have hboot : BootOk rowsI (ok .Acquiring) c (back (some s1)) B' n := by
      refine ⟨hB, fun p' => ?_, fun i si hi hsi hb => ?_⟩
      · rw [hB', List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq, hBp p']
        constructor
        · rintro (rfl | ⟨⟨j, sj, hj, hsj, hsj0, hsjb, -, rfl⟩, hne⟩)
          · exact ⟨hd, s1, hn, by rw [hrows]; simp, hp0, rfl, hcb, rfl⟩
          · have e : j ≠ hd := fun e => by
              subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
            exact ⟨j, sj, hj, by rw [hrows, ite_eq_right e]; exact hsj, hsj0, hsjb, hcb, rfl⟩
        · rintro ⟨j, sj, hj, hsj, hsj0, hsjb, -, rfl⟩
          rw [hrows] at hsj
          by_cases e : j = hd
          · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            exact Or.inl rfl
          · rw [ite_eq_right e] at hsj
            refine Or.inr ⟨⟨j, sj, hj, hsj, hsj0, hsjb, hcb, rfl⟩, fun hpe => ?_⟩
            exact hother j (by simp) hj sj hsj e (hpv sj (by rw [hpe]))
      · rw [hrows] at hsi
        by_cases e : i = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨hp0, hna, hnr⟩
        · rw [ite_eq_right e] at hsi
          exact hBa i si hi hsi hb
    refine ⟨_, _, hcall0, .permitted, { q.host with bootstrap := B' },
      ⟨by rw [hhd]; exact hpmem, by rw [hhd]; exact hbind, by rw [hhd]⟩, rfl, ?_⟩
    exact sim_set_boot hRows hs hro hrm .Acquiring hboot (hu .Permitted)

/-- The application's call ending a socket's bootstrap permission
(`ToUdp::EndBootstrap`), handled as `rfc/udp`'s `endBootstrap`. -/
theorem end_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) (hd : Usize)
    (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.EndBootstrap hd) out = ok (x, s', out) ∧
      ∃ host', Udp.Host.Step (Message := Msg) q.host (.endBootstrap (handlePort ups hd))
          (.bootstrap .ended) host' ∧
        answerUp (x, out) (.result (.bootstrap .ended)) ∧
        Sim refM refP rowsI addrL BOOT c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  have hu : ∀ j, handlePort (ups ++ [.answer (some (.Bootstrap hd .Ended), out)]) j = handlePort ups j :=
    fun j => by simp only [handlePort_append]
  have hnull : ∀ x ∈ q.host.bootstrap, x ≠ nullPort := by
    intro x hx he
    obtain ⟨i, si, -, -, hsi0, -, -, rfl⟩ := (hs.boot.2.1 x).1 hx
    apply hsi0
    exact UScalar.eq_of_val_eq (by simpa [nullPort, portOfSock] using congrArg (·.port) he)
  have hfilt0 : q.host.bootstrap.filter (fun x => x != nullPort) = q.host.bootstrap :=
    List.filter_eq_self.2 (fun x hx => by simpa using hnull x hx)
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  rcases o with _ | s0
  · have hback := hRows.2.2 s.rows hd back hrm
    have hh : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Bootstrap hd .Ended), s, ?_, q.host, ?_, rfl, sim_ups hs hu⟩
    swap
    · rw [hh]
      show q.host = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    unfold Udp.call; simp [Udp.end_bootstrap, hrm, hback]
  have hn : hd.val < n.val := by
    by_contra h
    have := hRows.2.1 s.rows n hd hs.count (by omega)
    rw [hro, Result.ok.injEq] at this; cases this
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  set s1 : Socket M P := { s0 with bootstrap := .Off } with hs1
  obtain ⟨-, hrows⟩ := hRows.1.2 s.rows hd s0 back hrm s1
  have hcall : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
      (.EndBootstrap hd) out = ok (some (.Bootstrap hd .Ended), { s with rows := back (some s1) }, out) := by
    unfold Udp.call; simp [Udp.end_bootstrap, hrm, hs1]
  by_cases hp0 : s0.port = 0#u16
  · have hh : handlePort ups hd = nullPort := by rw [(hg hd s0 hn hro).handle, ite_eq_left hp0]
    have hb0 : s0.bootstrap = .Off := by
      cases hb : s0.bootstrap with
      | Off => rfl
      | Acquiring => exact absurd hp0 (hs.boot.2.2 hd s0 hn hro hb).1
    have hboot : BootOk rowsI BOOT c (back (some s1)) q.host.bootstrap n :=
      boot_replace hs.boot rfl hd s0 s1 hro hrows rfl (by rw [hb0]) rfl rfl
    refine ⟨_, _, hcall, { q.host with bootstrap := q.host.bootstrap }, ?_, rfl, ?_⟩
    · rw [hh]
      show _ = { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != nullPort) }
      rw [hfilt0]
    exact sim_set_boot hRows hs hro hrm .Off hboot hu
  · have hh : handlePort ups hd = portOfSock s0 := by rw [(hg hd s0 hn hro).handle, ite_eq_right hp0]
    have hother : ∀ j sj, j.val < n.val → rowsI.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
        j ≠ hd → portOfSock sj ≠ portOfSock s0 := fun j sj hj hsj hsj0 e he =>
      hs.apart j hd sj s0 hj hn hsj hro hsj0 hp0 e (by rw [he]; exact overlaps_refl _)
    have hboot : BootOk rowsI BOOT c (back (some s1))
        (q.host.bootstrap.filter (fun x => x != portOfSock s0)) n :=
      boot_close hs.boot hd s0 s1 hro hrows rfl hother
        (fun p => by rw [List.mem_filter, bne_iff_ne])
    refine ⟨_, _, hcall, { q.host with bootstrap := q.host.bootstrap.filter (fun x => x != portOfSock s0) },
      by rw [hh]; rfl, rfl, ?_⟩
    exact sim_set_boot hRows hs hro hrm .Off hboot hu

theorem front_none {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) {q : Queue M P} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q [] met pay) : Queue.front refM mutM refP mutP q = ok none := by
  have h0 : q.len = 0#usize := UScalar.eq_of_val_eq (by rw [v.len]; rfl)
  unfold Queue.front
  simp [h0]

/-- The data then the options, copied to the front of a buffer at least as
long, read back. -/
theorem copy_out (A X Y : List U8) (h : X.length + Y.length ≤ A.length) :
    ((A.setSlice! 0 X).setSlice! X.length Y).take X.length = X ∧
      (((A.setSlice! 0 X).setSlice! X.length Y).drop X.length).take Y.length = Y := by
  have e := setSlice_append A X Y 0 (by omega)
  simp only [Nat.zero_add] at e
  rw [e, setSlice_eq A (X ++ Y) 0 (by simp; omega)]
  simp

/-- The first datagram held for `p`, taken out of the held list: what is
before it holds none for `p`. -/
theorem filter_head {α : Type} (P : α → Bool) :
    ∀ (l : List α) (h : α) (rest : List α), l.filter P = h :: rest →
      ∃ pre post, l = pre ++ h :: post ∧ (∀ x ∈ pre, P x = false) ∧ P h = true ∧
        post.filter P = rest
  | [], _, _, e => by simp at e
  | x :: xs, h, rest, e => by
    by_cases hx : P x = true
    · rw [List.filter_cons_of_pos hx, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact ⟨[], xs, rfl, by simp, hx, e⟩
    · rw [List.filter_cons_of_neg hx] at e
      obtain ⟨pre, post, rfl, hpre, hh, hpost⟩ := filter_head P xs h rest e
      refine ⟨x :: pre, post, rfl, ?_, hh, hpost⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simpa using hx
      · exact hpre y hy

/-- A receive operation on a socket whose oldest datagram fits the buffer:
the datagram's record and its data then options copied out, and the queue
without it. -/
theorem receive_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P) (hd : Usize) (out : Slice U8)
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP s.rx (m :: rest) met pay)
    (hdg : ∃ sp ch k, m.entry = .Datagram sp ch k ∧ k.val ≤ m.len.val)
    (hout : m.len.val ≤ out.length) :
    ∃ hl q' out2, Socket.receive refM mutM refP mutP s hd out =
        ok (some (.Received hd (some hl)), { s with rx := q' }, out2) ∧
      View refM refP q' rest met pay ∧ heldOf hl out2.val = heldOfEntry s pay.val m := by
  obtain ⟨sp, ch, k, hent, hk⟩ := hdg
  have hfront := front_view refM mutM refP mutP v
  obtain ⟨run, hrun, hrunv⟩ := front_run_view refM mutM refP mutP v
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP v
  have hb : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds v.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hrl : run.length = m.len.val := by
    show run.val.length = _
    rw [hrunv, octetsOf, List.length_take, List.length_drop]
    simp only [Slice.length] at hb
    omega
  have hopt : Meta.options m = ok k := by simp [Meta.options, hent]
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (Usize.sub_spec (x := m.len) (y := k) hk)
  -- The record the answer carries.
  set hl : fictionet_interface_datagrams_with_ports.Held Usize :=
    { port := { address := s.address, port := s.port, remote := s.remote },
      datagram :=
        { src_port := (if m.port = 0#u16 then none else some m.port),
          dst_port := s.port, data := i, addrs := { src := m.remote, dst := m.local },
          checksummed := (match ch with | .Checked => true | .Absent => false),
          specific_destination := sp },
      options := k, tos := none } with hhl
  have hcopied : Socket.copied refM mutM refP mutP s hd m =
      ok (.Received hd (some hl)) := by
    unfold Socket.copied
    rcases ch <;> by_cases hp : m.port = 0#u16 <;>
      simp [Socket.receive_port, hent, hi, hp, hhl]
  -- The two copies.
  have hdl : i.val ≤ out.length := by rw [hiv]; omega
  obtain ⟨⟨s0, back0⟩, hs0, hs0v, hs0l, hback0⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := i } : core.ops.range.RangeTo Usize) out hdl)
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ({ start := k } : core.ops.range.RangeFrom Usize) run (by show k.val ≤ run.length; omega))
  obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s0 s1 (by rw [hs0l, hs1l, hrl, hiv]))
  have hout1 : (back0 s2).length = out.length := by
    show (back0 s2).val.length = out.val.length
    rw [hback0]; simp
  obtain ⟨⟨s3, back1⟩, hs3, hs3v, hs3l, hback1⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := i, «end» := Slice.len run } : core.ops.range.Range Usize) (back0 s2)
      (by show i.val ≤ (Slice.len run).val; rw [slice_len_val]; omega)
      (by show (Slice.len run).val ≤ _; rw [slice_len_val, hout1]; omega))
  obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := k } : core.ops.range.RangeTo Usize) run (by show k.val ≤ run.length; omega))
  obtain ⟨s5, hs5, hs5e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s3 s4 (by
      rw [hs3l, hs4l]; show (Slice.len run).val - i.val = k.val; rw [slice_len_val, hrl, hiv]; omega))
  have hnf : ¬ (m.len > Slice.len out) := by
    simp only [gt_iff_lt, not_lt]; show m.len.val ≤ (Slice.len out).val; rw [slice_len_val]; exact hout
  have hno : ¬ (k > Slice.len run) := by
    simp only [gt_iff_lt, not_lt]; show k.val ≤ (Slice.len run).val; rw [slice_len_val]; omega
  refine ⟨hl, q', back1 s5, ?_, hv', ?_⟩
  · unfold Socket.receive
    rw [hfront]
    simp only [bind_ok, hnf, ↓reduceIte, hcopied, hrun, hopt, hno]
    have hsub : Slice.len run - k = ok i := by
      rw [show Slice.len run = m.len from UScalar.eq_of_val_eq (by rw [slice_len_val, hrl])]
      exact hi
    simp [hsub, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs0,
      Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1, hs2,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs3,
      Slice.index_SliceIndexRangeToUsizeSliceInst, hs4, hs5, hpop]
  · -- The record read with the buffer is the held datagram.
    have hX : (run.val.drop k.val).length = i.val := by
      rw [List.length_drop, hiv]; show run.length - k.val = _; omega
    have hY : (run.val.take k.val).length = k.val := by
      rw [List.length_take]; show min k.val run.length = k.val; omega
    have hval : (back1 s5).val =
        ((out.val.setSlice! 0 (run.val.drop k.val)).setSlice! (run.val.drop k.val).length
          (run.val.take k.val)) := by
      rw [hback1, Slice.setSlice!_val, hs5e, hs4v, hX]
      have hb0 : (back0 s2).val = out.val.setSlice! 0 (run.val.drop k.val) := by
        rw [hback0, hs2e, hs1v]
      rw [hb0]
      simp [List.slice]
    obtain ⟨c1, c2⟩ := copy_out out.val (run.val.drop k.val) (run.val.take k.val) (by
      rw [hX, hY]; show _ ≤ out.val.length; simp only [Slice.length] at hout; omega)
    rw [hX] at hval c1 c2
    rw [hY] at c2
    simp only [heldOf, heldOfEntry, hhl, optLen, hent, portOfRec, portOfSock]
    rw [hval, c1, c2, hrunv]
    congr 1
    congr 1
    · by_cases hp : m.port = 0#u16
      · simp [hp]
      · have : m.port.val ≠ 0 := fun e => hp (UScalar.eq_of_val_eq e)
        simp [hp, this]
    · rcases ch <;> simp

/-- Any receive operation (`admits := True`) is `rfc/udp`'s receive rule
(returning `received none` when empty, `received (some h)` when the buffer
fits, or `receiveTooSmall needed` when `out` is too short) and keeps `Sim`. -/
theorem receive_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x s' out', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.Receive hd) out = ok (x, s', out') ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host
          (.receive (handlePort ups hd) (some out.length)) r host' ∧
        answerUp (x, out') (.result r) ∧
        Sim refM refP rowsI addrL BOOT c s' { q with host := host' } (ups ++ [.answer (x, out')]) n := by
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hup : ∀ x out' j,
      handlePort (ups ++ [.answer (some (.Received hd x), out')]) j = handlePort ups j :=
    fun _ _ j => by rw [handlePort_append]
  have hupTS : ∀ needed out' j,
      handlePort (ups ++ [.answer (some (.ReceiveTooSmall hd needed), out')]) j = handlePort ups j :=
    fun _ _ j => by rw [handlePort_append]
  rcases o with _ | s0
  · have hback := hRows.2.2 s.rows hd back hrm
    have hnull : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Received hd none), s, out, by simp [Udp.call, hrm, hback], .received none, q.host,
      ⟨q.host.held, ⟨fun h hm => by rw [hnull]; exact port_ne_zero hs (hs.heldPorts h hm), rfl⟩,
        rfl⟩, rfl, sim_ups hs (hup none out)⟩
  · have hn : hd.val < n.val := by
      by_cases h : hd.val < n.val
      · exact h
      · rw [hRows.2.1 s.rows n hd hs.count (by omega)] at hro; simp at hro
    have h0 := hg hd s0 hn hro
    obtain ⟨es, met, pay, hv, hcap, hdg, hes0, hheld⟩ := h0.rx
    cases es with
    | nil =>
      have hf := front_none refM mutM refP mutP hv
      have hrec : Socket.receive refM mutM refP mutP s0 hd out =
          ok (some (.Received hd none), s0, out) := by
        unfold Socket.receive; simp [hf]
      have hcall : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
          (.Receive hd) out = ok (some (.Received hd none), { s with rows := back (some s0) }, out) := by
        simp [Udp.call, hrm, hrec]
      obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows hd s0 back hrm s0
      have hsame : ∀ j, rowsI.row (back (some s0)) j = rowsI.row s.rows j := by
        intro j; rw [hrow']; by_cases e : j = hd <;> simp [e, hro]
      have hnone : ∀ h ∈ q.host.held, h.port ≠ handlePort ups hd := by
        intro h hm
        rw [h0.handle]
        by_cases hp0 : s0.port = 0#u16
        · simp [hp0]; exact port_ne_zero hs (hs.heldPorts h hm)
        · simp only [hp0, ↓reduceIte]
          have hf0 := hheld hp0
          simp only [List.map_nil, List.filter_eq_nil_iff] at hf0
          intro ep; exact absurd (decide_eq_true ep) (hf0 h hm)
      refine ⟨_, _, _, hcall, .received none, q.host, ⟨q.host.held, ⟨hnone, rfl⟩, rfl⟩, rfl, ?_⟩
      refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some s0) } : Udp X M P R AD).rows =
          back (some s0) from rfl, hcnt, hs.count],
        by rw [show ({ s with rows := back (some s0) } : Udp X M P R AD).rows = back (some s0) from rfl,
          udpSlotCount_row_mut rowsI hRows hs.count hro hrm, hs.slots],
        fun p => by rw [hs.ports p]; simp [hsame], hs.nodup, fun i j si sj hi hj hsi hsj => by
          rw [hsame] at hsi hsj; exact hs.apart i j si sj hi hj hsi hsj, hs.heldPorts,
        hs.errs, hs.sentBound,
        ⟨g, fun j sj hj hsj => by rw [hsame] at hsj; exact row_congr (hg j sj hj hsj) rfl (hup _ _ j),
          fun j hj hsj => by rw [hsame] at hsj; rw [hup]; exact hgn j hj hsj, hperm⟩,
        fun i hi => by rw [hup]; exact hs.far i hi, boot_same hs.boot rfl hsame, hs.bootstrapMode⟩
    | cons m rest =>
      have hp0 : s0.port ≠ 0#u16 := fun e => by have := hes0 e; cases this
      have hfr := front_view refM mutM refP mutP hv
      have hpn : handlePort ups hd = portOfSock s0 := by rw [h0.handle]; simp [hp0]
      have hfil := hheld hp0
      rw [List.map_cons] at hfil
      obtain ⟨pre, post, hheldSplit, hpre, hhead, hpost⟩ :=
        filter_head (fun h => decide (h.port = portOfSock s0)) q.host.held
          (heldOfEntry s0 pay.val m) (rest.map (heldOfEntry s0 pay.val)) hfil
      have hheadp : (heldOfEntry s0 pay.val m).port = handlePort ups hd := by
        rw [hpn]; exact of_decide_eq_true hhead
      by_cases hmfit : m.len.val ≤ out.length
      · obtain ⟨hl, q', out2, hrec, hv', hheldEq⟩ :=
          receive_spec refM mutM refP mutP s0 hd out hv (hdg m List.mem_cons_self) hmfit
        have hcall : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
            (.Receive hd) out =
            ok (some (.Received hd (some hl)), { s with rows := back (some { s0 with rx := q' }) },
              out2) := by
          simp [Udp.call, hrm, hrec]
        set s1 : Socket M P := { s0 with rx := q' } with hs1def
        obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows hd s0 back hrm s1
        have hother : ∀ j sj, j.val < n.val → rowsI.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
            j ≠ hd → portOfSock sj ≠ portOfSock s0 := by
          intro j sj hj hsj hpj e he
          exact hs.apart j hd sj s0 hj hn hsj hro hpj hp0 e (by rw [he]; exact overlaps_refl _)
        refine ⟨_, _, _, hcall, .received (some (heldOf hl out2.val)), { q.host with held := pre ++ post },
          ⟨pre ++ post, ⟨pre, post, by rw [hheldEq]; exact hheldSplit, by rw [hheldEq]; exact hheadp,
            rfl⟩, rfl⟩, rfl, ?_⟩
        refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows =
            back (some s1) from rfl, hcnt, hs.count],
          by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
            udpSlotCount_row_mut rowsI hRows hs.count hro hrm, hs.slots],
          ?_, hs.nodup, ?_, ?_, hs.errs,
          hs.sentBound, ?_, ?_,
          boot_replace hs.boot rfl hd s0 s1 hro hrow' rfl rfl rfl rfl, hs.bootstrapMode⟩
        · intro p
          rw [hs.ports p]
          constructor
          · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
            by_cases e : j = hd
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              exact ⟨j, s1, hn, by rw [hrow']; simp, hp0, rfl⟩
            · exact ⟨j, sj, hj, by rw [hrow', ite_eq_right e]; exact hsj, hpj, rfl⟩
          · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
            rw [hrow'] at hsj
            by_cases e : j = hd
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              exact ⟨j, s0, hn, hro, hp0, rfl⟩
            · rw [ite_eq_right e] at hsj
              exact ⟨j, sj, hj, hsj, hpj, rfl⟩
        · intro i j si sj hi hj hsi hsj hpi hpj hij
          rw [hrow'] at hsi hsj
          by_cases ei : i = hd
          · subst ei; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
            rw [ite_eq_right (Ne.symm hij)] at hsj
            exact hs.apart i j s0 sj hi hj hro hsj hp0 hpj hij
          · rw [ite_eq_right ei] at hsi
            by_cases ej : j = hd
            · subst ej; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              exact hs.apart i j si s0 hi hj hsi hro hpi hp0 hij
            · rw [ite_eq_right ej] at hsj
              exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
        · intro h hm
          apply hs.heldPorts h
          rw [hheldSplit]
          rcases List.mem_append.1 hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        · refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
          · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
              hrow'] at hsj
            by_cases e : j = hd
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              refine ⟨by rw [hup]; exact h0.handle, ⟨rest, met, pay, hv', hcap,
                fun m' hm' => hdg m' (List.mem_cons_of_mem _ hm'), fun h => absurd h hp0, fun _ => ?_⟩,
                h0.tx⟩
              show (pre ++ post).filter (fun h => decide (h.port = portOfSock s0)) =
                rest.map (heldOfEntry s0 pay.val)
              rw [List.filter_append, List.filter_eq_nil_iff.2 (fun x hx => by
                simp [hpre x hx]), List.nil_append, hpost]
            · rw [ite_eq_right e] at hsj
              have hr := hg j sj hj hsj
              refine ⟨by rw [hup]; exact hr.handle, ?_, hr.tx⟩
              obtain ⟨es', met', pay', hv'', hcap', hdg', hes0', hheld'⟩ := hr.rx
              refine ⟨es', met', pay', hv'', hcap', hdg', hes0', fun hpj => ?_⟩
              show (pre ++ post).filter (fun h => decide (h.port = portOfSock sj)) = _
              have h1 := hheld' hpj
              rw [hheldSplit, List.filter_append, List.filter_cons_of_neg (by
                have hne := hother j sj hj hsj hpj e
                show ¬ (decide ((heldOfEntry s0 pay.val m).port = portOfSock sj) = true)
                simp [heldOfEntry, Ne.symm hne]), ← List.filter_append] at h1
              exact h1
          · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
              hrow'] at hsj
            by_cases e : j = hd
            · rw [ite_eq_left e] at hsj; simp at hsj
            · rw [ite_eq_right e] at hsj
              obtain ⟨h1, h2⟩ := hgn j hj hsj
              exact ⟨h1, by rw [hup]; exact h2⟩
        · intro i hi
          rw [hup]; exact hs.far i hi
      · -- Buffer too small: `Socket.receive` returns `ReceiveTooSmall hd m.len` without mutating queues.
        have hnotle : ¬ m.len.val ≤ out.val.length := by show ¬ m.len.val ≤ out.length; omega
        have hrec : Socket.receive refM mutM refP mutP s0 hd out =
            ok (some (.ReceiveTooSmall hd m.len), s0, out) := by
          unfold Socket.receive; simp [hfr, hnotle]
        have hcall : Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
            (.Receive hd) out = ok (some (.ReceiveTooSmall hd m.len), { s with rows := back (some s0) }, out) := by
          simp [Udp.call, hrm, hrec]
        obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows hd s0 back hrm s0
        have hsame : ∀ j, rowsI.row (back (some s0)) j = rowsI.row s.rows j := by
          intro j; rw [hrow']; by_cases e : j = hd <;> simp [e, hro]
        obtain ⟨sp, ch, k, hent, hkle⟩ := hdg m List.mem_cons_self
        have hb : m.offset.val + m.len.val ≤ pay.length :=
          UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
        have hoctlen : (octetsOf pay.val m).length = m.len.val := by
          simp only [octetsOf, List.length_take, List.length_drop]
          have : m.offset.val + m.len.val ≤ pay.val.length := hb; omega
        have hneed : m.len.val = (heldOfEntry s0 pay.val m).datagram.data.length +
            (heldOfEntry s0 pay.val m).options.length := by
          simp only [heldOfEntry, optLen, hent, octs_length, List.length_take, List.length_drop, hoctlen]
          omega
        refine ⟨_, _, _, hcall, .receiveTooSmall m.len.val, q.host,
          ⟨⟨heldOfEntry s0 pay.val m, by rw [hheldSplit]; simp, hheadp, hneed, by omega⟩, rfl⟩, rfl, ?_⟩
        refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some s0) } : Udp X M P R AD).rows =
            back (some s0) from rfl, hcnt, hs.count],
          by rw [show ({ s with rows := back (some s0) } : Udp X M P R AD).rows = back (some s0) from rfl,
            udpSlotCount_row_mut rowsI hRows hs.count hro hrm, hs.slots],
          fun p => by rw [hs.ports p]; simp [hsame], hs.nodup, fun i j si sj hi hj hsi hsj => by
            rw [hsame] at hsi hsj; exact hs.apart i j si sj hi hj hsi hsj, hs.heldPorts,
          hs.errs, hs.sentBound,
          ⟨g, fun j sj hj hsj => by rw [hsame] at hsj; exact row_congr (hg j sj hj hsj) rfl (hupTS _ _ j),
            fun j hj hsj => by rw [hsame] at hsj; rw [hupTS]; exact hgn j hj hsj, hperm⟩,
          fun i hi => by rw [hupTS]; exact hs.far i hi, boot_same hs.boot rfl hsame, hs.bootstrapMode⟩


/-! ## Query -/

/-- Any IP/transport query (`GET_SRCADDR`, `GET_MAXSIZES`, `ADVISE_DELIVPROB`)
is `rfc/udp`'s query rule and keeps `Sim`. -/
theorem query_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64)
    (qy : fictionet_interface_datagrams.Query fictionet_core.addresses.Address) (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.Query qy) out = ok (x, s', out) ∧
      ∃ r, Udp.Host.Step (Message := Msg) q.host (.query (hostViewOf c) (queryOf qy))
          (.reply r) q.host ∧
        answerUp (x, out) (.result (.reply r)) ∧
        Sim refM refP rowsI addrL BOOT c s' q (ups ++ [.answer (x, out)]) n := by
  obtain ⟨hs4, hs6, hz4, hz6, hsA, hsU⟩ := hs.config
  cases qy with
  | Advise p l r t =>
    refine ⟨some (.Reply (.Advise p l r t)), s, by simp [Udp.call, Udp.query],
      .advise p (toAddress l) (toAddress r) ⟨t.bv⟩,
      ⟨by simp [Udp.Host.QueryAllowed, queryOf], rfl⟩,
      rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
  | SrcAddr remote tos =>
    cases remote with
    | V4 a =>
      obtain ⟨g, hg, -⟩ := group4_spec c.s4
      by_cases h0 : c.s4 = 0#u32
      · refine ⟨some (.Reply (.SrcAddr none)), s,
          by unfold Udp.call Udp.query; rw [hs4, hg]; simp [h0],
          .srcAddr none, ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
      · have hg0 := hcfg.2.1 h0
        refine ⟨some (.Reply (.SrcAddr (some (.V4 (core.num.U32.to_be_bytes c.s4))))), s,
          by simp [Udp.call, Udp.query, fictionet_core.addresses.Address.v4, lift, hs4, h0, hg0],
          .srcAddr (some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))),
          ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
    | V6 a =>
      obtain ⟨g, hg, -⟩ := group6_spec c.s6
      by_cases h0 : c.s6 = 0#u128
      · refine ⟨some (.Reply (.SrcAddr none)), s,
          by unfold Udp.call Udp.query; rw [hs6, hg]; simp [h0],
          .srcAddr none, ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
      · have hg0 := hcfg.2.2.1 h0
        refine ⟨some (.Reply (.SrcAddr (some (.V6 (core.num.U128.to_be_bytes c.s6))))), s,
          by simp [Udp.call, Udp.query, fictionet_core.addresses.Address.v6, lift, hs6, h0, hg0],
          .srcAddr (some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))),
          ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
  | MaxSizes l remote tos =>
    cases remote with
    | V4 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH4_MAX s.size4_max)), s, by simp [Udp.call, Udp.query],
        .maxSizes 65515 s.size4_max.val,
        ⟨by simp [Udp.Host.QueryAllowed, Udp.Host.lengthLimit, hostViewOf, queryOf,
          toAddress, Udp.Host.Address.isV4, hz4], rfl⟩,
        by simp [answerUp, replyOf, UdpLayerSend.length4_val],
        sim_ups hs (fun j => by rw [handlePort_append])⟩
    | V6 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH6_MAX s.size6_max)), s, by simp [Udp.call, Udp.query],
        .maxSizes 65535 s.size6_max.val,
        ⟨by simp [Udp.Host.QueryAllowed, Udp.Host.lengthLimit, hostViewOf, queryOf,
          toAddress, Udp.Host.Address.isV4, hz6], rfl⟩,
        by simp [answerUp, replyOf, UdpLayerSend.length6_val],
        sim_ups hs (fun j => by rw [handlePort_append])⟩


/-! ## Send (queued at the call) -/

theorem perm_flatMap_set {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (hk : k < n) :
    ((List.range n).flatMap (fun i => if i = k then g i ++ [x] else g i)).Perm
      ((List.range n).flatMap g ++ [x]) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    by_cases e : k = m
    · subst e
      have hpre : (List.range k).flatMap (fun i => if i = k then g i ++ [x] else g i) =
          (List.range k).flatMap g := by
        apply List.flatMap_congr
        intro i hi
        rw [List.mem_range] at hi
        simp [show i ≠ k by omega]
      rw [hpre]
      simp [List.append_assoc]
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => e h.symm
      simp only [hne, ↓reduceIte]
      have h1 := (ih hlt).append_right (g m)
      have h2 : List.Perm (((List.range m).flatMap g ++ [x]) ++ g m)
          (((List.range m).flatMap g ++ g m) ++ [x]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm)
      exact h1.trans h2

/-- `queue_anywhere_loop` pushes the send onto the first row with room and returns `true`,
or returns `false` leaving every row unchanged when every populated row's send
queue either already holds an entry or has payload buffer shorter than `data`. -/
theorem queue_anywhere_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    (dst loc : fictionet_core.addresses.Address) (dport : U16) (e : Entry)
    (data : Slice U8) (n : Usize) :
    ∀ (k : Nat) (at' : Usize) (t : R), n.val - at'.val = k → at'.val ≤ n.val →
      rowsI.count t = ok n →
      (∀ i s, at'.val ≤ i.val → i.val < n.val → rowsI.row t i = ok (some s) →
        ∃ es met pay, View refM refP s.tx es met pay ∧ pay.length + data.length ≤ Usize.max) →
      ∃ t' b, Udp.queue_anywhere_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          t loc dst dport e data n at' = ok (b, t') ∧
        rowsI.count t' = ok n ∧
        match b with
        | true =>
          ∃ j s0 q', at'.val ≤ j.val ∧ j.val < n.val ∧
            rowsI.row t j = ok (some s0) ∧
            Queue.push refM mutM refP mutP s0.tx loc dst dport e data =
              ok (true, q') ∧
            (∀ i, rowsI.row t' i = if i = j then ok (some { s0 with tx := q' }) else rowsI.row t i)
        | false =>
          (∀ i, rowsI.row t' i = rowsI.row t i) ∧
          (∀ i s, at'.val ≤ i.val → i.val < n.val → rowsI.row t i = ok (some s) →
            ∃ es met pay, View refM refP s.tx es met pay ∧ (es ≠ [] ∨ pay.length < data.length)) := by
  intro k
  induction k with
  | zero =>
    intro at' t hk hle hcnt _
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨t, false, by rw [Udp.queue_anywhere_loop]; simp [hlt], hcnt, fun _ => rfl,
      fun i _ hi1 hi2 _ => by omega⟩
  | succ k ih =>
    intro at' t hk hle hcnt hviews
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 t at'
    rcases o with _ | s0
    · have hback := hRows.2.2 t at' back hrm
      obtain ⟨t', b, hloop, hcnt', hbm⟩ :=
        ih at1 t (by omega) (by omega) hcnt
          (fun i s hi1 hi2 hs => hviews i s (by omega) hi2 hs)
      refine ⟨t', b, by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hat1, hback, hloop], hcnt', ?_⟩
      cases b with
      | true =>
        obtain ⟨j', s0', q', hj'1, hj'2, hj'r, hj'p, hrows'⟩ := hbm
        exact ⟨j', s0', q', by omega, hj'2, hj'r, hj'p, hrows'⟩
      | false =>
        obtain ⟨hsame', hfull'⟩ := hbm
        refine ⟨hsame', fun i s hi1 hi2 hs => ?_⟩
        by_cases e : i = at'
        · subst e; rw [hro] at hs; simp at hs
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          exact hfull' i s (by omega) hi2 hs
    · obtain ⟨es, met, pay, hv, hover⟩ := hviews at' s0 (le_refl _) hltv hro
      obtain ⟨b, q', hpush, hfalse, htrue⟩ :=
        push_tx_view refM mutM refP mutP hM hP hv loc dst dport e data hover
      cases b
      · obtain ⟨rfl, hfull0⟩ := hfalse rfl
        obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 t at' s0 back hrm s0
        have hsame : ∀ i, rowsI.row (back (some s0)) i = rowsI.row t i := by
          intro i; rw [hrow1]; by_cases e : i = at' <;> simp [e, hro]
        obtain ⟨t', b', hloop, hcnt', hbm⟩ :=
          ih at1 (back (some s0)) (by omega) (by omega) (by rw [hcnt1, hcnt])
            (fun i s hi1 hi2 hs => by rw [hsame] at hs; exact hviews i s (by omega) hi2 hs)
        refine ⟨t', b', by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hpush, hat1, hloop], hcnt', ?_⟩
        cases b' with
        | true =>
          obtain ⟨j', s0', q'', hj'1, hj'2, hj'r, hj'p, hrows'⟩ := hbm
          exact ⟨j', s0', q'', by omega, hj'2, by rw [← hsame]; exact hj'r, hj'p,
            fun i => by rw [hrows', hsame]⟩
        | false =>
          obtain ⟨hsame', hfull'⟩ := hbm
          refine ⟨fun i => by rw [hsame', hsame], fun i s hi1 hi2 hs => ?_⟩
          by_cases e : i = at'
          · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact ⟨es, met, pay, hv, hfull0⟩
          · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
            exact hfull' i s (by omega) hi2 (by rw [hsame]; exact hs)
      · obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 t at' s0 back hrm { s0 with tx := q' }
        refine ⟨back (some { s0 with tx := q' }), true, by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hpush],
          by rw [hcnt1, hcnt], at', s0, q', le_refl _, hltv, hro, hpush, hrow1⟩

private theorem u32_zero_to_be_bytes :
    octs (core.num.U32.to_be_bytes 0#u32).val = [0, 0, 0, 0] := by
  have h : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  simp [h]

private theorem u32_max_to_be_bytes :
    octs (core.num.U32.to_be_bytes core.num.U32.MAX).val = [255, 255, 255, 255] := by
  have h : (core.num.U32.to_be_bytes core.num.U32.MAX).val = [255#u8, 255#u8, 255#u8, 255#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  simp [h]

private theorem v4_eq_zero_iff (a : Std.Array U8 4#usize) :
    core.num.U32.from_be_bytes a = 0#u32 ↔ toAddress (.V4 a) = .v4 [0, 0, 0, 0] rfl := by
  constructor
  · intro h
    have ha : a = core.num.U32.to_be_bytes 0#u32 := by rw [← h, to_from_u32]
    subst ha
    simp only [toAddress, Udp.Host.Address.v4.injEq]
    exact u32_zero_to_be_bytes
  · intro h
    simp only [toAddress, Udp.Host.Address.v4.injEq] at h
    have ha : a = core.num.U32.to_be_bytes 0#u32 := by
      apply Std.Array.ext
      apply octs_inj
      rw [h, u32_zero_to_be_bytes]
    rw [ha, from_to_u32]

private theorem v4_eq_bcast_iff (a : Std.Array U8 4#usize) :
    core.num.U32.from_be_bytes a = core.num.U32.MAX ↔
      toAddress (.V4 a) = .v4 [255, 255, 255, 255] rfl := by
  constructor
  · intro h
    have ha : a = core.num.U32.to_be_bytes core.num.U32.MAX := by rw [← h, to_from_u32]
    subst ha
    simp only [toAddress, Udp.Host.Address.v4.injEq]
    exact u32_max_to_be_bytes
  · intro h
    simp only [toAddress, Udp.Host.Address.v4.injEq] at h
    have ha : a = core.num.U32.to_be_bytes core.num.U32.MAX := by
      apply Std.Array.ext
      apply octs_inj
      rw [h, u32_max_to_be_bytes]
    rw [ha, from_to_u32]

theorem choose_source_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6) (hA : (addrL.ipv4 s.addresses = ok c.addrs.v4 ∧ addrL.ipv6 s.addresses = ok c.addrs.v6))
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
    (st : Udp.Host.State) (busy : Bool)
    (hnb : ∀ a, req.source = some a →
      Udp.Host.InitializationSend (sendFactsOf c st.ports st.bootstrap (sendOf req)) (toAddress a)
        (toAddress req.destination) = false) :
    ∃ r, Udp.choose_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s
        req.source req.destination = ok r ∧
      match r with
      | .Ok loc =>
          Udp.Host.sendSource (sendFactsOf c st.ports st.bootstrap (sendOf req)) (sendOf req) =
            some (toAddress loc) ∧
          (source_ok loc req.destination c.s4 c.s6 = ok true ∨
            OtherAddr c.addrs.v4 c.addrs.v6 loc req.destination) ∧
          resolved loc c.s4 c.s6 = ok loc
      | .Err why =>
          Udp.Host.RefusalAllowed
            { sendFactsOf c st.ports st.bootstrap (sendOf req) with sendQueueBusy := busy }
            (sendOf req) (udpSendRefusalOf why) := by
  cases hsrc : req.source with
  | none =>
    cases hdst : req.destination with
    | V4 d =>
      obtain ⟨g, hg, -⟩ := group4_spec c.s4
      by_cases hc4 : c.s4 = 0#u32
      · refine ⟨.Err .NoSourceAddress,
          by unfold Udp.choose_source; rw [hs4, hg]; simp [hc4], ?_⟩
        exact ⟨by simp [sendOf, hsrc], by simp [sendFactsOf, sendOf, hdst, toAddress,
          Udp.Host.Address.isV4, hc4]⟩
      · have hg0 := hcfg.2.1 hc4
        refine ⟨.Ok (.V4 (core.num.U32.to_be_bytes c.s4)),
          by unfold Udp.choose_source fictionet_core.addresses.Address.v4; simp [hs4, hg0, hc4, lift],
          ?_, ?_, ?_⟩
        · simp [Udp.Host.sendSource, sendFactsOf, sendOf, hsrc, hdst, toAddress,
            Udp.Host.Address.isV4, hc4]
        · unfold source_ok; simp [hg0, hc4, lift, from_to_u32]
        · unfold resolved; simp [hc4, lift, from_to_u32]
    | V6 d =>
      obtain ⟨g, hg, -⟩ := group6_spec c.s6
      by_cases hc6 : c.s6 = 0#u128
      · refine ⟨.Err .NoSourceAddress,
          by unfold Udp.choose_source; rw [hs6, hg]; simp [hc6], ?_⟩
        exact ⟨by simp [sendOf, hsrc], by simp [sendFactsOf, sendOf, hdst, toAddress,
          Udp.Host.Address.isV4, hc6]⟩
      · have hg0 := hcfg.2.2.1 hc6
        refine ⟨.Ok (.V6 (core.num.U128.to_be_bytes c.s6)),
          by unfold Udp.choose_source fictionet_core.addresses.Address.v6; simp [hs6, hg0, hc6, lift],
          ?_, ?_, ?_⟩
        · simp [Udp.Host.sendSource, sendFactsOf, sendOf, hsrc, hdst, toAddress,
            Udp.Host.Address.isV4, hc6]
        · unfold source_ok; simp [hg0, hc6, lift, from_to_u128]
        · unfold resolved; simp [hc6, lift, from_to_u128]
  | some a =>
    obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hcfg hs4 hs6 hA a
    cases bown
    · refine ⟨.Err .SourceNotLocal, by unfold Udp.choose_source; simp [hown], ?_⟩
      refine ⟨toAddress a, by simp [sendOf, hsrc], ?_⟩
      rintro (⟨hmem, -⟩ | hinit)
      · have := hownv.2 hmem; cases this
      · have h2 : Udp.Host.InitializationSend
            { sendFactsOf c st.ports st.bootstrap (sendOf req) with sendQueueBusy := busy }
            (toAddress a) (sendOf req).destination = false := hnb a hsrc
        rw [h2] at hinit; cases hinit
    · have hmem : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
      have hsf := same_family_spec a req.destination
      cases hsfv : (toAddress a).sameFamily (toAddress req.destination)
      · rw [hsfv] at hsf
        refine ⟨.Err .FamilyMismatch, by unfold Udp.choose_source; simp [hown, hsf], ?_⟩
        exact ⟨toAddress a, by simp [Udp.Host.sendSource, sendOf, hsrc], hsfv⟩
      · rw [hsfv] at hsf
        refine ⟨.Ok a, by unfold Udp.choose_source; simp [hown, hsf],
          by simp [Udp.Host.sendSource, sendOf, hsrc], ?_, ?_⟩
        · cases a with
          | V4 o =>
            cases hdst : req.destination with
            | V6 _ => simp [toAddress, Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hdst] at hsfv
            | V4 _ =>
              rcases (mem_hostAddressesOf_v4 c o).1 hmem with ⟨hc4, hu⟩ | hoth
              · left
                have hg0 := hcfg.2.1 hc4
                unfold source_ok; simp [hg0, hc4, lift, hu]
              · right; exact hoth
          | V6 o =>
            cases hdst : req.destination with
            | V4 _ => simp [toAddress, Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hdst] at hsfv
            | V6 _ =>
              rcases (mem_hostAddressesOf_v6 c o).1 hmem with ⟨hc6, hu⟩ | hoth
              · left
                have hg0 := hcfg.2.2.1 hc6
                unfold source_ok; simp [hg0, hc6, lift, hu]
              · right; exact hoth
        · cases a with
          | V4 o =>
            have h0 : core.num.U32.from_be_bytes o ≠ 0#u32 := by
              rcases (mem_hostAddressesOf_v4 c o).1 hmem with ⟨hc4, hu⟩ | ⟨h0, -⟩
              · rw [hu]; exact hc4
              · exact h0
            unfold resolved; simp [h0, lift]
          | V6 o =>
            have h0 : core.num.U128.from_be_bytes o ≠ 0#u128 := by
              rcases (mem_hostAddressesOf_v6 c o).1 hmem with ⟨hc6, hu⟩ | ⟨h0, -⟩
              · rw [hu]; exact hc6
              · exact h0
            unfold resolved; simp [h0, lift]

/-- A source `sendable` accepts (the interface's, `source_ok`, or another of
the host's addresses, `OtherAddr`), as `resolved` leaves it: of the remote's
family, one of the host's addresses, not a group address, not zero. -/
private theorem src_facts {c : Cfg} (hcfg : CfgOk c)
    {loc dst : fictionet_core.addresses.Address}
    (hsrc : source_ok loc dst c.s4 c.s6 = ok true ∨ OtherAddr c.addrs.v4 c.addrs.v6 loc dst)
    (hres : resolved loc c.s4 c.s6 = ok loc) :
    ∃ A, SameIp loc dst A ∧ toAddress loc ∈ hostAddressesOf c ∧
      (toAddress loc).groupAddress = false ∧ (toAddress loc).zero = false := by
  rcases hsrc with hsok | hoth
  · obtain ⟨⟨A, hA⟩, hnum, hgrp, hzero⟩ := source_facts loc dst c.s4 c.s6 hsok loc hres
    refine ⟨A, hA, ?_, hgrp, hzero⟩
    cases hml : loc with
    | V4 u =>
      rw [hml] at hnum; obtain ⟨hu, hs40⟩ := hnum
      exact (mem_hostAddressesOf_v4 c u).2 (Or.inl ⟨hs40, hu⟩)
    | V6 u =>
      rw [hml] at hnum; obtain ⟨hu, hs60⟩ := hnum
      exact (mem_hostAddressesOf_v6 c u).2 (Or.inl ⟨hs60, hu⟩)
  · obtain ⟨-, ⟨A, hA⟩, hmem, hgrp, hzero⟩ :=
      other_facts loc dst c.s4 c.s6 c.addrs.v4 c.addrs.v6 hoth hcfg.2.2.2.1 hcfg.2.2.2.2 loc hres
    refine ⟨A, hA, ?_, hgrp, hzero⟩
    cases loc with
    | V4 u => exact (mem_hostAddressesOf_v4 c u).2 (Or.inr hmem)
    | V6 u => exact (mem_hostAddressesOf_v6 c u).2 (Or.inr hmem)

/-- What `acquiring_of` answers: the socket that holds the bootstrap
permission for a send from 0.0.0.0 to 255.255.255.255 from its port, or none
when no port of the host holding the permission is the send's source port. -/
theorem acquiring_of_spec {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (src : Option fictionet_core.addresses.Address) (port : U16)
    (dst : fictionet_core.addresses.Address) :
    ∃ r, Udp.acquiring_of (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
        s src port dst = ok r ∧
      (r = none → ∀ a, src = some a → bootSendOf .Acquiring a dst = true →
        q.host.bootstrap.any (fun p => p.port == port.val) = false) ∧
      (∀ j, r = some j → ∃ a sj, src = some a ∧ bootSendOf .Acquiring a dst = true ∧
        j.val < n.val ∧ rowsI.row s.rows j = ok (some sj) ∧ sj.port = port ∧ port ≠ 0#u16 ∧
        sj.bootstrap = .Acquiring ∧ c.boot = .Acquiring) := by
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i
    exact ⟨o, h⟩
  cases hsrc : src with
  | none => exact ⟨none, by unfold Udp.acquiring_of; simp, (fun _ a h => by cases h), (fun j h => by cases h)⟩
  | some a =>
    cases hbs : bootSendOf .Acquiring a dst
    · refine ⟨none, ?_, fun _ a' ha' hb => ?_, fun j h => by cases h⟩
      · unfold Udp.acquiring_of Udp.acquiring_sender; simp [bootstrap_send_eq, hbs]
      · simp only [Option.some.injEq] at ha'; subst ha'; rw [hbs] at hb; cases hb
    · obtain ⟨r, hr, hiff, hsome⟩ := find_acquiring_spec refM mutM refP mutP rowsI addrL c.boot s hs.bootstrapMode port n
        hs.count hrow
      have hfa : Udp.acquiring_of (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          s (some a) port dst = ok r := by
        unfold Udp.acquiring_of Udp.acquiring_sender
        rw [hs.boot.1]
        simp [bootstrap_send_eq, hbs, hr]
      refine ⟨r, hfa, fun hn a' ha' _ => ?_, fun j hj => ?_⟩
      · subst hn
        cases hany : q.host.bootstrap.any (fun p => p.port == port.val)
        · rfl
        · exfalso
          rw [List.any_eq_true] at hany
          obtain ⟨p, hp, hpp⟩ := hany
          obtain ⟨i, si, hi, hsi, hpi, hbi, hcb, rfl⟩ := (hs.boot.2.1 p).1 hp
          have hport : si.port = port := by
            simp only [portOfSock, beq_iff_eq] at hpp
            exact UScalar.eq_of_val_eq hpp
          have := hiff.2 ⟨by rw [hcb]; rfl, i, si, hi, hsi, hport, by rw [← hport]; exact hpi, hbi⟩
          simp at this
      · obtain ⟨hjn, sj, hsj, hjp, hp0, hjb⟩ := hsome j hj
        have hacq : acquiringOf c.boot = true := (hiff.1 (by rw [hj]; rfl)).1
        refine ⟨a, sj, rfl, hbs, hjn, hsj, hjp, hp0, hjb, ?_⟩
        cases hcb : c.boot
        · rw [hcb] at hacq; cases hacq
        · rfl

/-- An IPv4 address whose octets are all zero is 0.0.0.0. -/
theorem v4_zero_of {u : Std.Array U8 4#usize} (hz : (toAddress (.V4 u)).zero = true) :
    core.num.U32.from_be_bytes u = 0#u32 := by
  obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list u
  have hn := v4_num u b0 b1 b2 b3 hl
  simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hl, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    tn] at hz
  obtain ⟨h0, h1, h2, h3⟩ := hz
  apply UScalar.eq_of_val_eq
  rw [hn]; simp [h0, h1, h2, h3]

/-- An IPv4 address whose octets are all 255 is 255.255.255.255. -/
theorem v4_bcast_of {d : Std.Array U8 4#usize} (hb : (toAddress (.V4 d)).limitedBroadcast = true) :
    core.num.U32.from_be_bytes d = core.num.U32.MAX := by
  obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list d
  have hn := v4_num d b0 b1 b2 b3 hl
  simp only [toAddress, Udp.Host.Address.limitedBroadcast, hl, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    tn] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  apply UScalar.eq_of_val_eq
  rw [hn, h0, h1, h2, h3]; rfl

/-- `bootSendOf` from the addresses: from the IPv4 unspecified address to the
limited broadcast address. -/
theorem bootSendOf_of {l r : fictionet_core.addresses.Address}
    (hv4 : (toAddress l).isV4 = true) (hz : (toAddress l).zero = true)
    (hb : (toAddress r).limitedBroadcast = true) : bootSendOf .Acquiring l r = true := by
  rcases l with u | u
  · rcases r with d | d
    · simp [bootSendOf, v4_zero_of hz, v4_bcast_of hb]
    · simp [toAddress, Udp.Host.Address.limitedBroadcast] at hb
  · simp [toAddress, Udp.Host.Address.isV4] at hv4

/-- A send under the bootstrap permission (`acquiring_of` names the socket of
its source port holding it): queued from 0.0.0.0 on that socket, marked
(`SourceCheck::Unspecified`), as `rfc/udp`'s `take` with the reported source
0.0.0.0; or refused `BufferFull` when that socket's send queue has no room. -/
theorem send_boot_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hoptT : core.slice.Slice.is_empty req.options = ok true)
    (hopt_nil : (sendOf req).options = [])
    (hdatalen : (sendOf req).data.length = (Slice.len req.data).val)
    (hbfit : fits_family req.destination (Slice.len req.data) s.size4_max s.size6_max = ok true)
    (hbfitv : true = true ↔ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req))
      (sendOf req))
    {j : Usize}
    (hracq : Udp.acquiring_of (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
      s req.source req.src_port req.destination = ok (some j))
    (hj : ∃ a sj, req.source = some a ∧ bootSendOf .Acquiring a req.destination = true ∧
      j.val < n.val ∧ rowsI.row s.rows j = ok (some sj) ∧ sj.port = req.src_port ∧
      req.src_port ≠ 0#u16 ∧ sj.bootstrap = .Acquiring ∧ c.boot = .Acquiring) :
    ∃ x s' ev q', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.Send req) out = ok (x, s', out) ∧
      ev.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q ev q' ∧
      ev.below = [] ∧ ev.above = [.send (sendOf req)] ∧
      List.Forall₂ answerUp [(x, out)] ev.up ∧ ev.down = [] ∧
      Sim refM refP rowsI addrL BOOT c s' q' (ups ++ [.answer (x, out)]) n := by
  obtain ⟨a, s0, hsrc, hbs, hjn, hjs0, hjp, hp0, hjb, hcb⟩ := hj
  obtain ⟨-, hv4a, hza, hbca, ⟨A, hA⟩⟩ := bootSendOf_true hbs
  obtain ⟨hs4, hs6, hz4, hz6, hsA, hsU⟩ := hs.config
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  set busy : Bool := !q.sending.isEmpty || facts.maxPorts == some 0 with hbusydef
  set effF : Udp.Host.SendFacts := sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with heffF
  set stepF : Udp.Host.SendFacts := { effF with sendQueueBusy := busy } with hstepFdef
  have hstepFact : (Udp.Host.Ev.step (Message := Msg) (.send stepF (sendOf req))
      (.send (.refused .bufferFull))).Factual facts q := by
    show stepF = { facts.sendFacts q.host.ports q.host.bootstrap (sendOf req) with sendQueueBusy := busy }
    rw [hstepFdef, heffF, hsendFacts]
  set loc : fictionet_core.addresses.Address := .V4 (core.num.U32.to_be_bytes 0#u32) with hlocdef
  have hlocv : fictionet_core.addresses.Address.v4 0#u32 = ok loc := by
    unfold fictionet_core.addresses.Address.v4; simp [lift, hlocdef]
  have hlocA : toAddress loc = .v4 [0, 0, 0, 0] rfl := by
    simp only [hlocdef, toAddress, Udp.Host.Address.v4.injEq]; exact u32_zero_to_be_bytes
  have haA : toAddress a = .v4 [0, 0, 0, 0] rfl := by
    rcases a with u | u
    · exact (v4_eq_zero_iff u).1 (v4_zero_of hza)
    · simp [toAddress, Udp.Host.Address.isV4] at hv4a
  have hsrcEq : toAddress a = toAddress loc := by rw [haA, hlocA]
  set tos : U8 := match req.tos with | some t => t | none => 0#u8 with htosdef
  have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
  have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
  obtain ⟨o', back, hro, hrm⟩ := hRows.1.1 s.rows j
  rw [hjs0, Result.ok.injEq] at hro
  subst hro
  have h0 := hg j s0 hjn hjs0
  obtain ⟨es0, met0, pay0, hv0, hcap0, hfa0⟩ := h0.tx
  have hsmall_req : (Slice.len req.data).val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok req.destination (Slice.len req.data) s.size4_max s.size6_max
    rw [hbfit, Result.ok.injEq] at hb2
    exact hb2v hb2.symm
  have hover0 : pay0.length + req.data.length ≤ Usize.max := by
    have := hv0.fitsP
    have hdl := slice_len_val req.data
    have hmx : 4294967295 ≤ Usize.max := by scalar_tac
    simp only [Udp.maxLength] at hsmall_req
    omega
  set e : Entry := .Outbound req.src_port SourceCheck.Unspecified tos req.ttl req.dont_fragment with hedef
  obtain ⟨b, q1, hpush, hfalse, htrue⟩ :=
    push_tx_view refM mutM refP mutP hM hP hv0 loc req.destination req.dst_port e req.data hover0
  have hpush' : Queue.push refM mutM refP mutP s0.tx loc req.destination req.dst_port
      (Entry.Outbound req.src_port SourceCheck.Unspecified tos req.ttl req.dont_fragment) req.data =
      ok (b, q1) := by rw [← hedef]; exact hpush
  obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 s.rows j s0 back hrm { s0 with tx := q1 }
  cases b
  · -- No room on the permitted socket's send queue: `BufferFull`.
    obtain ⟨rfl, hfull⟩ := hfalse rfl
    have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
        ok (.Sent (.Refused .BufferFull), { s with rows := back (some { s0 with tx := s0.tx }) }) := by
      unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
      simp only [↓reduceIte]
      rw [hracq]
      simp only [bind_ok]
      cases ht' : req.tos with
      | none => simp [hlocv, hrm, htos0 ht', hpush']
      | some t => simp [hlocv, hrm, htos1 t ht', hpush']
    have href_bf : Udp.Host.RefusalAllowed stepF (sendOf req) .bufferFull := by
      rcases hfull with hne | hlt
      · left
        have hqne : q.sending ≠ [] := by
          cases es0 with
          | nil => exact absurd rfl hne
          | cons _ _ =>
            cases hgk : g j.val with
            | nil => rw [hgk] at hfa0; cases hfa0
            | cons x xs =>
              have hmem : x ∈ (List.range n.val).flatMap g := by
                rw [List.mem_flatMap]
                exact ⟨j.val, List.mem_range.2 hjn, by rw [hgk]; exact List.mem_cons_self⟩
              intro hnil
              have := hperm.mem_iff.1 hmem
              rw [hnil] at this; cases this
        have hne_bool : q.sending.isEmpty = false := by
          cases hqs : q.sending with
          | nil => exact absurd hqs hqne
          | cons _ _ => rfl
        simp [hstepFdef, hbusydef, hne_bool]
      · right
        refine ⟨c.cap, by rw [hstepFdef, heffF]; rfl, ?_⟩
        rw [hdatalen, slice_len_val]; omega
    have hsame : ∀ i, rowsI.row (back (some { s0 with tx := s0.tx })) i = rowsI.row s.rows i := by
      intro i; rw [hrow1]; by_cases e' : i = j <;> simp [e', hjs0]
    have hupBF : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Refused .BufferFull)), out)]) i =
        handlePort ups i := fun i => by rw [handlePort_append]
    refine ⟨some (.Sent (.Refused .BufferFull)), { s with rows := back (some { s0 with tx := s0.tx }) },
      .step (.send stepF (sendOf req)) (.send (.refused .bufferFull)), q,
      by simp [Udp.call, hsend], hstepFact,
      ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨href_bf, rfl⟩, rfl, rfl, rfl⟩,
      rfl, rfl, .cons rfl .nil, rfl, ?_⟩
    refine ⟨⟨hs4, hs6, hz4, hz6, hsA, hsU⟩, hs.ephemeral, by rw [show ({ s with rows := back (some { s0 with tx := s0.tx }) } : Udp X M P R AD).rows = back (some { s0 with tx := s0.tx }) from rfl, hcnt1, hs.count],
      by rw [show ({ s with rows := back (some { s0 with tx := s0.tx }) } : Udp X M P R AD).rows = back (some { s0 with tx := s0.tx }) from rfl,
        udpSlotCount_row_mut rowsI hRows hs.count hjs0 hrm, hs.slots],
      fun p => by rw [hs.ports p]; simp [hsame], hs.nodup,
      fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2,
      hs.heldPorts, hs.errs, hs.sentBound,
      ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact row_congr (hg i si hi hsi) rfl (hupBF i),
        fun i hi hsi => by rw [hsame] at hsi; rw [hupBF]; exact hgn i hi hsi, hperm⟩,
      fun i hi => by rw [hupBF]; exact hs.far i hi, boot_same hs.boot rfl hsame, hs.bootstrapMode⟩
  · -- Queued on the permitted socket: `.take`, from 0.0.0.0.
    obtain ⟨at', met', pay', hpaylen', hv', hkeep, hread⟩ := htrue rfl
    set o : fictionet_interface_datagrams.IpSend Unit Unit :=
      { source := loc, destination := req.destination, protocol := PROTOCOL, tos := tos,
        hop_limit := req.ttl, dont_fragment := req.dont_fragment, options := (), payload := (),
        receiver_limit := none, initializing := true } with hodef
    have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
        ok (.Sent (.Sent o (some loc)), { s with rows := back (some { s0 with tx := q1 }) }) := by
      unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
      simp only [↓reduceIte]
      rw [hracq]
      simp only [bind_ok]
      cases ht' : req.tos with
      | none => simp [hlocv, hrm, htos0 ht', hpush', hodef]
      | some t => simp [hlocv, hrm, htos1 t ht', hpush', hodef]
    have hans : answerUp (some (.Sent (.Sent o (some loc))), out)
        (.taken (sendOf req) (some (toAddress loc))) := by
      refine ⟨sendOf req, rfl, rfl, ?_, ?_, rfl⟩
      · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
      · cases h : req.ttl <;> simp [hodef, h, sendOf]
    have hup : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Sent o (some loc))), out)]) i =
        handlePort ups i := fun i => by rw [handlePort_append]
    have hssrc : Udp.Host.sendSource (sendFactsOf c [] [] (sendOf req)) (sendOf req) =
        some (toAddress loc) := by
      simp [Udp.Host.sendSource, sendOf, hsrc, hsrcEq]
    have hsendOf : SendOf c pay'.val ⟨loc, req.destination, req.dst_port, at', Slice.len req.data, e⟩
        (sendOf req, some (toAddress loc)) := by
      refine ⟨⟨req.src_port, SourceCheck.Unspecified, tos, req.ttl, req.dont_fragment, rfl, rfl, ?_, ?_, rfl,
        Or.inr ⟨rfl, hcb, by rw [hlocA]; rfl, by rw [hlocA]; rfl,
          bootSendOf_of (by rw [hlocA]; rfl) (by rw [hlocA]; rfl) hbca,
          by simp [sendOf, hsrc, hsrcEq]⟩⟩,
        rfl, rfl, ?_, ⟨hopt_nil, rfl⟩, rfl, hssrc, hsmall_req⟩
      · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
      · cases h : req.ttl <;> simp [h, sendOf]
      · rw [hread]; rfl
    have hboots : effF.bootstrap = true := by
      rw [heffF]
      simp only [sendFactsOf, sendOf, List.any_eq_true, beq_iff_eq]
      refine ⟨portOfSock s0, (hs.boot.2.1 _).2 ⟨j, s0, hjn, hjs0, by rw [hjp]; exact hp0, hjb, hcb, rfl⟩, ?_⟩
      simp [portOfSock, hjp]
    have hallow_take : ∃ o : Udp.Host.IpSend,
        Udp.Host.SendAllowed effF (sendOf req) (.sent o (some (toAddress loc))) := by
      have hipA : Udp.Host.ipAddrs (toAddress a) (sendOf req).destination = some A := by
        dsimp only [sendOf]
        match a, req.destination, A, hA with
        | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
        | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
      have hsfits : Udp.Host.SendFits effF (sendOf req) := hbfitv.1 rfl
      have hchkAddrs : (Udp.Host.sendCtx effF (sendOf req) A).checksumAddrs = A := by
        rw [heffF]
        cases A <;> rfl
      set outBytes : Udp.Bytes :=
        Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩
          (Udp.transmittedChecksum (Udp.computedChecksum A
            (Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩ 0)))
      have hssrc' : Udp.Host.sendSource effF (sendOf req) = some (toAddress a) := by
        simp [Udp.Host.sendSource, sendOf, hsrc]
      have hinitT : Udp.Host.InitializationSend effF (toAddress a) (sendOf req).destination = true := by
        simp [Udp.Host.InitializationSend, hboots, hv4a, hza, sendOf, hbca]
      refine ⟨{ ipv6 := !(sendOf req).destination.isV4
                source := (toAddress a).octets
                destination := (sendOf req).destination.octets
                protocol := Udp.protocolNumber.toNat
                tos := Udp.Host.sendTos (sendOf req).tos
                hopLimit := (sendOf req).ttl.map UInt8.toNat
                dontFragment := (sendOf req).dontFragment
                initializing := true
                options := []
                payload := outBytes },
        toAddress a, ⟨rfl, rfl, rfl⟩, rfl, hopt_nil.symm, rfl, rfl, rfl, hinitT.symm, rfl,
        hssrc', (fun a' ha' => by rw [Option.some.injEq] at ha'; rw [← ha', hsrcEq]),
        Or.inr hinitT, (by rw [heffF]; rfl), hsfits, A, hipA,
        hsfits.1.1, hsfits.1.2.1, hsfits.1.2.2, _, rfl,
        Or.inl (by rw [hchkAddrs])⟩
    have hslots' : Udp.Host.udpSlotCount rowsI (back (some { s0 with tx := q1 })) = c.slotCount := by
      rw [udpSlotCount_row_mut rowsI hRows hs.count hjs0 hrm, hs.slots]
    refine ⟨some (.Sent (.Sent o (some loc))), { s with rows := back (some { s0 with tx := q1 }) },
      .take effF (sendOf req) (some (toAddress loc)),
      { q with sending := q.sending ++ [(sendOf req, some (toAddress loc))] },
      by simp [Udp.call, hsend],
      by show effF = facts.sendFacts _ _ _; rw [heffF, hsendFacts],
      ⟨hallow_take, rfl, rfl, rfl, rfl⟩, rfl, rfl, .cons hans .nil, rfl, ?_⟩
    refine ⟨⟨hs4, hs6, hz4, hz6, hsA, hsU⟩, hs.ephemeral,
        by rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hcnt1, hs.count],
        hslots', ?_, hs.nodup, ?_, hs.heldPorts, hs.errs, hs.sentBound, ?_,
        fun i hi => by rw [hup]; exact hs.far i hi,
        boot_replace hs.boot rfl j s0 { s0 with tx := q1 } hjs0 hrow1 rfl rfl rfl rfl, hs.bootstrapMode⟩
    · intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        by_cases e' : i = j
        · subst e'; rw [hjs0, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, { s0 with tx := q1 }, hjn, by rw [hrow1]; simp, hpi, rfl⟩
        · exact ⟨i, si, hi, by rw [hrow1, ite_eq_right e']; exact hsi, hpi, rfl⟩
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hrow1] at hsi
        by_cases e' : i = j
        · subst e'; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, s0, hjn, hjs0, hpi, rfl⟩
        · rw [ite_eq_right e'] at hsi
          exact ⟨i, si, hi, hsi, hpi, rfl⟩
    · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
        back (some { s0 with tx := q1 }) from rfl, hrow1] at hs1 hs2
      by_cases e1 : i1 = j
      · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
        rw [ite_eq_right (Ne.symm hne)] at hs2
        exact hs.apart i1 i2 s0 s2 hi1 hi2 hjs0 hs2 hp1 hp2 hne
      · rw [ite_eq_right e1] at hs1
        by_cases e2 : i2 = j
        · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
          exact hs.apart i1 i2 s1 s0 hi1 hi2 hs1 hjs0 hp1 hp2 hne
        · rw [ite_eq_right e2] at hs2
          exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
    · refine ⟨fun i => if i = j.val then g i ++ [(sendOf req, some (toAddress loc))] else g i,
        fun i si hi hsi => ?_, fun i hi hsi => ?_, ?_⟩
      · rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hrow1] at hsi
        by_cases e' : i = j
        · subst e'; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          simp only [↓reduceIte]
          refine ⟨by rw [hup]; exact h0.handle, h0.rx, _, met', pay', hv', by rw [hpaylen']; exact hcap0, ?_⟩
          have hkeep_fa : ∀ {l1 : List Meta} {l2 : List (Udp.Host.SendRequest × Option Udp.Host.Address)},
              List.Forall₂ (SendOf c pay0.val) l1 l2 →
              (∀ e ∈ l1, octetsOf pay'.val e = octetsOf pay0.val e) →
              List.Forall₂ (SendOf c pay'.val) l1 l2 := by
            intro l1 l2 hfa hk
            induction hfa with
            | nil => exact .nil
            | cons h _ ih =>
              refine .cons ?_ (ih fun e he => hk e (List.mem_cons_of_mem _ he))
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
              exact ⟨h1, h2, h3, by rw [hk _ List.mem_cons_self]; exact h4, h5, h6, h7, h8⟩
          have hfa_app : ∀ {l1 l1' : List Meta}
              {l2 l2' : List (Udp.Host.SendRequest × Option Udp.Host.Address)},
              List.Forall₂ (SendOf c pay'.val) l1 l2 → List.Forall₂ (SendOf c pay'.val) l1' l2' →
              List.Forall₂ (SendOf c pay'.val) (l1 ++ l1') (l2 ++ l2') := fun h1 h2 => by
            induction h1 with
            | nil => exact h2
            | cons h _ ih => exact .cons h ih
          exact hfa_app (hkeep_fa hfa0 hkeep) (List.Forall₂.cons hsendOf .nil)
        · have hev : i.val ≠ j.val := fun ev => e' (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e'] at hsi
          simp only [hev, ↓reduceIte]
          exact row_congr (hg i si hi hsi) rfl (hup i)
      · rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hrow1] at hsi
        by_cases e' : i = j
        · rw [ite_eq_left e'] at hsi; simp at hsi
        · have hev : i.val ≠ j.val := fun ev => e' (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e'] at hsi
          simp only [hev, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hgn i hi hsi
          exact ⟨h1, by rw [hup]; exact h2⟩
      · exact (perm_flatMap_set g n.val j.val (sendOf req, some (toAddress loc)) hjn).trans
          (hperm.append_right _)

/-- Every send call is handled totally (`admits := True`): IP options refuse
synchronously (`OptionsUnsupported`), oversize sends refuse synchronously
(`DoesNotFit`), invalid/missing sources refuse synchronously, full or absent
send queues refuse synchronously (`BufferFull`), and accepted sends are
`rfc/udp`'s `take` event reporting their resolved source address, keeping `Sim`. -/
theorem send_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hmaxp : facts.maxPorts = some c.slotCount) :
    ∃ x s' ev q', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        (.Send req) out = ok (x, s', out) ∧
      ev.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q ev q' ∧
      ev.below = [] ∧ ev.above = [.send (sendOf req)] ∧
      List.Forall₂ answerUp [(x, out)] ev.up ∧ ev.down = [] ∧
      Sim refM refP rowsI addrL BOOT c s' q' (ups ++ [.answer (x, out)]) n := by
  obtain ⟨hs4, hs6, hz4, hz6, hsA, hsU⟩ := hs.config
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  set busy : Bool := !q.sending.isEmpty || facts.maxPorts == some 0 with hbusydef
  set stepF : Udp.Host.SendFacts :=
    { sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with sendQueueBusy := busy } with hstepFdef
  have hstepFact : (Udp.Host.Ev.step (Message := Msg) (.send stepF (sendOf req))
      (.send (.refused .optionsUnsupported))).Factual facts q := by
    show stepF = { facts.sendFacts q.host.ports q.host.bootstrap (sendOf req) with sendQueueBusy := busy }
    rw [hstepFdef, hsendFacts]
  have hopt_empty : core.slice.Slice.is_empty req.options = ok (decide (req.options.length = 0)) := by
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (core.slice.Slice.is_empty_spec req.options)
    rw [hb, Result.ok.injEq]
    by_cases h0 : req.options.length = 0
    · rw [decide_eq_true h0]; simpa [h0] using hbv
    · rw [decide_eq_false h0]
      cases b
      · rfl
      · exfalso; exact h0 (by simpa using hbv)
  by_cases hopt : req.options.length = 0
  swap
  · -- Non-empty IP options: refused synchronously with `OptionsUnsupported`.
    have hoptF : core.slice.Slice.is_empty req.options = ok false := by
      rw [hopt_empty, decide_eq_false hopt]
    have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
        ok (.Sent (.Refused .OptionsUnsupported), s) := by
      unfold Udp.send; rw [hoptF, bind_ok]; rfl
    have hoptPos : 0 < (sendOf req).options.length := by
      simp only [sendOf, octs_length]
      have : req.options.val.length ≠ 0 := hopt
      omega
    refine ⟨some (.Sent (.Refused .OptionsUnsupported)), s,
      .step (.send stepF (sendOf req)) (.send (.refused .optionsUnsupported)), q,
      by simp [Udp.call, hsend],
      hstepFact,
      ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h),
        ⟨⟨0, rfl, hoptPos⟩, rfl⟩,
        rfl, rfl, rfl⟩,
      rfl, rfl, .cons rfl .nil, rfl, sim_ups hs (fun i => by rw [handlePort_append])⟩
  have hoptT : core.slice.Slice.is_empty req.options = ok true := by
    rw [hopt_empty, decide_eq_true hopt]
  have hopt_nil : (sendOf req).options = [] := by
    simp [sendOf, List.eq_nil_of_length_eq_zero hopt]
  have hdatalen : (sendOf req).data.length = (Slice.len req.data).val := by
    simp [sendOf, octs_length, slice_len_val]
  set effF : Udp.Host.SendFacts := sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with heffF
  have heffBusy : stepF = { effF with sendQueueBusy := busy } := by
    rw [hstepFdef, heffF]
  have hbfit_ex : ∃ bfit, fits_family req.destination (Slice.len req.data) s.size4_max s.size6_max = ok bfit ∧
      (bfit = true ↔ Udp.Host.SendFits effF (sendOf req)) := by
    have hfrag : effF.localFragmentation = false := by
      rw [heffF]; rfl
    have hroute : effF.route = [] := by
      rw [heffF]; rfl
    have hdst_fam : (sendOf req).destination.isV4 =
        (match req.destination with | .V4 _ => true | .V6 _ => false) := by
      rcases req with ⟨_, _, _ | _, _, _, _, _, _, _, _⟩ <;> rfl
    have hmms : effF.mmsS = (match req.destination with
        | .V4 _ => s.size4_max.val | .V6 _ => s.size6_max.val) := by
      rw [heffF]
      show (if (sendOf req).destination.isV4 then c.z4.val else c.z6.val) = _
      rw [hdst_fam]
      cases req.destination <;> simp [hz4, hz6]
    cases hdst : req.destination with
    | V4 a =>
      have hdst4 : (sendOf req).destination.isV4 = true := by rw [hdst_fam, hdst]
      rw [hdst] at hmms
      exact UdpLayerSend.fits_family_rfc (.V4 a) (Slice.len req.data) s.size4_max s.size6_max
        effF (sendOf req) hdst4 hdatalen hopt_nil hroute (by simp [sendOf]; scalar_tac)
        (by simp [sendOf]; scalar_tac) hfrag hmms
    | V6 a =>
      have hdst6 : (sendOf req).destination.isV4 = false := by rw [hdst_fam, hdst]
      rw [hdst] at hmms
      exact UdpLayerSend.fits_family_rfc (.V6 a) (Slice.len req.data) s.size4_max s.size6_max
        effF (sendOf req) hdst6 hdatalen hopt_nil hroute (by simp [sendOf]; scalar_tac)
        (by simp [sendOf]; scalar_tac) hfrag hmms
  obtain ⟨bfit, hbfit, hbfitv⟩ := hbfit_ex
  cases bfit
  · -- Does not fit: refused synchronously.
    have hnotfit : ¬ Udp.Host.SendFits (stepF) (sendOf req) := by
      rw [heffBusy]
      intro h; have := hbfitv.2 h; cases this
    have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
        ok (.Sent (.Refused .DoesNotFit), s) := by
      unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp
    refine ⟨some (.Sent (.Refused .DoesNotFit)), s,
      .step (.send stepF (sendOf req)) (.send (.refused .doesNotFit)), q,
      by simp [Udp.call, hsend],
      hstepFact,
      ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨hnotfit, rfl⟩, rfl, rfl, rfl⟩,
      rfl, rfl, .cons rfl .nil, rfl, sim_ups hs (fun i => by rw [handlePort_append])⟩
  · -- Fits: a send under the bootstrap permission, or one whose source is chosen and checked.
    obtain ⟨racq, hracq, hrN, hrS⟩ := acquiring_of_spec (mutM := mutM) (mutP := mutP) hRows hs
      req.source req.src_port req.destination
    rcases racq with _ | j
    swap
    · exact send_boot_sim refM mutM refP mutP rowsI addrL BOOT hM hP hRows hs now req out facts
        hsendFacts hoptT hopt_nil hdatalen hbfit hbfitv hracq (hrS j rfl)
    have hnb : ∀ a, req.source = some a →
        Udp.Host.InitializationSend (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req))
          (toAddress a) (toAddress req.destination) = false := by
      intro a ha
      cases hI : Udp.Host.InitializationSend (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req))
          (toAddress a) (toAddress req.destination)
      · rfl
      · exfalso
        unfold Udp.Host.InitializationSend at hI
        simp only [Bool.and_eq_true] at hI
        obtain ⟨⟨⟨hb, hv4⟩, hz⟩, hbc⟩ := hI
        have hany := hrN rfl a ha (bootSendOf_of hv4 hz hbc)
        simp only [sendFactsOf, sendOf] at hb
        rw [hany] at hb; cases hb
    obtain ⟨rc, hrc, hrcm⟩ := choose_source_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hcfg hs4 hs6 hsA req q.host busy hnb
    cases rc with
    | Err why =>
      have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
          ok (.Sent (.Refused why), s) := by
        unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp [hracq, hrc]
      refine ⟨some (.Sent (.Refused why)), s,
        .step (.send stepF (sendOf req)) (.send (.refused (udpSendRefusalOf why))), q,
        by simp [Udp.call, hsend],
        hstepFact,
        ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨hrcm, rfl⟩, rfl, rfl, rfl⟩,
        rfl, rfl, .cons rfl .nil, rfl, sim_ups hs (fun i => by rw [handlePort_append])⟩
    | Ok loc =>
      obtain ⟨hssrc, hsok, hres⟩ := hrcm
      have hsmall_req : (Slice.len req.data).val + 8 ≤ Udp.maxLength := by
        obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok req.destination (Slice.len req.data) s.size4_max s.size6_max
        rw [hbfit, Result.ok.injEq] at hb2
        exact hb2v hb2.symm
      have hdata_le_half : req.data.length + req.data.length ≤ Usize.max := by
        have hdl := slice_len_val req.data
        have hmx : 4294967295 ≤ Usize.max := by scalar_tac
        simp only [Udp.maxLength] at hsmall_req
        omega
      obtain ⟨A, hA, hmemA, hgrpA, hzeroA⟩ := src_facts hcfg hsok hres
      set tos : U8 := match req.tos with | some t => t | none => 0#u8 with htosdef
      have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
      have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
      obtain ⟨sc, hsc⟩ := UdpQueue.check_total addrL c.s4 c.s6 s.addresses ⟨⟨_, hsA.1⟩, ⟨_, hsA.2⟩⟩ loc
      obtain ⟨t', bq, hloop, hcnt', hbm⟩ :=
        queue_anywhere_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hM hP hRows req.destination loc
          req.dst_port (.Outbound req.src_port sc tos req.ttl req.dont_fragment) req.data n n.val 0#usize s.rows
          (by simp) (by simp) hs.count
          (fun i si _ hi hsi => by
            obtain ⟨es, met, pay, hv, -, -⟩ := (hg i si hi hsi).tx
            have := hv.fitsP
            exact ⟨es, met, pay, hv, by omega⟩)
      cases bq
      · -- Every send queue is busy or too small, or there are zero socket rows: `BufferFull`.
        obtain ⟨hsame, hfull⟩ := hbm
        have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
            ok (.Sent (.Refused .BufferFull), { s with rows := t' }) := by
          unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
          cases ht' : req.tos with
          | none => simp [hracq, hrc, hs4, hs6, hsA, hsc, htos0 ht', Udp.queue_anywhere, hs.count, hloop]
          | some t => simp [hracq, hrc, hs4, hs6, hsA, hsc, htos1 t ht', Udp.queue_anywhere, hs.count, hloop]
        have href_bf : Udp.Host.RefusalAllowed (stepF)
            (sendOf req) .bufferFull := by
          rw [heffBusy]
          by_cases hsc0 : c.slotCount = 0
          · left; simp [hbusydef, hmaxp, hsc0]
          · have hsc_pos : 0 < Udp.Host.udpSlotCount rowsI s.rows := by rw [hs.slots]; omega
            rw [udpSlotCount_eq rowsI s.rows n hs.count] at hsc_pos
            obtain ⟨k, hk⟩ := List.length_pos_iff_exists_mem.1 hsc_pos
            rw [List.mem_filter, List.mem_range] at hk
            obtain ⟨hkn, hk2⟩ := hk
            obtain ⟨hkb, s0, hs0⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hk2
            let i0 : Usize := UScalar.ofNatCore k hkb
            have hi0v : i0.val = k := UScalar.ofNatCore_val_eq hkb
            obtain ⟨es1, met1, pay1, hv1, hcase⟩ := hfull i0 s0 (by simp) (by omega) hs0
            obtain ⟨es0, met0, pay0, hv0, hcap0, hfa0⟩ := (hg i0 s0 (by omega) hs0).tx
            obtain ⟨rfl, -, rfl⟩ := view_det hv1 hv0
            rcases hcase with hne | hlt
            · left
              have hqne : q.sending ≠ [] := by
                cases es1 with
                | nil => exact absurd rfl hne
                | cons _ _ =>
                  cases hgk : g i0.val with
                  | nil => rw [hgk] at hfa0; cases hfa0
                  | cons x xs =>
                    have hmem : x ∈ (List.range n.val).flatMap g := by
                      rw [List.mem_flatMap]
                      exact ⟨k, List.mem_range.2 hkn, by rw [← hi0v, hgk]; exact List.mem_cons_self⟩
                    intro hnil
                    have := hperm.mem_iff.1 hmem
                    rw [hnil] at this; cases this
              have hne_bool : q.sending.isEmpty = false := by
                cases hqs : q.sending with
                | nil => exact absurd hqs hqne
                | cons _ _ => rfl
              simp [hbusydef, hne_bool]
            · right
              refine ⟨c.cap, by rw [heffF]; rfl, ?_⟩
              rw [hdatalen, slice_len_val]; omega
        have hupBF : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Refused .BufferFull)), out)]) i =
            handlePort ups i := fun i => by rw [handlePort_append]
        have hslots' : Udp.Host.udpSlotCount rowsI t' = c.slotCount := by
          rw [udpSlotCount_replace rowsI hs.count hcnt' (fun i _ => by simp [hsame]), hs.slots]
        refine ⟨some (.Sent (.Refused .BufferFull)), { s with rows := t' },
          .step (.send stepF (sendOf req)) (.send (.refused .bufferFull)), q,
          by simp [Udp.call, hsend],
          hstepFact,
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨href_bf, rfl⟩, rfl, rfl, rfl⟩,
          rfl, rfl, .cons rfl .nil, rfl, ?_⟩
        refine ⟨hs.config, hs.ephemeral, hcnt', hslots',
          fun p => by rw [hs.ports p]; simp [hsame], hs.nodup,
          fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2,
          hs.heldPorts, hs.errs, hs.sentBound,
          ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact row_congr (hg i si hi hsi) rfl (hupBF i),
            fun i hi hsi => by rw [hsame] at hsi; rw [hupBF]; exact hgn i hi hsi, hperm⟩,
          fun i hi => by rw [hupBF]; exact hs.far i hi, boot_same hs.boot rfl hsame, hs.bootstrapMode⟩
      · -- Queued onto row `j`: `.take` event.
        obtain ⟨j, s0, q', -, hjn, hjs0, hpush, hrow'⟩ := hbm
        set o : fictionet_interface_datagrams.IpSend Unit Unit :=
          { source := loc, destination := req.destination, protocol := PROTOCOL, tos := tos,
            hop_limit := req.ttl, dont_fragment := req.dont_fragment, options := (), payload := (),
            receiver_limit := none, initializing := false } with hodef
        have hans : answerUp (some (.Sent (.Sent o (some loc))), out)
            (.taken (sendOf req) (some (toAddress loc))) := by
          refine ⟨sendOf req, rfl, rfl, ?_, ?_, rfl⟩
          · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
          · cases h : req.ttl <;> simp [hodef, h, sendOf]
        have hup : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Sent o (some loc))), out)]) i =
            handlePort ups i := fun i => by rw [handlePort_append]
        have hsend : Udp.send (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s req =
            ok (.Sent (.Sent o (some loc)), { s with rows := t' }) := by
          unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
          cases ht' : req.tos with
          | none => simp [hracq, hrc, hs4, hs6, hsA, hsc, htos0 ht', Udp.queue_anywhere, hs.count, hloop, hodef]
          | some t => simp [hracq, hrc, hs4, hs6, hsA, hsc, htos1 t ht', Udp.queue_anywhere, hs.count, hloop, hodef]
        have h0 := hg j s0 hjn hjs0
        obtain ⟨es0, met0, pay0, hv0, hcap0, hfa0⟩ := h0.tx
        have hover0 : pay0.length + req.data.length ≤ Usize.max := by have := hv0.fitsP; omega
        obtain ⟨b, q1, hpush1, -, htrue1⟩ :=
          push_tx_view refM mutM refP mutP hM hP hv0 loc req.destination req.dst_port
            (.Outbound req.src_port sc tos req.ttl req.dont_fragment) req.data hover0
        rw [hpush, Result.ok.injEq, Prod.mk.injEq] at hpush1
        obtain ⟨rfl, rfl⟩ := hpush1
        obtain ⟨at', met', pay', hpaylen', hv', hkeep, hread⟩ := htrue1 rfl
        have hsendOf : SendOf c pay'.val ⟨loc, req.destination, req.dst_port, at', Slice.len req.data,
            .Outbound req.src_port sc tos req.ttl req.dont_fragment⟩
            (sendOf req, some (toAddress loc)) := by
          refine ⟨⟨req.src_port, sc, tos, req.ttl, req.dont_fragment, rfl, rfl, ?_, ?_, rfl,
            Or.inl ⟨fun hU => by subst hU; exact check_not_unspecified addrL c.s4 c.s6 s.addresses ⟨⟨_, hsA.1⟩, ⟨_, hsA.2⟩⟩ loc hsc, hres,
              hsok.imp id (fun ho => ⟨ho, by
                rw [(check_held_of_other addrL c.s4 c.s6 s.addresses c.addrs hsA loc req.destination ho).1,
                  Result.ok.injEq] at hsc
                exact hsc.symm⟩)⟩⟩,
            rfl, rfl, ?_, ⟨hopt_nil, rfl⟩, rfl, hssrc, hsmall_req⟩
          · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
          · cases h : req.ttl <;> simp [h, sendOf]
          · rw [hread]; rfl
        have hallow_take : ∃ o : Udp.Host.IpSend,
            Udp.Host.SendAllowed effF (sendOf req) (.sent o (some (toAddress loc))) := by
          have hipA : Udp.Host.ipAddrs (toAddress loc) (sendOf req).destination = some A := by
            dsimp only [sendOf]
            match loc, req.destination, A, hA with
            | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
            | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
          have hsfits : Udp.Host.SendFits effF (sendOf req) := hbfitv.1 rfl
          have hchkAddrs : (Udp.Host.sendCtx effF (sendOf req) A).checksumAddrs = A := by
            rw [heffF]
            cases A <;> rfl
          set outBytes : Udp.Bytes :=
            Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩
              (Udp.transmittedChecksum (Udp.computedChecksum A
                (Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩ 0)))
          have hssrc' : Udp.Host.sendSource effF (sendOf req) = some (toAddress loc) := by
            rw [heffF]; exact hssrc
          have hinitF : Udp.Host.InitializationSend effF (toAddress loc) (sendOf req).destination = false := by
            simp [Udp.Host.InitializationSend, hzeroA]
          have hsrcOk : Udp.Host.SourceOk effF (toAddress loc) (sendOf req).destination :=
            Or.inl ⟨by rw [heffF]; exact hmemA, hgrpA, hzeroA⟩
          refine ⟨{ ipv6 := !(sendOf req).destination.isV4
                    source := (toAddress loc).octets
                    destination := (sendOf req).destination.octets
                    protocol := Udp.protocolNumber.toNat
                    tos := Udp.Host.sendTos (sendOf req).tos
                    hopLimit := (sendOf req).ttl.map UInt8.toNat
                    dontFragment := (sendOf req).dontFragment
                    initializing := false
                    options := []
                    payload := outBytes },
            toAddress loc, ⟨rfl, rfl, rfl⟩, rfl, hopt_nil.symm, rfl, rfl, rfl, hinitF.symm, rfl,
            hssrc', (fun a ha => by rw [Option.some.injEq] at ha; exact ha.symm),
            hsrcOk, (by rw [heffF]; rfl), hsfits, A, hipA,
            hsfits.1.1, hsfits.1.2.1, hsfits.1.2.2, _, rfl,
            Or.inl (by rw [hchkAddrs])⟩
        have hslots' : Udp.Host.udpSlotCount rowsI t' = c.slotCount := by
          rw [udpSlotCount_replace rowsI hs.count hcnt' (fun i _ => by
            rw [hrow']; by_cases e : i = j
            · subst e; simp only [↓reduceIte]; exact ⟨fun _ => ⟨s0, hjs0⟩, fun _ => ⟨_, rfl⟩⟩
            · simp [e]), hs.slots]
        refine ⟨some (.Sent (.Sent o (some loc))), { s with rows := t' },
          .take (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req) (some (toAddress loc)),
          { q with sending := q.sending ++ [(sendOf req, some (toAddress loc))] },
          by simp [Udp.call, hsend],
          by show sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) = facts.sendFacts _ _ _; rw [hsendFacts],
          ⟨hallow_take, rfl, rfl, rfl, rfl⟩, rfl, rfl, .cons hans .nil, rfl, ?_⟩
        refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := t' } : Udp X M P R AD).rows = t' from rfl, hcnt'],
            hslots', ?_, hs.nodup, ?_, hs.heldPorts, hs.errs, hs.sentBound, ?_,
            fun i hi => by rw [hup]; exact hs.far i hi,
            boot_replace hs.boot rfl j s0 { s0 with tx := q' } hjs0 hrow' rfl rfl rfl rfl, hs.bootstrapMode⟩
        · intro p
          rw [hs.ports p]
          constructor
          · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
            by_cases e : i = j
            · subst e; rw [hjs0, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              exact ⟨i, { s0 with tx := q' }, hjn, by rw [hrow']; simp, hpi, rfl⟩
            · exact ⟨i, si, hi, by rw [hrow', ite_eq_right e]; exact hsi, hpi, rfl⟩
          · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
            rw [hrow'] at hsi
            by_cases e : i = j
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              exact ⟨i, s0, hjn, hjs0, hpi, rfl⟩
            · rw [ite_eq_right e] at hsi
              exact ⟨i, si, hi, hsi, hpi, rfl⟩
        · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
          rw [hrow'] at hs1 hs2
          by_cases e1 : i1 = j
          · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
            rw [ite_eq_right (Ne.symm hne)] at hs2
            exact hs.apart i1 i2 s0 s2 hi1 hi2 hjs0 hs2 hp1 hp2 hne
          · rw [ite_eq_right e1] at hs1
            by_cases e2 : i2 = j
            · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
              exact hs.apart i1 i2 s1 s0 hi1 hi2 hs1 hjs0 hp1 hp2 hne
            · rw [ite_eq_right e2] at hs2
              exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
        · refine ⟨fun i => if i = j.val then g i ++ [(sendOf req, some (toAddress loc))] else g i,
            fun i si hi hsi => ?_, fun i hi hsi => ?_, ?_⟩
          · rw [show ({ s with rows := t' } : Udp X M P R AD).rows = t' from rfl, hrow'] at hsi
            by_cases e : i = j
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              simp only [↓reduceIte]
              refine ⟨by rw [hup]; exact h0.handle, h0.rx, _, met', pay', hv', by rw [hpaylen']; exact hcap0, ?_⟩
              have hkeep_fa : ∀ {l1 : List Meta} {l2 : List (Udp.Host.SendRequest × Option Udp.Host.Address)},
                  List.Forall₂ (SendOf c pay0.val) l1 l2 →
                  (∀ e ∈ l1, octetsOf pay'.val e = octetsOf pay0.val e) →
                  List.Forall₂ (SendOf c pay'.val) l1 l2 := by
                intro l1 l2 hfa hk
                induction hfa with
                | nil => exact .nil
                | cons h _ ih =>
                  refine .cons ?_ (ih fun e he => hk e (List.mem_cons_of_mem _ he))
                  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
                  exact ⟨h1, h2, h3, by rw [hk _ List.mem_cons_self]; exact h4, h5, h6, h7, h8⟩
              have hfa_app : ∀ {l1 l1' : List Meta}
                  {l2 l2' : List (Udp.Host.SendRequest × Option Udp.Host.Address)},
                  List.Forall₂ (SendOf c pay'.val) l1 l2 → List.Forall₂ (SendOf c pay'.val) l1' l2' →
                  List.Forall₂ (SendOf c pay'.val) (l1 ++ l1') (l2 ++ l2') := fun h1 h2 => by
                induction h1 with
                | nil => exact h2
                | cons h _ ih => exact .cons h ih
              exact hfa_app (hkeep_fa hfa0 hkeep) (List.Forall₂.cons hsendOf .nil)
            · have hev : i.val ≠ j.val := fun ev => e (UScalar.eq_of_val_eq ev)
              rw [ite_eq_right e] at hsi
              simp only [hev, ↓reduceIte]
              exact row_congr (hg i si hi hsi) rfl (hup i)
          · rw [show ({ s with rows := t' } : Udp X M P R AD).rows = t' from rfl, hrow'] at hsi
            by_cases e : i = j
            · rw [ite_eq_left e] at hsi; simp at hsi
            · have hev : i.val ≠ j.val := fun ev => e (UScalar.eq_of_val_eq ev)
              rw [ite_eq_right e] at hsi
              simp only [hev, ↓reduceIte]
              obtain ⟨h1, h2⟩ := hgn i hi hsi
              exact ⟨h1, by rw [hup]; exact h2⟩
          · exact (perm_flatMap_set g n.val j.val (sendOf req, some (toAddress loc)) hjn).trans
              (hperm.append_right _)


/-! ## ICMP error reports -/

theorem four_total (p : Slice U8) (k : Usize) (hk : k.val + 4 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.four p k = ok a ∧
      a.val = if k.val + 4 ≤ p.length then (p.val.drop k.val).take 4 else List.replicate 4 0#u8 := by
  by_cases hle : k.val + 4 ≤ p.length
  · obtain ⟨a, ha, hav⟩ := four_spec p k hle
    exact ⟨a, ha, by simp [hle, hav]⟩
  · obtain ⟨i, hi, hiv⟩ := add_ok k 4#usize hk
    have hgt : p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    refine ⟨Std.Array.repeat 4#usize 0#u8, ?_, by simp [hle, Std.Array.repeat]⟩
    unfold fictionet_interface_datagrams.four
    simp [hi, hgt]

theorem sixteen_loop_spec (p : Slice U8) (at' : Usize) (h16 : at'.val + 16 ≤ p.length) :
    ∀ (k : Nat) (i : Usize) (out : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → out.val[j]? = p.val[at'.val + j]?) →
      ∃ a, fictionet_interface_datagrams.sixteen_loop p at' out i = ok a ∧
        a.val = (p.val.drop at'.val).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i out hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨out, by rw [fictionet_interface_datagrams.sixteen_loop]; simp [hlt], ?_⟩
    apply List.ext_getElem
    · simp; simp only [Slice.length] at h16; omega
    · intro j hj1 hj2
      have hj : j < 16 := by simp at hj1; exact hj1
      have hp := hprev j (by omega)
      have hlen : at'.val + j < p.val.length := by simp only [Slice.length] at h16; omega
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
      simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i out hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    have hpmx := p.property
    obtain ⟨i1, hi1, hi1v⟩ := add_ok at' i (by simp only [Slice.length] at h16; scalar_tac)
    have hi1lt : i1.val < p.length := by omega
    have hidx := index_ok p i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec out i (p.val[i1.val]'hi1lt)
      (by show i.val < out.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < out.val.length := by simp; omega
        have hlen2 : at'.val + i.val < p.val.length := by simp only [Slice.length] at h16; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1; simp only [hi1v]
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [fictionet_interface_datagrams.sixteen_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem sixteen_total (p : Slice U8) (k : Usize) (hk : k.val + 16 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.sixteen p k = ok a ∧
      a.val = if k.val + 16 ≤ p.length then (p.val.drop k.val).take 16 else List.replicate 16 0#u8 := by
  obtain ⟨i, hi, hiv⟩ := add_ok k 16#usize hk
  by_cases hle : k.val + 16 ≤ p.length
  · have hng : ¬ p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    obtain ⟨a, ha, hav⟩ := sixteen_loop_spec p k hle 16 0#usize (Std.Array.repeat 16#usize 0#u8)
      rfl (by simp) (fun j hj => by simp at hj)
    refine ⟨a, ?_, by simp [hle, hav]⟩
    unfold fictionet_interface_datagrams.sixteen
    simp [hi, hng, ha]
  · have hgt : p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    refine ⟨Std.Array.repeat 16#usize 0#u8, ?_, by simp [hle, Std.Array.repeat]⟩
    unfold fictionet_interface_datagrams.sixteen
    simp [hi, hgt]

theorem datagram_octet_total (p : Slice U8) (k : Usize) :
    fictionet_interface_datagrams.octet p k = ok (p.val.getD k.val 0#u8) := by
  unfold fictionet_interface_datagrams.octet
  by_cases hk : k.val < p.length
  · have hlt : k < Slice.len p := by have := slice_len_val p; scalar_tac
    simp only [hlt, ↓reduceIte, index_ok p k hk, Result.ok.injEq]
    have hkv : k.val < p.val.length := hk
    simp [List.getD, List.getElem?_eq_getElem hkv]
  · have hlt : ¬ k < Slice.len p := by have := slice_len_val p; scalar_tac
    simp only [hlt, ↓reduceIte, Result.ok.injEq]
    have hkv : p.val.length ≤ k.val := by show p.length ≤ k.val; omega
    simp [List.getD, List.getElem?_eq_none hkv]

theorem datagram_octet_sat_total (p : Slice U8) (s : U32) (k : Usize) :
    fictionet_interface_datagrams.octet p
      (core.num.Usize.saturating_add (UScalar.cast .Usize s) k) =
    ok (p.val.getD (s.val + k.val) 0#u8) := by
  rw [datagram_octet_total]
  congr 1
  have hcast : (UScalar.cast .Usize s).val = s.val := U32.cast_Usize_val_eq s
  have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize s) k).val =
      min (UScalar.max .Usize) (s.val + k.val) := by
    rw [core.num.Usize.saturating_add_val_eq, hcast]
  rw [hsat]
  have hp : p.val.length ≤ UScalar.max .Usize := by have := p.property; scalar_tac
  by_cases hlt : s.val + k.val < p.val.length
  · rw [Nat.min_eq_right (by omega)]
  · have hge1 : p.val.length ≤ s.val + k.val := by omega
    have hge2 : p.val.length ≤ min (UScalar.max .Usize) (s.val + k.val) := by omega
    simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

theorem within_total (p : Slice U8) (s e : Usize) :
    ∃ r, fictionet_interface_datagrams.within p s e = ok r ∧
      r.val = if s.val ≤ e.val ∧ e.val ≤ p.length then p.val.slice s.val e.val else [] := by
  unfold fictionet_interface_datagrams.within
  by_cases h : s.val ≤ e.val ∧ e.val ≤ p.length
  · have hn1 : ¬ (s > e) := by
      intro hc; have : e.val < s.val := hc; omega
    have hn2 : ¬ (e > Slice.len p) := by
      intro hc; have : (Slice.len p).val < e.val := hc; rw [slice_len_val] at this; omega
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        ({ start := s, «end» := e } : core.ops.range.Range Usize) p h.1 h.2)
    refine ⟨t, ?_, by rw [htv]; simp [h]⟩
    simp only [hn1, hn2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      Slice.index_SliceIndexRangeUsizeSliceInst, ht]
  · have hor : ((s > e) || (e > Slice.len p)) = true := by
      have := slice_len_val p
      by_cases h1 : s.val ≤ e.val
      · have h2 : p.length < e.val := by omega
        have : e > Slice.len p := by scalar_tac
        simp [this]
      · have : s > e := by scalar_tac
        simp [this]
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) p (by simp))
    refine ⟨t, ?_, by simp [h, htv, List.slice]⟩
    simp only [hor, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, ht]

theorem errored_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.header e = ok r ∧
      r.val = if e.start.val ≤ e.packet.length then e.packet.val.slice 0 e.start.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.header
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet 0#usize (UScalar.cast .Usize e.start)
  refine ⟨r, hr, ?_⟩
  rw [hrv, U32.cast_Usize_val_eq]
  simp

theorem errored_bytes_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok r ∧
      r.val = if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.start.val e.end.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.bytes
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet (UScalar.cast .Usize e.start) (UScalar.cast .Usize e.end)
  refine ⟨r, hr, ?_⟩
  rw [hrv, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_original_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok r ∧
      r.val = if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
        e.packet.val.slice (e.start.val + 8) e.upper.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.original_header
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet
    (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
    (UScalar.cast .Usize e.upper)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  have hs : (UScalar.cast .Usize e.start).val = e.start.val := U32.cast_Usize_val_eq _
  have hu : (UScalar.cast .Usize e.upper).val = e.upper.val := U32.cast_Usize_val_eq _
  have h8 : (8#usize).val = 8 := rfl
  have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize).val =
      min (UScalar.max .Usize) (e.start.val + 8) := by
    rw [core.num.Usize.saturating_add_val_eq, hs, h8]
  rw [hsat, hu]
  have hu_le : e.upper.val ≤ UScalar.max .Usize := by
    have := e.upper.hBounds
    have hmx : 4294967295 ≤ UScalar.max .Usize := by scalar_tac
    simp only [UScalarTy.numBits] at this
    omega
  by_cases hle : e.start.val + 8 ≤ UScalar.max .Usize
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (by omega)]
    have hnot : ¬ (e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length) := by omega
    rw [ite_eq_right hnot]
    split
    · rename_i hcond
      have heq : UScalar.max .Usize = e.upper.val := by omega
      rw [heq]
      simp [List.slice]
    · rfl

theorem errored_quoted_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok r ∧
      r.val = if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.upper.val e.end.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.quoted
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet (UScalar.cast .Usize e.upper) (UScalar.cast .Usize e.end)
  refine ⟨r, hr, ?_⟩
  rw [hrv, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_ipv6_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e =
      ok (decide ((e.packet.val.getD (if e.start = 0#u32 then 8 else 0) 0#u8).val / 16 = 6)) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6
    fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
  have hsh : ∀ b : U8, ∃ sh, b >>> 4#i32 = ok sh ∧
      (decide (sh = 6#u8) = decide (b.val / 16 = 6)) := by
    intro b
    obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32
      (by decide) (by decide))
    refine ⟨sh, hsh, ?_⟩
    have hiff : sh = 6#u8 ↔ b.val / 16 = 6 := by
      constructor
      · intro eq; rw [eq] at hshv; rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hshv
        simpa using hshv.symm
      · intro eq; apply UScalar.eq_of_val_eq
        rw [hshv, show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow]; exact eq
    by_cases h : b.val / 16 = 6
    · rw [decide_eq_true (hiff.2 h), decide_eq_true h]
    · rw [decide_eq_false (fun h' => h (hiff.1 h')), decide_eq_false h]
  by_cases h0 : e.start = 0#u32
  · simp only [h0, ↓reduceIte, bind_ok, datagram_octet_total]
    obtain ⟨sh, hsh, hsheq⟩ := hsh (e.packet.val.getD 8 0#u8)
    rw [show (8#usize).val = 8 from rfl, hsh, bind_ok, hsheq]
  · simp only [h0, ↓reduceIte, bind_ok, datagram_octet_total]
    obtain ⟨sh, hsh, hsheq⟩ := hsh (e.packet.val.getD 0 0#u8)
    rw [show (0#usize).val = 0 from rfl, hsh, bind_ok, hsheq]

theorem errored_source_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.source e = ok a ∧
      (match a with | .V4 _ => false | .V6 _ => true) = v6 ∧
      addrOcts a = if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0 := by
  dsimp only
  set hdrAt : Nat := if e.start = 0#u32 then 8 else 0 with hhdrAt
  set v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  by_cases h0 : e.start = 0#u32
  · have hha : hdrAt = 8 := by simp [hhdrAt, h0]
    cases hv6 : v6
    · obtain ⟨i12, hi12, hi12v⟩ := add_ok 8#usize 12#usize (by scalar_tac)
      have hi12eq : i12 = 20#usize := UScalar.eq_of_val_eq (by simpa using hi12v)
      subst hi12eq
      obtain ⟨a, ha, hav⟩ := four_total e.packet 20#usize (by scalar_tac)
      refine ⟨.V4 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi12, ha]
      · simp only [addrOcts, hav, hha, Bool.false_eq_true, ↓reduceIte]
        by_cases h : 24 ≤ e.packet.length <;> simp [h]
    · obtain ⟨i8, hi8, hi8v⟩ := add_ok 8#usize 8#usize (by scalar_tac)
      have hi8eq : i8 = 16#usize := UScalar.eq_of_val_eq (by simpa using hi8v)
      subst hi8eq
      obtain ⟨a, ha, hav⟩ := sixteen_total e.packet 16#usize (by scalar_tac)
      refine ⟨.V6 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi8, ha]
      · simp only [addrOcts, hav, hha, ↓reduceIte]
        by_cases h : 32 ≤ e.packet.length <;> simp [h]
  · have hha : hdrAt = 0 := by simp [hhdrAt, h0]
    cases hv6 : v6
    · obtain ⟨i12, hi12, hi12v⟩ := add_ok 0#usize 12#usize (by scalar_tac)
      have hi12eq : i12 = 12#usize := UScalar.eq_of_val_eq (by simpa using hi12v)
      subst hi12eq
      obtain ⟨a, ha, hav⟩ := four_total e.packet 12#usize (by scalar_tac)
      refine ⟨.V4 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi12, ha]
      · simp only [addrOcts, hav, hha, Bool.false_eq_true, ↓reduceIte]
        by_cases h : 16 ≤ e.packet.length <;> simp [h]
    · obtain ⟨i8, hi8, hi8v⟩ := add_ok 0#usize 8#usize (by scalar_tac)
      have hi8eq : i8 = 8#usize := UScalar.eq_of_val_eq (by simpa using hi8v)
      subst hi8eq
      obtain ⟨a, ha, hav⟩ := sixteen_total e.packet 8#usize (by scalar_tac)
      refine ⟨.V6 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi8, ha]
      · simp only [addrOcts, hav, hha, ↓reduceIte]
        by_cases h : 24 ≤ e.packet.length <;> simp [h]

theorem errored_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    let src : Udp.Bytes :=
      if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.destination e = ok a ∧
      addrOcts a = if e.start = 0#u32 then src
        else if v6 then
          if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
        else
          if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0 := by
  dsimp only
  set hdrAt : Nat := if e.start = 0#u32 then 8 else 0 with hhdrAt
  set v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  by_cases h0 : e.start = 0#u32
  · obtain ⟨a, ha, -, haoct⟩ := errored_source_total e
    refine ⟨a, ?_, by simp only [h0, ↓reduceIte]; exact haoct⟩
    unfold fictionet_interface_datagrams.ErroredSharedASliceU8.destination
    simp [h0, ha]
  · cases hv6 : v6
    · obtain ⟨a, ha, hav⟩ := four_total e.packet 16#usize (by scalar_tac)
      refine ⟨.V4 a, ?_, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.destination
        simp [h0, hipv6, hv6, ha]
      · simp only [addrOcts, hav, h0, ↓reduceIte, Bool.false_eq_true]
        by_cases h : 20 ≤ e.packet.length <;> simp [h]
    · obtain ⟨a, ha, hav⟩ := sixteen_total e.packet 24#usize (by scalar_tac)
      refine ⟨.V6 a, ?_, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.destination
        simp [h0, hipv6, hv6, ha]
      · simp only [addrOcts, hav, h0, ↓reduceIte]
        by_cases h : 40 ≤ e.packet.length <;> simp [h]

theorem errored_specific_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    let src : Udp.Bytes :=
      if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0
    let dst : Udp.Bytes :=
      if e.start = 0#u32 then src
      else if v6 then
        if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
      else
        if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0
    ∃ o, fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination e = ok o ∧
      o.map addrOcts = match e.specific with
        | .Destination => some dst
        | .Own4 a => some (octs a.val)
        | .Unknown => none
        | .Acquiring => none := by
  dsimp only
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination
  cases hsp : e.specific with
  | Destination =>
    obtain ⟨a, ha, haoct⟩ := errored_destination_total e
    refine ⟨some a, by simp [ha], by simp [haoct]⟩
  | Own4 a => exact ⟨some (.V4 a), rfl, rfl⟩
  | Unknown => exact ⟨none, rfl, rfl⟩
  | Acquiring => exact ⟨none, rfl, rfl⟩

theorem errored_message_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.message e =
      ok { kind := e.packet.val.getD e.start.val 0#u8,
           code := e.packet.val.getD (e.start.val + 1) 0#u8,
           rest := Std.Array.make 4#usize [
             e.packet.val.getD (e.start.val + 4) 0#u8,
             e.packet.val.getD (e.start.val + 5) 0#u8,
             e.packet.val.getD (e.start.val + 6) 0#u8,
             e.packet.val.getD (e.start.val + 7) 0#u8 ] } := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.message
  simp only [lift, bind_ok]
  simp only [datagram_octet_sat_total]
  simp only [datagram_octet_total, U32.cast_Usize_val_eq, bind_ok]
  rfl

/-- An ICMP error IP hands up (`Errored`), read as `rfc/udp`'s `IcmpError`. -/
def erroredOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Udp.Host.IcmpError Msg :=
  let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
  let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
  let src : Udp.Bytes :=
    if v6 then
      if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
      else List.replicate 16 0
    else
      if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
      else List.replicate 4 0
  let dst : Udp.Bytes :=
    if e.start = 0#u32 then src
    else if v6 then
      if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
    else
      if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0
  let sd : Option Udp.Bytes :=
    match e.specific with
    | .Destination => some dst
    | .Own4 a => some (octs a.val)
    | .Unknown | .Acquiring => none
  let hdr : Udp.Bytes :=
    if e.start.val ≤ e.packet.length then octs (e.packet.val.slice 0 e.start.val) else []
  let bytes : Udp.Bytes :=
    if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
      octs (e.packet.val.slice e.start.val e.end.val)
    else []
  let orig : Udp.Bytes :=
    if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      octs (e.packet.val.slice (e.start.val + 8) e.upper.val)
    else []
  let quoted : Udp.Bytes :=
    if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
      octs (e.packet.val.slice e.upper.val e.end.val)
    else []
  let msg : Msg :=
    { kind := e.packet.val.getD e.start.val 0#u8
      code := e.packet.val.getD (e.start.val + 1) 0#u8
      rest := Std.Array.make 4#usize [
        e.packet.val.getD (e.start.val + 4) 0#u8,
        e.packet.val.getD (e.start.val + 5) 0#u8,
        e.packet.val.getD (e.start.val + 6) 0#u8,
        e.packet.val.getD (e.start.val + 7) 0#u8 ] }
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
    message := msg }

/-- An ICMP error UDP hands up (`TransportError`), read as `rfc/udp`'s `IcmpError`. -/
def icmpOf (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    Udp.Host.IcmpError Msg where
  control :=
    { ipv6 := match e.control.source with | .V4 _ => false | .V6 _ => true
      source := addrOcts e.control.source
      destination := addrOcts e.control.destination
      hopLimit := e.control.hop_limit.val
      fragmentHeader := e.control.fragment_header
      header := octs e.control.header.val
      specDest := e.control.spec_dest.map addrOcts
      bytes := octs e.control.bytes.val }
  protocol := e.protocol.val
  originalHeader := octs e.original_header.val
  quoted := octs e.quoted.val
  message := e.message

theorem quoted_source_loop_spec (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∀ (k : Nat) (i : Usize) (a : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → a.val[j]? = h.val[8 + j]?) →
      ∃ a', quoted_source_loop h a i = ok a' ∧ a'.val = (h.val.drop 8).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i a hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨a, ?_, ?_⟩
    · rw [quoted_source_loop]; simp [hlt]
    · apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 8 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i a hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok 8#usize i (by scalar_tac)
    have hi1v' : i1.val = 8 + i.val := by simpa using hi1v
    have hi1lt : i1.val < h.length := by omega
    have hidx := index_ok h i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[i1.val]'hi1lt)
      (by show i.val < a.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 8 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hi1v']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [quoted_source_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem quoted_source_spec (v4 : Bool) (h : Slice U8) :
    ∃ o, quoted_source v4 h = ok o ∧
      match o with
      | none => Udp.Host.quotedAddrs v4 (octs h.val) = none
      | some src => ∃ q, Udp.Host.quotedAddrs v4 (octs h.val) = some q ∧
          q.src = addrOcts src ∧ q.isV6 = !v4 ∧
          (v4 = true → ∃ a, src = .V4 a) ∧ (v4 = false → ∃ a, src = .V6 a) := by
  cases v4
  · by_cases h40 : 40 ≤ h.length
    · have h40v : 40 ≤ h.val.length := h40
      have hlt : ¬ Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      obtain ⟨a', hloop, ha'v⟩ := quoted_source_loop_spec h h40 16 0#usize
        (Std.Array.repeat 16#usize 0#u8) rfl (by simp) (fun j hj => by simp at hj)
      have hlen : 40 ≤ (octs h.val).length := by rw [octs_length]; exact h40
      refine ⟨some (.V6 a'), ?_,
        .v6 (((octs h.val).drop 8).take 16) (((octs h.val).drop 24).take 16)
          (by simp; omega) (by simp; omega), ?_, ?_, rfl, (fun c => by cases c), fun _ => ⟨a', rfl⟩⟩
      · unfold quoted_source; simp [hlt, hloop]
      · simp [Udp.Host.quotedAddrs, h40v]
      · simp only [Udp.IpAddrs.src, addrOcts, ha'v, List.map_take, List.map_drop]
    · have h40v : ¬ 40 ≤ h.val.length := h40
      have hlt : Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      refine ⟨none, ?_, by simp [Udp.Host.quotedAddrs, h40v]⟩
      unfold quoted_source; simp [hlt]
  · by_cases h20 : 20 ≤ h.length
    · have h20v : 20 ≤ h.val.length := h20
      have hlt : ¬ Slice.len h < 20#usize := by
        have := slice_len_val h; scalar_tac
      have h12 : (12#usize).val < h.length := by show 12 < h.length; omega
      have h13 : (13#usize).val < h.length := by show 13 < h.length; omega
      have h14 : (14#usize).val < h.length := by show 14 < h.length; omega
      have h15 : (15#usize).val < h.length := by show 15 < h.length; omega
      set a4 : Std.Array U8 4#usize :=
        Std.Array.make 4#usize [h.val[12]'h12, h.val[13]'h13, h.val[14]'h14, h.val[15]'h15] (by simp)
      refine ⟨some (.V4 a4), ?_,
        .v4 (((octs h.val).drop 12).take 4) (((octs h.val).drop 16).take 4)
          (by simp; omega) (by simp; omega), ?_, ?_, rfl, fun _ => ⟨a4, rfl⟩, (fun c => by cases c)⟩
      · unfold quoted_source
        simp [hlt, index_ok h 12#usize h12, index_ok h 13#usize h13,
          index_ok h 14#usize h14, index_ok h 15#usize h15, a4]
      · simp [Udp.Host.quotedAddrs, h20v]
      · simp only [Udp.IpAddrs.src, addrOcts, a4, Std.Array.make, List.map_take, List.map_drop]
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop]
          have hj4 : j < 4 := by simpa using hj2
          rcases j with _ | _ | _ | _ | j
          · simp
          · simp
          · simp
          · simp
          · omega
    · have h20v : ¬ 20 ≤ h.val.length := h20
      have hlt : Slice.len h < 20#usize := by
        have := slice_len_val h; scalar_tac
      refine ⟨none, ?_, by simp [Udp.Host.quotedAddrs, h20v]⟩
      unfold quoted_source; simp [hlt]

theorem quoted_destination_loop_spec (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∀ (k : Nat) (i : Usize) (a : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → a.val[j]? = h.val[24 + j]?) →
      ∃ a', quoted_destination_loop h a i = ok a' ∧ a'.val = (h.val.drop 24).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i a hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨a, ?_, ?_⟩
    · rw [quoted_destination_loop]; simp [hlt]
    · apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 24 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i a hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok 24#usize i (by scalar_tac)
    have hi1v' : i1.val = 24 + i.val := by simpa using hi1v
    have hi1lt : i1.val < h.length := by omega
    have hidx := index_ok h i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[i1.val]'hi1lt)
      (by show i.val < a.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 24 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hi1v']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [quoted_destination_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem quoted_destination_spec (v4 : Bool) (h : Slice U8) {q : Udp.IpAddrs}
    (hq : Udp.Host.quotedAddrs v4 (octs h.val) = some q) :
    ∃ dst, quoted_destination v4 h = ok (some dst) ∧ q.dst = addrOcts dst := by
  cases v4
  · have h40 : 40 ≤ h.length := by
      simp only [Udp.Host.quotedAddrs, Bool.false_eq_true, ↓reduceIte, octs_length] at hq
      split at hq
      · assumption
      · cases hq
    have h40v : 40 ≤ h.val.length := h40
    have hlt : ¬ Slice.len h < 40#usize := by have := slice_len_val h; scalar_tac
    obtain ⟨a', hloop, ha'v⟩ := quoted_destination_loop_spec h h40 16 0#usize
      (Std.Array.repeat 16#usize 0#u8) rfl (by simp) (fun j hj => by simp at hj)
    simp only [Udp.Host.quotedAddrs, Bool.false_eq_true, ↓reduceIte, octs_length, h40v, ↓reduceDIte,
      Option.some.injEq] at hq
    subst hq
    refine ⟨.V6 a', by unfold quoted_destination; simp [hlt, hloop], ?_⟩
    simp only [Udp.IpAddrs.dst, addrOcts, ha'v, List.map_take, List.map_drop]
  · have h20 : 20 ≤ h.length := by
      simp only [Udp.Host.quotedAddrs, ↓reduceIte, octs_length] at hq
      split at hq
      · assumption
      · cases hq
    have h20v : 20 ≤ h.val.length := h20
    have hlt : ¬ Slice.len h < 20#usize := by have := slice_len_val h; scalar_tac
    have h16 : (16#usize).val < h.length := by show 16 < h.length; omega
    have h17 : (17#usize).val < h.length := by show 17 < h.length; omega
    have h18 : (18#usize).val < h.length := by show 18 < h.length; omega
    have h19 : (19#usize).val < h.length := by show 19 < h.length; omega
    set a4 : Std.Array U8 4#usize :=
      Std.Array.make 4#usize [h.val[16]'h16, h.val[17]'h17, h.val[18]'h18, h.val[19]'h19] (by simp)
    simp only [Udp.Host.quotedAddrs, ↓reduceIte, octs_length, h20v, ↓reduceDIte,
      Option.some.injEq] at hq
    subst hq
    refine ⟨.V4 a4, by unfold quoted_destination; simp [hlt, index_ok h 16#usize h16,
      index_ok h 17#usize h17, index_ok h 18#usize h18, index_ok h 19#usize h19, a4], ?_⟩
    simp only [Udp.IpAddrs.dst, addrOcts, a4, Std.Array.make, List.map_take, List.map_drop]
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_drop]
      have hj4 : j < 4 := by simpa using hj2
      rcases j with _ | _ | _ | _ | j <;> first | (simp; done) | omega

theorem zero_checksum_spec (q : Slice U8) :
    zero_checksum q = ok (match octs q.val with
      | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
      | _ => false) := by
  by_cases h8 : 8 ≤ q.length
  · have h8v : 8 ≤ q.val.length := h8
    have hlt : ¬ Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hq⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, q.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
      generalize q.val = l at h8v
      rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at h8v; done)
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
    have h6 : Slice.index_usize q 6#usize = ok b6 := by
      rw [index_ok q 6#usize (by show 6 < q.length; omega)]; simp [hq]
    have h7 : Slice.index_usize q 7#usize = ok b7 := by
      rw [index_ok q 7#usize (by show 7 < q.length; omega)]; simp [hq]
    unfold zero_checksum
    simp only [hlt, ↓reduceIte, h6, bind_ok, h7, hq, List.map_cons, Result.ok.injEq]
    have hz : ∀ b : U8, decide (b = 0#u8) = ((⟨b.bv⟩ : UInt8) == 0) := fun b => by
      by_cases h : b = 0#u8
      · subst h; rfl
      · have hne : (⟨b.bv⟩ : UInt8) ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by
          have := congrArg UInt8.toNat e; simpa [UInt8.toNat] using this))
        simp [h, hne]
    simp [hz]
  · have h8v : ¬ 8 ≤ q.val.length := h8
    have hlt : Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    unfold zero_checksum
    simp only [hlt, ↓reduceIte, Result.ok.injEq]
    generalize hl : q.val = l
    rw [hl] at h8v
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals try rfl
    simp at h8v

theorem sender_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16)
    (n : Usize) (hR : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ r, Udp.sender_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          t port source destination dst_port n at' = ok r ∧
        match r with
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → ∀ sj,
            rowsI.row t j = ok (some sj) →
            ¬ (sj.port = port ∧ port ≠ 0#u16 ∧ bound_to sj.address source = ok true ∧
              matches_remote sj.remote destination dst_port = ok true)
        | some j => at'.val ≤ j.val ∧ j.val < n.val ∧ ∃ sj,
            rowsI.row t j = ok (some sj) ∧ sj.port = port ∧ port ≠ 0#u16 ∧
            bound_to sj.address source = ok true ∧
            matches_remote sj.remote destination dst_port = ok true := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨none, by rw [Udp.sender_loop]; simp [hlt], fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s0
    · obtain ⟨r, hr, hrm⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by rw [Udp.sender_loop]; simp [hlt, hro, hat1, hr], ?_⟩
      rcases r with _ | j
      · intro j hj1 hj2 sj hsj
        by_cases e : j = at'
        · subst e; rw [hro] at hsj; simp at hsj
        · exact hrm j (by have : j.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hj2 sj hsj
      · obtain ⟨h1, h2, h3⟩ := hrm
        exact ⟨by omega, h2, h3⟩
    · obtain ⟨b, hb, -⟩ := bound_to_spec s0.address source
      obtain ⟨b1, hb1, -⟩ := matches_remote_spec s0.remote destination dst_port
      by_cases hhit : (((s0.port = port) && (port != 0#u16)) && b) && b1 = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hhit
        obtain ⟨⟨⟨hp, h0⟩, rfl⟩, rfl⟩ := hhit
        refine ⟨some at', ?_, le_refl _, hltv, s0, hro, hp, h0, hb, hb1⟩
        rw [Udp.sender_loop]
        simp [hlt, hro, hb, hb1, hp, h0]
      · have hhitF : ((((s0.port = port) && (port != 0#u16)) && b) && b1) = false := by simpa using hhit
        obtain ⟨r, hr, hrm⟩ := ih at1 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [Udp.sender_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hb, hb1, hhitF, Bool.false_eq_true, hat1, hr]
        · rcases r with _ | j
          · intro j hj1 hj2 sj hsj hmatch
            by_cases e : j = at'
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              obtain ⟨hp, h0, hbt, hmr⟩ := hmatch
              rw [hb, Result.ok.injEq] at hbt; subst hbt
              rw [hb1, Result.ok.injEq] at hmr; subst hmr
              simp [hp, h0] at hhitF
            · exact hrm j (by have : j.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hj2 sj hsj hmatch
          · obtain ⟨h1, h2, h3⟩ := hrm
            exact ⟨by omega, h2, h3⟩

/-- An ICMP error IP hands up is `rfc/udp`'s `Step` on `.icmp` (with
`sendTunnelPorts = Udp.noTunnelPorts`) and leaves the layer's state unchanged
(`Sim` preserved). -/
theorem report_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ a, Udp.report (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s e = ok a ∧
      ∃ r, Udp.Host.Step (Message := Msg) q.host
          (.icmp (hostAddressesOf c) Udp.noTunnelPorts (erroredOf e)) (.icmp r) q.host ∧
        match a with
        | .Done => r = .discarded false
        | .Up (.Icmp _ rp e') => icmpOf e' = erroredOf e ∧ r = .passedUp (portOfRec rp) (erroredOf e)
        | _ => False := by
  by_cases hproto : e.protocol = PROTOCOL
  swap
  · refine ⟨.Done, by unfold Udp.report; simp [hproto], .discarded false,
      ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    rintro p _ ⟨hp, -⟩
    have hpv : e.protocol.val = PROTOCOL.val := by
      simpa [erroredOf, Udp.protocolNumber, PROTOCOL] using hp
    exact hproto (UScalar.eq_of_val_eq hpv)
  have hprot17 : (erroredOf e).protocol = Udp.protocolNumber.toNat := by
    simp [erroredOf, hproto, PROTOCOL, Udp.protocolNumber]
  obtain ⟨header, hhdr, hhdrv⟩ := errored_header_total e
  obtain ⟨bytes, hbytes, hbytesv⟩ := errored_bytes_total e
  obtain ⟨original, horig_s, horig_sv⟩ := errored_original_header_total e
  obtain ⟨quoted, hquoted, hquotedv⟩ := errored_quoted_total e
  set v6 : Bool := decide ((e.packet.val.getD (if e.start = 0#u32 then 8 else 0) 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  set v4 : Bool := !v6 with hv4def
  have hisv4 : (erroredOf e).isV4 = v4 := by
    simp [hv4def, hv6def, erroredOf, Udp.Host.IcmpError.isV4]
  have hbytes_eq : (erroredOf e).control.bytes = octs bytes.val := by
    simp only [erroredOf, hbytesv]; split <;> rfl
  have horig_eq : (erroredOf e).originalHeader = octs original.val := by
    simp only [erroredOf, horig_sv]; split <;> rfl
  have hquoted_eq : (erroredOf e).quoted = octs quoted.val := by
    simp only [erroredOf, hquotedv]; split <;> rfl
  have hoct := octet0_spec bytes
  have htype : (erroredOf e).type = ⟨(bytes.val.headD 0#u8).bv⟩ := by
    simp only [Udp.Host.IcmpError.type, hbytes_eq]
    cases bytes.val with
    | nil => rfl
    | cons b _ => rfl
  have hsq : (v4 && (bytes.val.headD 0#u8 = 4#u8)) =
      Udp.Host.sourceQuench (erroredOf e).isV4 (erroredOf e).type := by
    rw [hisv4, htype, Udp.Host.sourceQuench]
    congr 1
    by_cases h4 : bytes.val.headD 0#u8 = 4#u8
    · rw [h4]; rfl
    · have hne : (⟨(bytes.val.headD 0#u8).bv⟩ : UInt8) ≠ 4 := fun eq => h4 (UScalar.eq_of_val_eq (by
        have := congrArg UInt8.toNat eq; simpa [UInt8.toNat] using this))
      rw [decide_eq_false h4, beq_eq_false_iff_ne.2 hne]
  by_cases hq4 : (v4 && (bytes.val.headD 0#u8 = 4#u8)) = true
  · refine ⟨.Done, ?_, .discarded false, ⟨Or.inl (by rw [← hsq]; exact hq4), rfl⟩, rfl⟩
    unfold Udp.report
    cases hv6 : v6
    · simp only [hv4def, hv6, Bool.not_false, Bool.true_and, decide_eq_true_eq] at hq4
      have hq4v : ((bytes.val.head?).getD 0#u8).val = 4 := by
        cases h : bytes.val <;> simp [h] at hq4 ⊢; rw [hq4]; rfl
      simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4v]
    · simp [hv4def, hv6] at hq4
  have hq4F : (v4 && (bytes.val.headD 0#u8 = 4#u8)) = false := by simpa using hq4
  have hsqF : Udp.Host.sourceQuench (erroredOf e).isV4 (erroredOf e).type = false := by rw [← hsq]; exact hq4F
  obtain ⟨osrc, hqsrc, hqsrcm⟩ := quoted_source_spec v4 original
  rcases osrc with _ | source
  · refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      cases hv6 : v6
      · have hv4e : v4 = true := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc]
      · have hv4e : v4 = false := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc]
    · rintro p _ ⟨-, _, _, orig, -, -, horig, -⟩
      rw [Udp.Host.IcmpError.original, hisv4, horig_eq] at horig
      rw [hqsrcm] at horig; cases horig
  obtain ⟨orig, horig, hsrcOct, hisv6, hv4src, hv6src⟩ := hqsrcm
  have horig_e : (erroredOf e).original = some orig := by
    rw [Udp.Host.IcmpError.original, hisv4, horig_eq]; exact horig
  obtain ⟨destination, hqdst, hdstOct⟩ := quoted_destination_spec v4 original horig
  obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hcfg
    hs.config.1 hs.config.2.1 hs.config.2.2.2.2.1 source
  have hown_oct : bown = true ↔ orig.src ∈ (hostAddressesOf c).map Udp.Host.Address.octets := by
    rw [hownv, hsrcOct, ← toAddress_octets' source]
    constructor
    · intro h; exact List.mem_map.2 ⟨toAddress source, h, rfl⟩
    · intro h
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 h
      have : a = toAddress source := by
        cases a with
        | v4 bs h4 =>
          cases source with
          | V4 u => simp only [toAddress, Udp.Host.Address.octets] at hae ⊢; subst hae; rfl
          | V6 u =>
            simp only [toAddress, Udp.Host.Address.octets] at hae
            have hl := congrArg List.length hae
            have hu : u.val.length = 16 := u.property
            rw [h4, octs_length, hu] at hl; omega
        | v6 bs h16 =>
          cases source with
          | V4 u =>
            simp only [toAddress, Udp.Host.Address.octets] at hae
            have hl := congrArg List.length hae
            have hu : u.val.length = 4 := u.property
            rw [h16, octs_length, hu] at hl; omega
          | V6 u => simp only [toAddress, Udp.Host.Address.octets] at hae ⊢; subst hae; rfl
      subst this; exact ha
  cases bown
  · refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      cases hv6 : v6
      · have hv4e : v4 = true := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc hqdst
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc, hqdst, hown]
      · have hv4e : v4 = false := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc hqdst
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc, hqdst, hown]
    · rintro p _ ⟨-, _, _, orig', -, -, horig', hmem', -⟩
      rw [horig_e, Option.some.injEq] at horig'; subst horig'
      have := hown_oct.2 hmem'; cases this
  have hsrcMem : orig.src ∈ (hostAddressesOf c).map Udp.Host.Address.octets := hown_oct.1 rfl
  by_cases h4 : quoted.length < 4
  · have h4v : quoted.val.length < 4 := h4
    refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      cases hv6 : v6
      · have hv4e : v4 = true := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc hqdst
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc, hqdst, hown, h4v]
      · have hv4e : v4 = false := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc hqdst
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc, hqdst, hown, h4v]
    · rintro p _ ⟨-, sp, dp, _, hports, -⟩
      simp only [Udp.Host.IcmpError.ports, hquoted_eq] at hports
      have h4v : quoted.val.length < 4 := h4
      generalize quoted.val = l at h4v hports
      rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      all_goals try (simp at hports; done)
      simp at h4v; omega
  have hge4 : 4 ≤ quoted.val.length := by show 4 ≤ quoted.length; omega
  have hlt4F : ¬ Slice.len quoted < 4#usize := by have := slice_len_val quoted; scalar_tac
  obtain ⟨q0, q1, q2, q3, qrest, hqv⟩ : ∃ q0 q1 q2 q3 qrest, quoted.val = q0 :: q1 :: q2 :: q3 :: qrest := by
    generalize quoted.val = l at hge4
    rcases l with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, qrest⟩⟩⟩⟩
    all_goals try (simp at hge4; done)
    exact ⟨q0, q1, q2, q3, qrest, rfl⟩
  have hzc := zero_checksum_spec quoted
  have hzc_eq : (match octs quoted.val with
      | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
      | _ => false) = (erroredOf e).zeroChecksum := by
    simp only [Udp.Host.IcmpError.zeroChecksum, hquoted_eq]
    rfl
  rw [hzc_eq] at hzc
  have hi0 : Slice.index_usize quoted 0#usize = ok q0 := by
    rw [index_ok quoted 0#usize (by show 0 < quoted.length; omega)]; simp [hqv]
  have hi1 : Slice.index_usize quoted 1#usize = ok q1 := by
    rw [index_ok quoted 1#usize (by show 1 < quoted.length; omega)]; simp [hqv]
  have hi2 : Slice.index_usize quoted 2#usize = ok q2 := by
    rw [index_ok quoted 2#usize (by show 2 < quoted.length; omega)]; simp [hqv]
  have hi3 : Slice.index_usize quoted 3#usize = ok q3 := by
    rw [index_ok quoted 3#usize (by show 3 < quoted.length; omega)]; simp [hqv]
  have hq0b : (core.convert.num.FromU16U8.from q0).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z0, hz0, hz0v⟩ := shift8 _ hq0b
  rw [core.convert.num.FromU16U8.from_val_eq] at hz0v
  set src_port : U16 := z0 ||| core.convert.num.FromU16U8.from q1 with hspdef
  have hspv : src_port.val = Udp.be16 ⟨q0.bv⟩ ⟨q1.bv⟩ := by
    rw [hspdef, or_low z0 q1 q0.val hz0v, be16_val]
  have hq2b : (core.convert.num.FromU16U8.from q2).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z2, hz2, hz2v⟩ := shift8 _ hq2b
  rw [core.convert.num.FromU16U8.from_val_eq] at hz2v
  set dst_port : U16 := z2 ||| core.convert.num.FromU16U8.from q3 with hdpdef
  have hdpv : dst_port.val = Udp.be16 ⟨q2.bv⟩ ⟨q3.bv⟩ := by
    rw [hdpdef, or_low z2 q3 q2.val hz2v, be16_val]
  have heports : (erroredOf e).ports = some (src_port.val, dst_port.val) := by
    simp [Udp.Host.IcmpError.ports, hquoted_eq, hqv, hspv, hdpv]
  by_cases hblock : ((!v4) && (erroredOf e).zeroChecksum) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hblock
    obtain ⟨hv4F, hzcT⟩ := hblock
    have hv6T : v6 = true := by rw [hv4def, Bool.not_eq_false'] at hv4F; exact hv4F
    refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inr ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      rw [hv4F] at hq4F hqsrc hqdst
      simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6T, hoct, hq4F, hqsrc, hqdst, hown,
        hlt4F, hzc, hzcT]
    · intro hact
      simp only [Udp.Host.IcmpActOk, horig_e, heports, Udp.IcmpActAllowed, hisv6, hv4F, hzcT,
        Udp.IcmpQuote.Originated] at hact
      obtain ⟨-, -, -, -, -, htun⟩ := hact rfl trivial trivial
      rcases htun with htun | htun <;> exact no_tunnel _ htun
  · have hblockF : ((!v4) && (erroredOf e).zeroChecksum) = false := by simpa using hblock
    have hact : Udp.Host.IcmpActOk q.host.ports (hostAddressesOf c) Udp.noTunnelPorts (erroredOf e) := by
      simp only [Udp.Host.IcmpActOk, horig_e, heports, Udp.IcmpActAllowed, hisv6]
      intro hv4_0 hzcT _
      have hv4F : v4 = false := by cases v4 <;> simp_all
      simp [hv4F, hzcT] at hblockF
    have hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
      obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
    obtain ⟨sr, hsr, hsrm⟩ := sender_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT s.rows src_port
      source destination dst_port n hR n.val 0#usize (by simp) (by simp)
    have hsender : Udp.sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s src_port
        source destination dst_port = ok sr := by
      unfold Udp.sender; simp [hs.count, hsr]
    rcases sr with _ | at'
    · refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
      · unfold Udp.report
        cases hv6 : v6
        · have hv4e : v4 = true := by simp [hv4def, hv6]
          rw [hv4e] at hq4F hqsrc hqdst
          simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc, hqdst, hown,
            hlt4F, hzc, hi0, hi1, hi2, hi3, lift, hz0, hz2, ← hspdef, ← hdpdef, hsender]
        · have hv4e : v4 = false := by simp [hv4def, hv6]
          rw [hv4e] at hq4F hqsrc hqdst hblockF
          have hzcF : (erroredOf e).zeroChecksum = false := by simpa using hblockF
          simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hq4F, hqsrc, hqdst, hown,
            hlt4F, hzc, hzcF, hi0, hi1, hi2, hi3, lift, hz0, hz2, ← hspdef, ← hdpdef, hsender]
      · rintro p hpm ⟨-, sp, dp, orig', hp', hpp, ho', -, hpa, hprem⟩
        rw [heports, Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        rw [horig_e, Option.some.injEq] at ho'; subst ho'
        obtain ⟨i, si, hin, hsi, hsp0, rfl⟩ := (hs.ports p).1 hpm
        have hp_eq : si.port = src_port := UScalar.eq_of_val_eq hpp
        have hp_ne : src_port ≠ 0#u16 := by rw [← hp_eq]; exact hsp0
        obtain ⟨bt, hbt, hbtv⟩ := bound_to_spec si.address source
        have hbtT : bt = true := hbtv.2 (by
          rw [← hsrcOct]
          rcases hpa with hpa | hpa
          · left; cases ha : si.address <;> simp [portOfSock, ha] at hpa ⊢
          · right
            have : localOcts si.address = (portOfSock si).address.map Udp.Host.Address.octets :=
              (toAddress_octets si.address).symm
            rw [this, hpa])
        rw [hbtT] at hbt
        obtain ⟨mr, hmr, hmrv⟩ := matches_remote_spec si.remote destination dst_port
        have hmrT : mr = true := hmrv.2 (by
          rw [← hdstOct]
          cases hrem : si.remote with
          | none => simp [remoteOf]
          | some _ => simpa [portOfSock, remoteOf, hrem] using hprem)
        rw [hmrT] at hmr
        exact hsrm i (by simp) hin si hsi ⟨hp_eq, hp_ne, hbt, hmr⟩
    · obtain ⟨-, hatn, s', hs'row, hs'p, hp0, hbt, hmr⟩ := hsrm
      obtain ⟨b0, hb0, hb0v⟩ := bound_to_spec s'.address source
      rw [hbt, Result.ok.injEq] at hb0; subst hb0
      obtain ⟨b1, hb1, hb1v⟩ := matches_remote_spec s'.remote destination dst_port
      rw [hmr, Result.ok.injEq] at hb1; subst hb1
      have hs'p0 : s'.port ≠ 0#u16 := by rw [hs'p]; exact hp0
      have hpmem : portOfSock s' ∈ q.host.ports :=
        (hs.ports (portOfSock s')).2 ⟨at', s', hatn, hs'row, hs'p0, rfl⟩
      have hsent : (portOfSock s').Sent (hostAddressesOf c) (erroredOf e) := by
        refine ⟨hprot17, src_port.val, dst_port.val, orig, heports, by simp [portOfSock, hs'p],
          horig_e, hsrcMem, ?_, ?_⟩
        · rcases hb0v.1 rfl with hnone | hsome
          · left; cases ha : s'.address <;> simp [portOfSock, localOcts, ha] at hnone ⊢
          · right
            rw [hsrcOct]
            have : (portOfSock s').address.map Udp.Host.Address.octets = localOcts s'.address :=
              toAddress_octets s'.address
            rw [this, hsome]
        · rw [hdstOct]
          exact hb1v.1 rfl
      have hrp : Socket.receive_port refM mutM refP mutP s' =
          ok ⟨s'.address, s'.port, s'.remote⟩ := rfl
      obtain ⟨aSrc, haSrc, haSrcV6, haSrcOct⟩ := errored_source_total e
      obtain ⟨aDst, haDst, haDstOct⟩ := errored_destination_total e
      obtain ⟨oSd, hoSd, hoSdOct⟩ := errored_specific_destination_total e
      have hmsg := errored_message_total e
      set err' : fictionet_interface_datagrams.TransportError (Slice U8) Msg :=
        { control :=
            { source := aSrc
              destination := aDst
              hop_limit := e.hop_limit
              fragment_header := e.fragment_header
              header := header
              spec_dest := oSd
              bytes := bytes }
          protocol := e.protocol
          original_header := original
          quoted := quoted
          message :=
            { kind := e.packet.val.getD e.start.val 0#u8
              code := e.packet.val.getD (e.start.val + 1) 0#u8
              rest := Std.Array.make 4#usize [
                e.packet.val.getD (e.start.val + 4) 0#u8,
                e.packet.val.getD (e.start.val + 5) 0#u8,
                e.packet.val.getD (e.start.val + 6) 0#u8,
                e.packet.val.getD (e.start.val + 7) 0#u8 ] } } with herr'def
      have herr'_eq : icmpOf err' = erroredOf e := by
        simp only [icmpOf, erroredOf, herr'def, haSrcV6, haSrcOct, haDstOct, hoSdOct,
          hhdrv, hbytesv, horig_sv, hquotedv]
        congr 1
        · congr 1
          · split <;> rfl
          · split <;> rfl
        · split <;> rfl
        · split <;> rfl
      refine ⟨.Up (.Icmp at' ⟨s'.address, s'.port, s'.remote⟩ err'), ?_,
        .passedUp (portOfSock s') (erroredOf e), ⟨⟨rfl, hsqF, hpmem, hsent, hact⟩, rfl⟩,
        herr'_eq, rfl⟩
      unfold Udp.report
      cases hv6 : v6
      · have hv4e : v4 = true := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc hqdst
        have hne4 : bytes.val.head?.getD 0#u8 ≠ 4#u8 := by simpa using hq4F
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hne4, hqsrc, hqdst, hown,
          hge4, hzc, hi0, hi1, hi2, hi3, lift, hz0, hz2, ← hspdef, ← hdpdef, hsender, hs'row,
          haSrc, haDst, hoSd, hmsg, hrp, herr'def]
      · have hv4e : v4 = false := by simp [hv4def, hv6]
        rw [hv4e] at hq4F hqsrc hqdst hblockF
        have hzcF : (erroredOf e).zeroChecksum = false := by simpa using hblockF
        simp [hproto, hhdr, hbytes, horig_s, hquoted, hipv6, hv6, hoct, hqsrc, hqdst, hown,
          hge4, hzc, hzcF, hi0, hi1, hi2, hi3, lift, hz0, hz2, ← hspdef, ← hdpdef, hsender, hs'row,
          haSrc, haDst, hoSd, hmsg, hrp, herr'def]


/-! ## Datagram arrivals (`take` and `arrive`) -/

/-- IP's datagram record, read as `rfc/udp`'s `Arrival` for every input `dg`. -/
def arrivalOf (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Udp.Host.Arrival :=
  let v6 : Bool := decide ((dg.packet.val.headD 0#u8).val / 16 = 6)
  let src : Udp.Bytes :=
    if v6 then
      if 24 ≤ dg.packet.length then octs ((dg.packet.val.drop 8).take 16) else List.replicate 16 0
    else
      if 16 ≤ dg.packet.length then octs ((dg.packet.val.drop 12).take 4) else List.replicate 4 0
  let dst : Udp.Bytes :=
    if v6 then
      if 40 ≤ dg.packet.length then octs ((dg.packet.val.drop 24).take 16) else List.replicate 16 0
    else
      if 20 ≤ dg.packet.length then octs ((dg.packet.val.drop 16).take 4) else List.replicate 4 0
  let isGrp4 : Bool :=
    dg.directed_broadcast || decide (dst = [255, 255, 255, 255]) ||
      (decide (224 ≤ (dst.headD 0).toNat) && decide ((dst.headD 0).toNat < 240))
  let sd : Option Udp.Bytes :=
    if v6 then some dst
    else if isGrp4 then
      match dg.specific with
      | .Destination => some dst
      | .Own4 a => some (octs a.val)
      | .Unknown | .Acquiring => none
    else some dst
  let bytes : Udp.Bytes :=
    if dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length then
      octs (dg.packet.val.slice dg.start.val dg.end.val)
    else []
  { source := src
    destination := dst
    specificDestination := sd
    bytes := bytes
    options := optionsOf dg
    tos := 0
    replyAllowed := dg.reply_allowed
    directedBroadcast := dg.directed_broadcast
    interfaceAddresses := match sd with | some s => [s] | none => []
    link := match dg.link with
      | .Unicast => .unicast
      | .Multicast => .multicast
      | .Broadcast => .broadcast
    sourceDirectedBroadcast := dg.source_directed_broadcast
    fromOutside := dg.from_outside
    sourceAnycast := dg.source_anycast }

private theorem specific6_read (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (destination : Std.Array U8 16#usize) :
    specific (.V6 destination) dg = ok (some (.V6 destination)) := by
  unfold specific
  cases hsd : dg.specific <;> simp [bind_ok]

private theorem specific4_read (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (destination : Std.Array U8 4#usize) (group : Bool)
    (readGroup : group4 (core.num.U32.from_be_bytes destination) = ok group) :
    specific (.V4 destination) dg = ok
      (if group || dg.directed_broadcast then
        match dg.specific with
        | .Destination => some (.V4 destination)
        | .Own4 address => some (.V4 address)
        | .Unknown | .Acquiring => none
      else some (.V4 destination)) := by
  unfold specific
  cases hgroup : (group || dg.directed_broadcast) <;>
    cases hsd : dg.specific <;>
    simp only [lift, bind_ok, readGroup, hgroup, ↓reduceIte] <;> rfl

theorem addresses_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst, fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      FromIp src dst (arrivalOf dg) := by
  have hoct : fictionet_interface_datagrams.octet dg.packet 0#usize = ok (dg.packet.val.headD 0#u8) := by
    unfold fictionet_interface_datagrams.octet
    by_cases h0 : 0 < dg.packet.length
    · have hlt : (0#usize) < Slice.len dg.packet := by have := slice_len_val dg.packet; scalar_tac
      simp only [hlt, ↓reduceIte, index_ok dg.packet 0#usize h0, Result.ok.injEq]
      have h0v : 0 < dg.packet.val.length := h0
      have hhd : ∀ (l : List U8) (h : 0 < l.length), l[0]'h = l.headD 0#u8 := fun l h => by
        cases l with | nil => simp at h | cons _ _ => rfl
      exact hhd dg.packet.val h0v
    · have hlt : ¬ (0#usize) < Slice.len dg.packet := by have := slice_len_val dg.packet; scalar_tac
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      have h0v : ¬ 0 < dg.packet.val.length := h0
      cases h : dg.packet.val with
      | nil => rfl
      | cons b _ => simp [h] at h0v
  obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec (dg.packet.val.headD 0#u8) 4#i32
    (by decide) (by decide))
  have hsh_eq : sh = 6#u8 ↔ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
    constructor
    · intro e; rw [e] at hshv; rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hshv
      simpa using hshv.symm
    · intro e; apply UScalar.eq_of_val_eq
      rw [hshv, show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow]; exact e
  by_cases hv6 : (dg.packet.val.headD 0#u8).val / 16 = 6
  · have hs6 : sh = 6#u8 := hsh_eq.2 hv6
    obtain ⟨a, ha, hav⟩ := sixteen_total dg.packet 8#usize (by scalar_tac)
    obtain ⟨b, hb, hbv⟩ := sixteen_total dg.packet 24#usize (by scalar_tac)
    refine ⟨.V6 a, .V6 b, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
        fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
      simp only [hoct, bind_ok, hsh, hs6, decide_true, ↓reduceIte, ha, hb]
    · simp only [FromIp, arrivalOf, hv6, decide_true, ↓reduceIte, hav, hbv]
      constructor
      · by_cases h : 24 ≤ dg.packet.length <;> simp [h]
      · by_cases h : 40 ≤ dg.packet.length <;> simp [h]
  · have hns6 : sh ≠ 6#u8 := fun e => hv6 (hsh_eq.1 e)
    obtain ⟨a, ha, hav⟩ := four_total dg.packet 12#usize (by scalar_tac)
    obtain ⟨b, hb, hbv⟩ := four_total dg.packet 16#usize (by scalar_tac)
    refine ⟨.V4 a, .V4 b, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
        fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
      simp only [hoct, bind_ok, hsh, hns6, decide_false, Bool.false_eq_true, ↓reduceIte, ha, hb]
    · simp only [FromIp, arrivalOf, hv6, decide_false, Bool.false_eq_true, ↓reduceIte, hav, hbv]
      constructor
      · by_cases h : 16 ≤ dg.packet.length <;> simp [h]
      · by_cases h : 20 ≤ dg.packet.length <;> simp [h]

theorem datagram_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ octets, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok octets ∧
      (arrivalOf dg).bytes = octs octets.val := by
  by_cases h : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length
  · obtain ⟨s, hs, hsv⟩ := datagram_spec dg dg.packet rfl h.1 h.2
    exact ⟨s, hs, by simp [arrivalOf, h, hsv]⟩
  · have c1 : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
    have c2 : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
    have hor : ((UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end) ||
        (UScalar.cast .Usize dg.end > Slice.len dg.packet)) = true := by
      have := slice_len_val dg.packet
      by_cases h1 : dg.start.val ≤ dg.end.val
      · have h2 : dg.packet.length < dg.end.val := by omega
        have : UScalar.cast .Usize dg.end > Slice.len dg.packet := by scalar_tac
        simp [this]
      · have : UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end := by scalar_tac
        simp [this]
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) dg.packet (by simp))
    refine ⟨t, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
        fictionet_interface_datagrams.within
      simp only [lift, bind_ok, hor, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, ht]
    · simp [arrivalOf, h, htv, List.slice]

theorem arrivalOf_ipDelivery (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∀ ctx, (arrivalOf dg).ctx {} = some ctx → Udp.IpDelivery ctx := by
  intro ctx hctx
  obtain ⟨src, dst, -, haddr⟩ := addresses_total dg
  obtain ⟨A, hA, hctx'⟩ := arrival_ctx src dst (arrivalOf dg) haddr
  rw [hctx', Option.some.injEq] at hctx
  subst hctx
  show Udp.SpecificDestinationValid _
  cases hAe : A with
  | v6 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hv6 : (dg.packet.val.headD 0#u8).val / 16 = 6 := by
      by_contra hnv6
      have := congrArg List.length haddr.2
      simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at this
      split at this <;> simp at this
      · omega
    simp only [Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, arrivalOf, hv6, decide_true,
      ↓reduceIte]
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    simp only [arrivalOf, hv6, decide_true, ↓reduceIte] at hd_eq
    exact congrArg some hd_eq
  | v4 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hnv6 : ¬ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
      intro hv6
      have := congrArg List.length haddr.2
      simp only [arrivalOf, hv6, decide_true, ↓reduceIte] at this
      split at this <;> simp at this
      · rename_i h40; simp only [Slice.length] at h40; omega
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    have hdlen : d'.length = 4 := hd'
    have hd_raw : (if 20 ≤ dg.packet.length then octs ((dg.packet.val.drop 16).take 4)
        else List.replicate 4 0) = d' := by
      simpa only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] using hd_eq
    change if ((arrivalOf dg).ctxAt {} (.v4 s' d' hs' hd')).destinationIsBroadcast = true ∨
        d' = [255, 255, 255, 255] ∨ (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240) then
      (∃ sd, (arrivalOf dg).specificDestination = some sd ∧ sd.length = 4 ∧
        sd ∈ (arrivalOf dg).interfaceAddresses) ∨
      ((arrivalOf dg).specificDestination = none ∧
        ∀ a ∈ (arrivalOf dg).interfaceAddresses, a.length ≠ 4)
    else (arrivalOf dg).specificDestination = some d'
    split
    · rename_i hgrp
      dsimp only [Udp.Host.Arrival.ctxAt] at hgrp ⊢
      have hgb : (dg.directed_broadcast || decide (d' = [255, 255, 255, 255]) ||
          (decide (224 ≤ (d'.headD 0).toNat) && decide ((d'.headD 0).toNat < 240))) = true := by
        rcases hgrp with h | h | ⟨h1, h2⟩
        · have : dg.directed_broadcast = true := h; simp [this]
        · simp [h]
        · rw [decide_eq_true h1, decide_eq_true h2]; simp
      have hsd : (arrivalOf dg).specificDestination = match dg.specific with
          | .Destination => some d'
          | .Own4 a => some (octs a.val)
          | .Unknown | .Acquiring => none := by
        simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte, hd_raw,
          ite_eq_left hgb]
      have hia : (arrivalOf dg).interfaceAddresses = match (arrivalOf dg).specificDestination with
          | some s => [s]
          | none => [] := rfl
      rw [hia, hsd]
      cases dg.specific with
      | Destination => exact Or.inl ⟨d', rfl, hdlen, List.mem_singleton.2 rfl⟩
      | Own4 a => exact Or.inl ⟨octs a.val, rfl, by simp, List.mem_singleton.2 rfl⟩
      | Unknown => exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      | Acquiring => exact Or.inr ⟨rfl, fun _ h => by cases h⟩
    · rename_i hgrp
      dsimp only [Udp.Host.Arrival.ctxAt] at hgrp ⊢
      have hgb : (dg.directed_broadcast || decide (d' = [255, 255, 255, 255]) ||
          (decide (224 ≤ (d'.headD 0).toNat) && decide ((d'.headD 0).toNat < 240))) = false := by
        have h1 : dg.directed_broadcast = false := by
          cases hdb : dg.directed_broadcast
          · rfl
          · exact absurd (Or.inl hdb) hgrp
        have h2 : d' ≠ [255, 255, 255, 255] := fun e => hgrp (Or.inr (Or.inl e))
        have h3 : ¬ (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240) :=
          fun e => hgrp (Or.inr (Or.inr e))
        rw [h1, decide_eq_false h2]
        by_cases ha : 224 ≤ (d'.headD 0).toNat
        · have hb : ¬ (d'.headD 0).toNat < 240 := fun hb => h3 ⟨ha, hb⟩
          rw [decide_eq_true ha, decide_eq_false hb]; rfl
        · rw [decide_eq_false ha]; rfl
      simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte, hd_raw]
      rw [hgb]; rfl

/-- A datagram arrival from IP is `rfc/udp`'s `Step` on `.arrival` and keeps
`Sim`, for any configured receive buffer capacity `c.cap` meeting the RFC
minimum (`Udp.Host.minReceiveBuffer false ≤ c.cap`). -/
theorem take_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcap : Udp.Host.minReceiveBuffer false ≤ c.cap) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (hspec : dg.specific ≠ .Acquiring) :
    ∃ a s', Udp.take (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s dg = ok (a, s') ∧
      (∀ pu, a = .Refused pu → pu.datagram = dg) ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host
          (.arrival { receiveBuffer := some c.cap } (arrivalOf dg))
          (.arrival r) host' ∧
        (∀ pu ctx, r = .unclaimed pu →
          (arrivalOf dg).ctx { receiveBuffer := some c.cap } = some ctx →
          ¬ Udp.Host.IcmpErrorForbidden (arrivalOf dg) ctx.addrs → pu = true) ∧
        (match a with
          | .Done => r ≠ .unclaimed true
          | .Refused _ => r = .unclaimed true
          | _ => False) ∧
        Sim refM refP rowsI addrL BOOT c s' { q with host := host' } ups n := by
  have hacq : acquiring dg.specific = ok false := acquiring_false hspec
  set a := arrivalOf dg with hadef
  set rset : Udp.Host.ReceiveSettings := { receiveBuffer := some c.cap } with hrsetdef
  obtain ⟨src, dst, hends, haddr⟩ := addresses_total dg
  obtain ⟨octets, hbin, hbytes⟩ := datagram_total dg
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  have hctx' : a.ctx rset = some (a.ctxAt rset A) := hctx
  have hdel' : Udp.IpDelivery (a.ctxAt rset A) := arrivalOf_ipDelivery dg _ hctx
  set ctx := a.ctxAt rset A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = Udp.noTunnelPorts := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hrf htp octets
  rw [← hbytes] at hm
  have hqself : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  rcases r with dd | e
  · obtain ⟨hdlen, hp, hlo, hoc, hcheck⟩ := hm
    have hdl := slice_len_val dd.octets
    obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := Slice.len dd.octets } : core.ops.range.RangeTo Usize) octets
        (by show (Slice.len dd.octets).val ≤ _; rw [hdl]; exact hdlen))
    have hHlen : dd.octets.length = (spec dd.header).length := by
      have := congrArg List.length hoc
      rw [octs_length, Udp.datagramBytes, List.length_take, hbytes, octs_length] at this
      have h2 := hlo.2
      rw [hbytes, octs_length] at h2
      show dd.octets.val.length = _
      omega
    have hs0eq : s0.val = dd.octets.val := by
      apply octs_inj
      rw [hoc, hs0v, hbytes, Udp.datagramBytes, ← List.map_take]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
      rw [hdl, hHlen]
    obtain ⟨chk, hchk, hcf, hct⟩ := hcheck s0 hs0eq
    cases chk
    · obtain ⟨-, e, he⟩ := hcf rfl
      refine ⟨.Done, s, ?_, (fun _ h => by cases h), .reject e false false, q.host,
        ⟨⟨ctx, hctx, Udp.rejectWithoutLogs he⟩, rfl⟩, (fun _ _ h => by cases h), (fun h => by cases h), hs⟩
      unfold Udp.take; simp [hacq, hends, hbin, hr, hs0, hchk]
    · obtain ⟨sv, hsv, hsvv⟩ := source_invalid_spec src dst dg ctx.addrs hA a.sourceFacts rfl rfl
      have hsvctx : ctx.sourceInvalid = sv := hsvv.symm
      by_cases hst : sv = true
      · subst hst
        refine ⟨.Done, s, ?_, (fun _ h => by cases h), .reject .invalidSource false false, q.host,
          ⟨⟨ctx, hctx, Udp.rejectWithoutLogs hsvctx⟩, rfl⟩, (fun _ _ h => by cases h), (fun h => by cases h), hs⟩
        unfold Udp.take; simp [hacq, hends, hbin, hr, hs0, hchk, hsv]
      have hsf : sv = false := by simpa using hst
      subst hsf
      obtain ⟨-, hacc⟩ := hct rfl hsvctx
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      have hspc_ex : ∃ sp, specific dst dg = ok sp ∧ ctx.specificDestination = sp.map addrOcts := by
        cases dst with
        | V6 y =>
          refine ⟨some (.V6 y), specific6_read dg y, ?_⟩
          have hd' : Udp.SpecificDestinationValid ctx := hdel'
          rcases src with x | x <;> simp only [FromIp] at haddr
          cases hca : ctx.addrs with
          | v4 _ _ _ _ => rw [hca] at hA; exact False.elim hA
          | v6 _ _ _ _ =>
            rw [hca] at hA
            simp only [Udp.SpecificDestinationValid, hca] at hd'
            rw [hd', ← hA.2]; rfl
        | V4 y =>
          obtain ⟨gb, hgb, hgbv⟩ := group4_spec (core.num.U32.from_be_bytes y)
          rcases src with x | x <;> simp only [FromIp] at haddr
          have hnv6 : ¬ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
            intro hv6
            have := congrArg List.length haddr.2
            simp only [a, arrivalOf, hv6, decide_true, ↓reduceIte] at this
            split at this <;> simp at this
            · rename_i h40; simp only [Slice.length] at h40; omega
          have hy_dst : a.destination = octs y.val := haddr.2
          have hgrp_iff : (gb || dg.directed_broadcast) = true ↔
              (dg.directed_broadcast = true ∨ a.destination = [255, 255, 255, 255] ∨
                (224 ≤ (a.destination.headD 0).toNat ∧ (a.destination.headD 0).toNat < 240)) := by
            rw [hy_dst]
            obtain ⟨b0, b1, b2, b3, hyl⟩ := v4_list y
            have hnum := v4_num y b0 b1 b2 b3 hyl
            have hb0 : b0.val < 256 := b0.bv.isLt
            have hb1 : b1.val < 256 := b1.bv.isLt
            have hb2 : b2.val < 256 := b2.bv.isLt
            have hb3 : b3.val < 256 := b3.bv.isLt
            simp only [Bool.or_eq_true, hgbv, hyl, List.map_cons, List.map_nil, List.headD_cons,
              List.cons.injEq, and_true, tn]
            constructor
            · rintro ((h1 | h2) | h3)
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨(ueq b0 255).2 (show b0.val = 255 by omega),
                  (ueq b1 255).2 (show b1.val = 255 by omega),
                  (ueq b2 255).2 (show b2.val = 255 by omega),
                  (ueq b3 255).2 (show b3.val = 255 by omega)⟩)
              · exact Or.inl h3
            · rintro (h3 | ⟨c0, c1, c2, c3⟩ | ⟨h1, h2⟩)
              · exact Or.inr h3
              · have d0 : b0.val = 255 := (ueq b0 255).1 c0
                have d1 : b1.val = 255 := (ueq b1 255).1 c1
                have d2 : b2.val = 255 := (ueq b2 255).1 c2
                have d3 : b3.val = 255 := (ueq b3 255).1 c3
                exact Or.inl (Or.inr (by omega))
              · exact Or.inl (Or.inl (by omega))
          by_cases hgrp : (gb || dg.directed_broadcast) = true
          · refine ⟨match dg.specific with
              | .Destination => some (.V4 y)
              | .Own4 z => some (.V4 z)
              | .Unknown => none
              | .Acquiring => none, ?_, ?_⟩
            · simpa only [hgrp, ↓reduceIte] using specific4_read dg y gb hgb
            · show a.specificDestination = _
              have hgb2 : (dg.directed_broadcast || decide (a.destination = [255, 255, 255, 255]) ||
                  (decide (224 ≤ (a.destination.headD 0).toNat) &&
                   decide ((a.destination.headD 0).toNat < 240))) = true := by
                rcases hgrp_iff.1 hgrp with h | h | ⟨h1, h2⟩
                · simp [h]
                · simp [h]
                · rw [decide_eq_true h1, decide_eq_true h2]; simp
              simp only [a, arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hgb2 ⊢
              rw [ite_eq_left hgb2]
              rcases dg.specific with _ | z | _ | _
              · exact congrArg some (by
                  simp only [a, arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hy_dst
                  exact hy_dst)
              · rfl
              · rfl
              · rfl
          · have hgrpF : (gb || dg.directed_broadcast) = false := by simpa using hgrp
            refine ⟨some (.V4 y), ?_, ?_⟩
            · simpa only [hgrpF, Bool.false_eq_true, ↓reduceIte] using specific4_read dg y gb hgb
            · have hd' : Udp.SpecificDestinationValid ctx := hdel'
              cases hca : ctx.addrs with
              | v6 _ _ _ _ => rw [hca] at hA; exact False.elim hA
              | v4 _ d' _ _ =>
                rw [hca] at hA
                have hd2 : a.destination = d' := by rw [hy_dst, hA.2]
                have hnotg : ¬ (ctx.destinationIsBroadcast = true ∨ d' = [255, 255, 255, 255] ∨
                    (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240)) := fun h =>
                  hgrp (hgrp_iff.2 (by rw [hd2]; exact h))
                simp only [Udp.SpecificDestinationValid, hca, ite_eq_right hnotg] at hd'
                rw [hd', ← hA.2]; rfl
      obtain ⟨sp, hspc, hsd⟩ := hspc_ex
      obtain ⟨fr, hfr, hfm⟩ := find_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT s.rows port sp src
        sport n hrow n.val 0#usize (by simp)
      have hfind : Udp.find ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s port sp src sport = ok fr := by
        unfold Udp.find; simp [hs.count, hfr]
      let D : Udp.Delivered := ⟨Udp.replyPort H.srcPort, H.dstPort,
        Udp.datagramData a.bytes H, ctx.addrs,
        if H.checksum = 0 then false else true, ctx.specificDestination⟩
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel'
      have hDsrc : D.addrs.src = addrOcts src := sameIp_src hA
      have hDsp : D.srcPort = Udp.replyPort sport.val := rfl
      rcases fr with _ | j
      · have hun : ∀ p ∈ q.host.ports, ¬ p.Receives D := by
          intro p hpm hrc
          obtain ⟨i, si, hin, hsi, hs0', rfl⟩ := (hs.ports p).1 hpm
          have hpa : (portOfSock si).address.map Udp.Host.Address.octets = localOcts si.address :=
            toAddress_octets si.address
          have := (receives_iff ctx si sp hsd src sport (portOfSock si) port D rfl rfl hDsrc hDsp
            rfl rfl hpa hs0').1 hrc
          exact hfm i (by simp) hin si hsi this
        obtain ⟨u, hu, huv⟩ := unanswerable_spec src dst dg ctx.addrs hA a rfl rfl rfl rfl
        by_cases hut : u = true
        · subst hut
          refine ⟨.Done, s, ?_, (fun _ h => by cases h), .unclaimed false, q.host,
            ⟨⟨ctx, hctx, ⟨D, hD, hun⟩, fun h => by cases h⟩, rfl⟩,
            (fun pu ctx' hpu hctx_in hnf => by
              rw [hctx', Option.some.injEq] at hctx_in; subst hctx_in
              exact absurd (huv.1 rfl) hnf),
            (fun h => by cases h), hs⟩
          unfold Udp.take
          simp [hacq, hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, hu]
        · have huf : u = false := by simpa using hut
          subst huf
          have hnf : ¬ Udp.Host.IcmpErrorForbidden a ctx.addrs := fun h => by
            have := huv.2 h; cases this
          refine ⟨.Refused { datagram := dg }, s, ?_, (fun pu h => by cases h; rfl),
            .unclaimed true, q.host, ⟨⟨ctx, hctx, ⟨D, hD, hun⟩, fun _ => hnf⟩, rfl⟩,
            (fun pu _ hpu _ _ => by cases hpu; rfl), rfl, hs⟩
          unfold Udp.take
          simp [hacq, hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, hu]
      · -- Matched socket `j`.
        obtain ⟨-, hjn, sj, hsj, hT⟩ := hfm
        obtain ⟨o', back, hrow', hrm⟩ := hRows.1.1 s.rows j
        rw [hsj, Result.ok.injEq] at hrow'; subst hrow'
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        have hrj := hg j sj hjn hsj
        obtain ⟨es, met, pay, hv, hpaycap, hdg, hes0, hheld⟩ := hrj.rx
        have hHmax : (spec dd.header).length ≤ Udp.maxLength := by
          have hlt16 : (core.num.U16.from_be_bytes dd.header.length).val < 65536 :=
            (core.num.U16.from_be_bytes dd.header.length).bv.isLt
          show (core.num.U16.from_be_bytes dd.header.length).val ≤ 65535; omega
        have h8 : Udp.headerLen ≤ (spec dd.header).length := hlo.1
        have hoctl : (spec dd.header).length ≤ octets.length := by
          have := hlo.2; rw [hbytes, octs_length] at this; exact this
        have hs0len : s0.length = (Slice.len dd.octets).val := by
          show s0.val.length = _; rw [hs0eq]; rfl
        obtain ⟨s2, hs2, hs2v', hs2l'⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            ({ start := HEADER } : core.ops.range.RangeFrom Usize) s0
            (by show HEADER.val ≤ s0.length
                rw [hs0len, hdl, hHlen]; simp only [HEADER]; exact h8))
        have hs2v : s2.val = octets.val.slice HEADER.val (Slice.len dd.octets).val := by
          rw [hs2v', hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.drop_take]
        have hs2l : s2.length = (Slice.len dd.octets).val - HEADER.val := by
          rw [hs2l', hs0len]
        have hs2len : s2.length = (spec dd.header).length - 8 := by
          rw [hs2l]; show (Slice.len dd.octets).val - HEADER.val = _; rw [hdl, hHlen]; simp only [HEADER]; rfl
        have hs2data : octs s2.val = D.data := by
          show _ = Udp.datagramData a.bytes H
          rw [hs2v, hbytes, Udp.datagramData, Udp.datagramBytes]
          simp only [List.slice, ← List.map_take, ← List.map_drop]
          show _ = List.map _ (List.drop 8 (List.take (core.num.U16.from_be_bytes dd.header.length).val
            octets.val))
          congr 1; rw [List.drop_take, hdl, hHlen]; simp only [HEADER]; rfl
        obtain ⟨opts, hopts, hoptsv⟩ := options_in_spec dg
        have hoptl : opts.length = (optionsOf dg).length := by rw [← hoptsv, octs_length]
        have hpS0 : Udp.parseHeader (octs s0.val) = some H := by
          rw [hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.map_take, parseHeader_take _ _ (by rw [hdl, hHlen]; exact h8), ← hbytes]
          exact hp
        obtain ⟨ch, hcs, hcsv⟩ := checksummed_spec s0 H hpS0
        set m0 : Meta := ⟨dst, src, sport, 0#usize, 0#usize, .Datagram sp ch (Slice.len opts)⟩ with hm0def
        obtain ⟨b, q', hpush, hfalse, htrue⟩ := push_view refM mutM refP mutP hM hP hv m0 opts s2
        have hsj0 : sj.port ≠ 0#u16 := by rw [hT.1]; exact hT.2.1
        set p := portOfSock sj with hpdef
        have hpa : p.address.map Udp.Host.Address.octets = localOcts sj.address :=
          toAddress_octets sj.address
        have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨j, sj, hjn, hsj, hsj0, rfl⟩
        have hrecv : p.Receives D :=
          (receives_iff ctx sj sp hsd src sport p port D rfl rfl hDsrc hDsp rfl rfl hpa hsj0).2 hT
        have htake : Udp.take ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s dg =
            ok (.Done, { s with rows := back (some { sj with rx := q' }) }) := by
          unfold Udp.take
          simp [hacq, hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, Udp.queue_arrival, hrm, hs2, hopts, hcs, ← hm0def, hpush]
        cases b
        · -- Receive buffer full or datagram exceeds configured receive buffer: `.lost`.
          obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hlost : q.host.Waiting p ∨ rset.ExceedsBuffer a D := by
            rcases hfull with hes_ne | hover
            · left
              have hf := hheld hsj0
              cases es with
              | nil => exact absurd rfl hes_ne
              | cons e0 _ =>
                have hmem : heldOfEntry sj pay.val e0 ∈
                    q.host.held.filter (fun h => decide (h.port = p)) := by
                  rw [hf]; exact List.mem_cons_self
                rw [List.mem_filter] at hmem
                exact ⟨_, hmem.1, of_decide_eq_true hmem.2⟩
            · right
              have hdlen' : D.data.length = s2.length := by
                rw [← hs2data, octs_length]
              refine ⟨?_, ?_⟩
              · cases D.addrs <;>
                  simp only [Udp.Host.minReceiveBuffer, Bool.false_eq_true, ↓reduceIte] at hcap ⊢ <;>
                  omega
              · change c.cap < (optionsOf dg).length + D.data.length
                omega
          obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows j sj back hrm sj
          have hsame : ∀ i, rowsI.row (back (some sj)) i = rowsI.row s.rows i := by
            intro i; rw [hrow']; by_cases e : i = j <;> simp [e, hsj]
          refine ⟨.Done, _, htake, (fun _ h => by cases h), .lost p D, q.host,
            ⟨⟨ctx, hctx, hD, hpmem, hrecv, hlost⟩, rfl⟩, (fun _ _ h => by cases h), (fun h => by cases h), ?_⟩
          refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some sj) } : Udp X M P R AD).rows =
              back (some sj) from rfl, hcnt, hs.count],
            by rw [show ({ s with rows := back (some sj) } : Udp X M P R AD).rows = back (some sj) from rfl,
              udpSlotCount_row_mut rowsI hRows hs.count hsj hrm, hs.slots],
            fun p' => by rw [hs.ports p']; simp [hsame], hs.nodup,
            fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2,
            hs.heldPorts, hs.errs, hs.sentBound,
            ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact hg i si hi hsi,
              fun i hi hsi => by rw [hsame] at hsi; exact hgn i hi hsi, hperm⟩, hs.far,
            boot_same hs.boot rfl hsame, hs.bootstrapMode⟩
        · -- Delivered into `sj.rx`: `Sim` holds with `q.host.held ++ [⟨p, D, a.options, none⟩]`.
          obtain ⟨at', len, met', pay', hlenv, hpaylen, hv', hkeep, hread⟩ := htrue rfl
          set m1 : Meta := { m0 with offset := at', len := len } with hm1def
          set sj1 : Socket M P := { sj with rx := q' } with hsj1def
          obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows j sj back hrm sj1
          have hDaddrs : ipPair src dst = ctx.addrs := by
            cases hca : ctx.addrs <;> rw [hca] at hA <;>
              rcases src with _ | _ <;> rcases dst with _ | _ <;>
              simp only [SameIp, ipPair] at hA ⊢
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
          have hnew_held : heldOfEntry sj1 pay'.val m1 = ⟨p, D, a.options, none⟩ := by
            have hkl : optLen m1 = opts.length := by
              simp [optLen, m1, m0, slice_len_val]
            simp only [heldOfEntry, hkl, hread, List.drop_left, List.take_left, hs2data, m1, m0]
            have hopt_eq : octs opts.val = a.options := hoptsv
            rw [hopt_eq]
            refine congrArg (fun d' => (⟨p, d', a.options, none⟩ : Udp.Host.Held)) ?_
            dsimp only [D]
            rw [hDaddrs, ← hsd]
            have hdstp : sj.port.val = H.dstPort := congrArg UScalar.val hT.1
            rw [hdstp]
            cases ch <;> by_cases hz : H.checksum = 0
            · exact absurd (hcsv.1 rfl) (by simp [hz])
            · simp [hz]; rfl
            · simp [hz]; rfl
            · exact absurd (hcsv.2 hz) (by simp)
          have hother : ∀ i si, i.val < n.val → rowsI.row s.rows i = ok (some si) →
              si.port ≠ 0#u16 → i ≠ j → portOfSock si ≠ p := by
            intro i si hi hsi hpi e he
            exact hs.apart i j si sj hi hjn hsi hsj hpi hsj0 e (by rw [he]; exact overlaps_refl _)
          refine ⟨.Done, _, htake, (fun _ h => by cases h), .deliver p D a.options none,
            { q.host with held := q.host.held ++ [⟨p, D, a.options, none⟩] },
            ⟨⟨ctx, hctx, hD, hpmem, hrecv, rfl, Or.inl rfl⟩, rfl⟩,
            (fun _ _ h => by cases h), (fun h => by cases h), ?_⟩
          refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows =
              back (some sj1) from rfl, hcnt, hs.count],
            by rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1) from rfl,
              udpSlotCount_row_mut rowsI hRows hs.count hsj hrm, hs.slots],
            ?_, hs.nodup, ?_, ?_, hs.errs,
            hs.sentBound, ?_, hs.far, boot_replace hs.boot rfl j sj sj1 hsj hrow' rfl rfl rfl rfl, hs.bootstrapMode⟩
          · intro p'
            rw [hs.ports p']
            constructor
            · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
              by_cases e : i = j
              · subst e; rw [hsj, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj1, hjn, by rw [hrow']; simp, hpi, rfl⟩
              · exact ⟨i, si, hi, by rw [hrow', ite_eq_right e]; exact hsi, hpi, rfl⟩
            · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
              rw [hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj, hjn, hsj, hpi, rfl⟩
              · rw [ite_eq_right e] at hsi; exact ⟨i, si, hi, hsi, hpi, rfl⟩
          · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
            rw [hrow'] at hs1 hs2
            by_cases e1 : i1 = j
            · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
              rw [ite_eq_right (Ne.symm hne)] at hs2
              exact hs.apart i1 i2 sj s2 hi1 hi2 hsj hs2 hp1 hp2 hne
            · rw [ite_eq_right e1] at hs1
              by_cases e2 : i2 = j
              · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
                exact hs.apart i1 i2 s1 sj hi1 hi2 hs1 hsj hp1 hp2 hne
              · rw [ite_eq_right e2] at hs2
                exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
          · intro h hm
            rcases List.mem_append.1 hm with h1 | h2
            · exact hs.heldPorts h h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpmem
          · refine ⟨g, fun i si hi hsi => ?_, fun i hi hsi => ?_, hperm⟩
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                refine ⟨hrj.handle, ⟨es ++ [m1], met', pay', hv', by rw [hpaylen]; exact hpaycap,
                  ?_, fun h => absurd h hsj0, fun _ => ?_⟩, hrj.tx⟩
                · intro m' hm'
                  rcases List.mem_append.1 hm' with h1 | h2
                  · exact hdg m' h1
                  · rw [List.mem_singleton] at h2; subst h2
                    exact ⟨sp, ch, Slice.len opts, rfl, by rw [slice_len_val, hlenv]; omega⟩
                · show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                    (fun h => decide (h.port = p)) = (es ++ [m1]).map (heldOfEntry sj1 pay'.val)
                  rw [List.filter_append, List.map_append, List.map_singleton, hnew_held,
                    hheld hsj0]
                  simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
                  congr 1
                  apply List.map_congr_left
                  intro e' he'
                  simp only [heldOfEntry, sj1, portOfSock, hkeep e' he']
              · rw [ite_eq_right e] at hsi
                have hri := hg i si hi hsi
                refine ⟨hri.handle, ?_, hri.tx⟩
                obtain ⟨es', met'', pay'', hv'', hcap'', hdg'', hes0'', hheld''⟩ := hri.rx
                refine ⟨es', met'', pay'', hv'', hcap'', hdg'', hes0'', fun hpi => ?_⟩
                show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                  (fun h => decide (h.port = portOfSock si)) = _
                rw [List.filter_append, hheld'' hpi]
                have hne := hother i si hi hsi hpi e
                simp [Ne.symm hne]
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · rw [ite_eq_left e] at hsi; simp at hsi
              · rw [ite_eq_right e] at hsi; exact hgn i hi hsi
  · obtain ⟨-, e', he'⟩ := hm
    refine ⟨.Done, s, ?_, (fun _ h => by cases h), .reject e' false false, q.host,
      ⟨⟨ctx, hctx, Udp.rejectWithoutLogs he'⟩, rfl⟩, (fun _ _ h => by cases h), (fun h => by cases h), hs⟩
    unfold Udp.take; simp [hacq, hends, hbin, hr]

/-- An arrival IP took only for the host's address acquisition
(`Specific::Acquiring`): handled as `rfc/udp`'s `acquiredArrival`, with the
sockets holding the bootstrap permission as the only receive ports, and never
a Port Unreachable. -/
theorem take_acquiring_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcap : Udp.Host.minReceiveBuffer false ≤ c.cap) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (hspec : dg.specific = .Acquiring) :
    ∃ s', Udp.take (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s dg =
        ok (.Done, s') ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host
          (.acquiredArrival { receiveBuffer := some c.cap } (arrivalOf dg))
          (.arrival r) host' ∧
        Sim refM refP rowsI addrL BOOT c s' { q with host := host' } ups n := by
  have hacq : acquiring dg.specific = ok true := by rw [hspec]; rfl
  obtain ⟨hB, hBp, hBa⟩ := hs.boot
  subst hB
  set a := arrivalOf dg with hadef
  set rset : Udp.Host.ReceiveSettings := { receiveBuffer := some c.cap } with hrsetdef
  obtain ⟨src, dst, hends, haddr⟩ := addresses_total dg
  obtain ⟨octets, hbin, hbytes⟩ := datagram_total dg
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  have hctx' : a.ctx rset = some (a.ctxAt rset A) := hctx
  have hdel' : Udp.IpDelivery (a.ctxAt rset A) := arrivalOf_ipDelivery dg _ hctx
  set ctx := a.ctxAt rset A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = Udp.noTunnelPorts := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hrf htp octets
  rw [← hbytes] at hm
  have hqself : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  rcases r with dd | e
  · obtain ⟨hdlen, hp, hlo, hoc, hcheck⟩ := hm
    have hdl := slice_len_val dd.octets
    obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := Slice.len dd.octets } : core.ops.range.RangeTo Usize) octets
        (by show (Slice.len dd.octets).val ≤ _; rw [hdl]; exact hdlen))
    have hHlen : dd.octets.length = (spec dd.header).length := by
      have := congrArg List.length hoc
      rw [octs_length, Udp.datagramBytes, List.length_take, hbytes, octs_length] at this
      have h2 := hlo.2
      rw [hbytes, octs_length] at h2
      show dd.octets.val.length = _
      omega
    have hs0eq : s0.val = dd.octets.val := by
      apply octs_inj
      rw [hoc, hs0v, hbytes, Udp.datagramBytes, ← List.map_take]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
      rw [hdl, hHlen]
    obtain ⟨chk, hchk, hcf, hct⟩ := hcheck s0 hs0eq
    cases chk
    · obtain ⟨-, e, he⟩ := hcf rfl
      refine ⟨s, ?_, .reject e false false, q.host,
        ⟨⟨⟨ctx, hctx, Udp.rejectWithoutLogs he⟩, fun h => by cases h⟩, rfl⟩, hs⟩
      unfold Udp.take Udp.take_acquiring; simp [hacq, hends, hbin, hr, hs0, hchk]
    · obtain ⟨sv, hsv, hsvv⟩ := source_invalid_spec src dst dg ctx.addrs hA a.sourceFacts rfl rfl
      have hsvctx : ctx.sourceInvalid = sv := hsvv.symm
      by_cases hst : sv = true
      · subst hst
        refine ⟨s, ?_, .reject .invalidSource false false, q.host,
          ⟨⟨⟨ctx, hctx, Udp.rejectWithoutLogs hsvctx⟩, fun h => by cases h⟩, rfl⟩, hs⟩
        unfold Udp.take Udp.take_acquiring; simp [hacq, hends, hbin, hr, hs0, hchk, hsv]
      have hsf : sv = false := by simpa using hst
      subst hsf
      obtain ⟨-, hacc⟩ := hct rfl hsvctx
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      have hspc_ex : ∃ sp, specific dst dg = ok sp ∧ ctx.specificDestination = sp.map addrOcts := by
        cases dst with
        | V6 y =>
          refine ⟨some (.V6 y), specific6_read dg y, ?_⟩
          have hd' : Udp.SpecificDestinationValid ctx := hdel'
          rcases src with x | x <;> simp only [FromIp] at haddr
          cases hca : ctx.addrs with
          | v4 _ _ _ _ => rw [hca] at hA; exact False.elim hA
          | v6 _ _ _ _ =>
            rw [hca] at hA
            simp only [Udp.SpecificDestinationValid, hca] at hd'
            rw [hd', ← hA.2]; rfl
        | V4 y =>
          obtain ⟨gb, hgb, hgbv⟩ := group4_spec (core.num.U32.from_be_bytes y)
          rcases src with x | x <;> simp only [FromIp] at haddr
          have hnv6 : ¬ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
            intro hv6
            have := congrArg List.length haddr.2
            simp only [a, arrivalOf, hv6, decide_true, ↓reduceIte] at this
            split at this <;> simp at this
            · rename_i h40; simp only [Slice.length] at h40; omega
          have hy_dst : a.destination = octs y.val := haddr.2
          have hgrp_iff : (gb || dg.directed_broadcast) = true ↔
              (dg.directed_broadcast = true ∨ a.destination = [255, 255, 255, 255] ∨
                (224 ≤ (a.destination.headD 0).toNat ∧ (a.destination.headD 0).toNat < 240)) := by
            rw [hy_dst]
            obtain ⟨b0, b1, b2, b3, hyl⟩ := v4_list y
            have hnum := v4_num y b0 b1 b2 b3 hyl
            have hb0 : b0.val < 256 := b0.bv.isLt
            have hb1 : b1.val < 256 := b1.bv.isLt
            have hb2 : b2.val < 256 := b2.bv.isLt
            have hb3 : b3.val < 256 := b3.bv.isLt
            simp only [Bool.or_eq_true, hgbv, hyl, List.map_cons, List.map_nil, List.headD_cons,
              List.cons.injEq, and_true, tn]
            constructor
            · rintro ((h1 | h2) | h3)
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨(ueq b0 255).2 (show b0.val = 255 by omega),
                  (ueq b1 255).2 (show b1.val = 255 by omega),
                  (ueq b2 255).2 (show b2.val = 255 by omega),
                  (ueq b3 255).2 (show b3.val = 255 by omega)⟩)
              · exact Or.inl h3
            · rintro (h3 | ⟨c0, c1, c2, c3⟩ | ⟨h1, h2⟩)
              · exact Or.inr h3
              · have d0 : b0.val = 255 := (ueq b0 255).1 c0
                have d1 : b1.val = 255 := (ueq b1 255).1 c1
                have d2 : b2.val = 255 := (ueq b2 255).1 c2
                have d3 : b3.val = 255 := (ueq b3 255).1 c3
                exact Or.inl (Or.inr (by omega))
              · exact Or.inl (Or.inl (by omega))
          by_cases hgrp : (gb || dg.directed_broadcast) = true
          · refine ⟨match dg.specific with
              | .Destination => some (.V4 y)
              | .Own4 z => some (.V4 z)
              | .Unknown => none
              | .Acquiring => none, ?_, ?_⟩
            · simpa only [hgrp, ↓reduceIte] using specific4_read dg y gb hgb
            · show a.specificDestination = _
              have hgb2 : (dg.directed_broadcast || decide (a.destination = [255, 255, 255, 255]) ||
                  (decide (224 ≤ (a.destination.headD 0).toNat) &&
                   decide ((a.destination.headD 0).toNat < 240))) = true := by
                rcases hgrp_iff.1 hgrp with h | h | ⟨h1, h2⟩
                · simp [h]
                · simp [h]
                · rw [decide_eq_true h1, decide_eq_true h2]; simp
              simp only [a, arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hgb2 ⊢
              rw [ite_eq_left hgb2]
              rcases dg.specific with _ | z | _ | _
              · exact congrArg some (by
                  simp only [a, arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hy_dst
                  exact hy_dst)
              · rfl
              · rfl
              · rfl
          · have hgrpF : (gb || dg.directed_broadcast) = false := by simpa using hgrp
            refine ⟨some (.V4 y), ?_, ?_⟩
            · simpa only [hgrpF, Bool.false_eq_true, ↓reduceIte] using specific4_read dg y gb hgb
            · have hd' : Udp.SpecificDestinationValid ctx := hdel'
              cases hca : ctx.addrs with
              | v6 _ _ _ _ => rw [hca] at hA; exact False.elim hA
              | v4 _ d' _ _ =>
                rw [hca] at hA
                have hd2 : a.destination = d' := by rw [hy_dst, hA.2]
                have hnotg : ¬ (ctx.destinationIsBroadcast = true ∨ d' = [255, 255, 255, 255] ∨
                    (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240)) := fun h =>
                  hgrp (hgrp_iff.2 (by rw [hd2]; exact h))
                simp only [Udp.SpecificDestinationValid, hca, ite_eq_right hnotg] at hd'
                rw [hd', ← hA.2]; rfl
      obtain ⟨sp, hspc, hsd⟩ := hspc_ex
      obtain ⟨fr, hfind, hfiff, hfsome⟩ := find_acquiring_spec (X := X) refM mutM refP mutP rowsI addrL
        c.boot s hs.bootstrapMode port n hs.count hrow
      let D : Udp.Delivered := ⟨Udp.replyPort H.srcPort, H.dstPort,
        Udp.datagramData a.bytes H, ctx.addrs,
        if H.checksum = 0 then false else true, ctx.specificDestination⟩
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel'
      have hDsrc : D.addrs.src = addrOcts src := sameIp_src hA
      have hDsp : D.srcPort = Udp.replyPort sport.val := rfl
      rcases fr with _ | j
      · have hun : ∀ p ∈ q.host.bootstrap, ¬ p.Receives D := by
          intro p hpm hrc
          obtain ⟨i, si, hin, hsi, hs0', hsib, hcb, rfl⟩ := (hBp p).1 hpm
          have hsip : si.port = port :=
            UScalar.eq_of_val_eq (show si.port.val = port.val from hrc.1)
          exact absurd (hfiff.2 ⟨by simp [acquiringOf, hcb], i, si, hin, hsi, hsip,
            by rw [← hsip]; exact hs0', hsib⟩) (by simp)
        refine ⟨s, ?_, .unclaimed false, q.host,
          ⟨⟨⟨ctx, hctx, ⟨D, hD, hun⟩, fun h => by cases h⟩, by simp⟩, rfl⟩, hs⟩
        unfold Udp.take Udp.take_acquiring
        simp [hacq, hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
          ← hsportdef, hfind]
      · -- Matched socket `j`.
        obtain ⟨hjn, sj, hsj, hsjp, hp0', hsjb⟩ := hfsome j rfl
        have hcb : c.boot = .Acquiring := by
          have := (hfiff.1 rfl).1
          cases hcb : c.boot with
          | Acquiring => rfl
          | Off => rw [hcb] at this; simp [acquiringOf] at this
        obtain ⟨-, hsja, hsjr⟩ := hBa j sj hjn hsj hsjb
        obtain ⟨o', back, hrow', hrm⟩ := hRows.1.1 s.rows j
        rw [hsj, Result.ok.injEq] at hrow'; subst hrow'
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        have hrj := hg j sj hjn hsj
        obtain ⟨es, met, pay, hv, hpaycap, hdg, hes0, hheld⟩ := hrj.rx
        have hHmax : (spec dd.header).length ≤ Udp.maxLength := by
          have hlt16 : (core.num.U16.from_be_bytes dd.header.length).val < 65536 :=
            (core.num.U16.from_be_bytes dd.header.length).bv.isLt
          show (core.num.U16.from_be_bytes dd.header.length).val ≤ 65535; omega
        have h8 : Udp.headerLen ≤ (spec dd.header).length := hlo.1
        have hoctl : (spec dd.header).length ≤ octets.length := by
          have := hlo.2; rw [hbytes, octs_length] at this; exact this
        have hs0len : s0.length = (Slice.len dd.octets).val := by
          show s0.val.length = _; rw [hs0eq]; rfl
        obtain ⟨s2, hs2, hs2v', hs2l'⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            ({ start := HEADER } : core.ops.range.RangeFrom Usize) s0
            (by show HEADER.val ≤ s0.length
                rw [hs0len, hdl, hHlen]; simp only [HEADER]; exact h8))
        have hs2v : s2.val = octets.val.slice HEADER.val (Slice.len dd.octets).val := by
          rw [hs2v', hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.drop_take]
        have hs2l : s2.length = (Slice.len dd.octets).val - HEADER.val := by
          rw [hs2l', hs0len]
        have hs2len : s2.length = (spec dd.header).length - 8 := by
          rw [hs2l]; show (Slice.len dd.octets).val - HEADER.val = _; rw [hdl, hHlen]; simp only [HEADER]; rfl
        have hs2data : octs s2.val = D.data := by
          show _ = Udp.datagramData a.bytes H
          rw [hs2v, hbytes, Udp.datagramData, Udp.datagramBytes]
          simp only [List.slice, ← List.map_take, ← List.map_drop]
          show _ = List.map _ (List.drop 8 (List.take (core.num.U16.from_be_bytes dd.header.length).val
            octets.val))
          congr 1; rw [List.drop_take, hdl, hHlen]; simp only [HEADER]; rfl
        obtain ⟨opts, hopts, hoptsv⟩ := options_in_spec dg
        have hoptl : opts.length = (optionsOf dg).length := by rw [← hoptsv, octs_length]
        have hpS0 : Udp.parseHeader (octs s0.val) = some H := by
          rw [hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.map_take, parseHeader_take _ _ (by rw [hdl, hHlen]; exact h8), ← hbytes]
          exact hp
        obtain ⟨ch, hcs, hcsv⟩ := checksummed_spec s0 H hpS0
        set m0 : Meta := ⟨dst, src, sport, 0#usize, 0#usize, .Datagram sp ch (Slice.len opts)⟩ with hm0def
        obtain ⟨b, q', hpush, hfalse, htrue⟩ := push_view refM mutM refP mutP hM hP hv m0 opts s2
        have hsj0 : sj.port ≠ 0#u16 := by rw [hsjp]; exact hp0'
        set p := portOfSock sj with hpdef
        have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨j, sj, hjn, hsj, hsj0, rfl⟩
        have hpmemB : p ∈ q.host.bootstrap := (hBp p).2 ⟨j, sj, hjn, hsj, hsj0, hsjb, hcb, rfl⟩
        have hrecv : p.Receives D :=
          ⟨by simp only [hpdef, portOfSock, hsjp]; rfl, Or.inl (by simp [hpdef, portOfSock, hsja]),
            by simp [hpdef, portOfSock, hsjr, remoteOf, Udp.Host.ReceivePort.FromRemote]⟩
        have htake : Udp.take ⟨ok c.boot, refM, mutM, refP, mutP, rowsI, addrL⟩ s dg =
            ok (.Done, { s with rows := back (some { sj with rx := q' }) }) := by
          unfold Udp.take Udp.take_acquiring
          simp [hacq, hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, Udp.queue_arrival, hrm, hs2, hopts, hcs, ← hm0def, hpush]
        cases b
        · -- Receive buffer full or datagram exceeds configured receive buffer: `.lost`.
          obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hlost : q.host.Waiting p ∨ rset.ExceedsBuffer a D := by
            rcases hfull with hes_ne | hover
            · left
              have hf := hheld hsj0
              cases es with
              | nil => exact absurd rfl hes_ne
              | cons e0 _ =>
                have hmem : heldOfEntry sj pay.val e0 ∈
                    q.host.held.filter (fun h => decide (h.port = p)) := by
                  rw [hf]; exact List.mem_cons_self
                rw [List.mem_filter] at hmem
                exact ⟨_, hmem.1, of_decide_eq_true hmem.2⟩
            · right
              have hdlen' : D.data.length = s2.length := by
                rw [← hs2data, octs_length]
              refine ⟨?_, ?_⟩
              · cases D.addrs <;>
                  simp only [Udp.Host.minReceiveBuffer, Bool.false_eq_true, ↓reduceIte] at hcap ⊢ <;>
                  omega
              · change c.cap < (optionsOf dg).length + D.data.length
                omega
          obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows j sj back hrm sj
          have hsame : ∀ i, rowsI.row (back (some sj)) i = rowsI.row s.rows i := by
            intro i; rw [hrow']; by_cases e : i = j <;> simp [e, hsj]
          refine ⟨_, htake, .lost p D, q.host,
            ⟨⟨⟨ctx, hctx, hD, hpmemB, hrecv, hlost⟩, fun h => by cases h⟩, rfl⟩, ?_⟩
          refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some sj) } : Udp X M P R AD).rows =
              back (some sj) from rfl, hcnt, hs.count],
            by rw [show ({ s with rows := back (some sj) } : Udp X M P R AD).rows = back (some sj) from rfl,
              udpSlotCount_row_mut rowsI hRows hs.count hsj hrm, hs.slots],
            fun p' => by rw [hs.ports p']; simp [hsame], hs.nodup,
            fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2,
            hs.heldPorts, hs.errs, hs.sentBound,
            ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact hg i si hi hsi,
              fun i hi hsi => by rw [hsame] at hsi; exact hgn i hi hsi, hperm⟩, hs.far,
            boot_same ⟨rfl, hBp, hBa⟩ rfl hsame, hs.bootstrapMode⟩
        · -- Delivered into `sj.rx`: `Sim` holds with `q.host.held ++ [⟨p, D, a.options, none⟩]`.
          obtain ⟨at', len, met', pay', hlenv, hpaylen, hv', hkeep, hread⟩ := htrue rfl
          set m1 : Meta := { m0 with offset := at', len := len } with hm1def
          set sj1 : Socket M P := { sj with rx := q' } with hsj1def
          obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows j sj back hrm sj1
          have hDaddrs : ipPair src dst = ctx.addrs := by
            cases hca : ctx.addrs <;> rw [hca] at hA <;>
              rcases src with _ | _ <;> rcases dst with _ | _ <;>
              simp only [SameIp, ipPair] at hA ⊢
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
          have hnew_held : heldOfEntry sj1 pay'.val m1 = ⟨p, D, a.options, none⟩ := by
            have hkl : optLen m1 = opts.length := by
              simp [optLen, m1, m0, slice_len_val]
            simp only [heldOfEntry, hkl, hread, List.drop_left, List.take_left, hs2data, m1, m0]
            have hopt_eq : octs opts.val = a.options := hoptsv
            rw [hopt_eq]
            refine congrArg (fun d' => (⟨p, d', a.options, none⟩ : Udp.Host.Held)) ?_
            dsimp only [D]
            rw [hDaddrs, ← hsd]
            have hdstp : sj.port.val = H.dstPort := congrArg UScalar.val hsjp
            rw [hdstp]
            cases ch <;> by_cases hz : H.checksum = 0
            · exact absurd (hcsv.1 rfl) (by simp [hz])
            · simp [hz]; rfl
            · simp [hz]; rfl
            · exact absurd (hcsv.2 hz) (by simp)
          have hother : ∀ i si, i.val < n.val → rowsI.row s.rows i = ok (some si) →
              si.port ≠ 0#u16 → i ≠ j → portOfSock si ≠ p := by
            intro i si hi hsi hpi e he
            exact hs.apart i j si sj hi hjn hsi hsj hpi hsj0 e (by rw [he]; exact overlaps_refl _)
          refine ⟨_, htake, .deliver p D a.options none,
            { q.host with held := q.host.held ++ [⟨p, D, a.options, none⟩] },
            ⟨⟨⟨ctx, hctx, hD, hpmemB, hrecv, rfl, Or.inl rfl⟩, fun h => by cases h⟩, rfl⟩, ?_⟩
          refine ⟨hs.config, hs.ephemeral, by rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows =
              back (some sj1) from rfl, hcnt, hs.count],
            by rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1) from rfl,
              udpSlotCount_row_mut rowsI hRows hs.count hsj hrm, hs.slots],
            ?_, hs.nodup, ?_, ?_, hs.errs,
            hs.sentBound, ?_, hs.far, boot_replace ⟨rfl, hBp, hBa⟩ rfl j sj sj1 hsj hrow' rfl rfl rfl rfl, hs.bootstrapMode⟩
          · intro p'
            rw [hs.ports p']
            constructor
            · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
              by_cases e : i = j
              · subst e; rw [hsj, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj1, hjn, by rw [hrow']; simp, hpi, rfl⟩
              · exact ⟨i, si, hi, by rw [hrow', ite_eq_right e]; exact hsi, hpi, rfl⟩
            · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
              rw [hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj, hjn, hsj, hpi, rfl⟩
              · rw [ite_eq_right e] at hsi; exact ⟨i, si, hi, hsi, hpi, rfl⟩
          · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
            rw [hrow'] at hs1 hs2
            by_cases e1 : i1 = j
            · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
              rw [ite_eq_right (Ne.symm hne)] at hs2
              exact hs.apart i1 i2 sj s2 hi1 hi2 hsj hs2 hp1 hp2 hne
            · rw [ite_eq_right e1] at hs1
              by_cases e2 : i2 = j
              · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
                exact hs.apart i1 i2 s1 sj hi1 hi2 hs1 hsj hp1 hp2 hne
              · rw [ite_eq_right e2] at hs2
                exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
          · intro h hm
            rcases List.mem_append.1 hm with h1 | h2
            · exact hs.heldPorts h h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpmem
          · refine ⟨g, fun i si hi hsi => ?_, fun i hi hsi => ?_, hperm⟩
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                refine ⟨hrj.handle, ⟨es ++ [m1], met', pay', hv', by rw [hpaylen]; exact hpaycap,
                  ?_, fun h => absurd h hsj0, fun _ => ?_⟩, hrj.tx⟩
                · intro m' hm'
                  rcases List.mem_append.1 hm' with h1 | h2
                  · exact hdg m' h1
                  · rw [List.mem_singleton] at h2; subst h2
                    exact ⟨sp, ch, Slice.len opts, rfl, by rw [slice_len_val, hlenv]; omega⟩
                · show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                    (fun h => decide (h.port = p)) = (es ++ [m1]).map (heldOfEntry sj1 pay'.val)
                  rw [List.filter_append, List.map_append, List.map_singleton, hnew_held,
                    hheld hsj0]
                  simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
                  congr 1
                  apply List.map_congr_left
                  intro e' he'
                  simp only [heldOfEntry, sj1, portOfSock, hkeep e' he']
              · rw [ite_eq_right e] at hsi
                have hri := hg i si hi hsi
                refine ⟨hri.handle, ?_, hri.tx⟩
                obtain ⟨es', met'', pay'', hv'', hcap'', hdg'', hes0'', hheld''⟩ := hri.rx
                refine ⟨es', met'', pay'', hv'', hcap'', hdg'', hes0'', fun hpi => ?_⟩
                show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                  (fun h => decide (h.port = portOfSock si)) = _
                rw [List.filter_append, hheld'' hpi]
                have hne := hother i si hi hsi hpi e
                simp [Ne.symm hne]
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · rw [ite_eq_left e] at hsi; simp at hsi
              · rw [ite_eq_right e] at hsi; exact hgn i hi hsi
  · obtain ⟨-, e', he'⟩ := hm
    refine ⟨s, ?_, .reject e' false false, q.host,
      ⟨⟨⟨ctx, hctx, Udp.rejectWithoutLogs he'⟩, fun h => by cases h⟩, rfl⟩, hs⟩
    unfold Udp.take Udp.take_acquiring; simp [hacq, hends, hbin, hr]

/-- A path notice IP hands up (a PMTU that may be probed), read as `rfc/udp`'s
`PathNotice`. -/
def pathNoticeOf (n : fictionet_interface_datagrams.PathNotice) : Udp.Host.PathNotice :=
  ⟨toAddress n.source, toAddress n.destination, n.tos.val, n.mtu.val⟩

/-- What IP hands UDP, read as `rfc/udp`'s `FromIp`. -/
def belowOf : Took Bl Nr → Udp.Host.FromIp Msg
  | .never f => .sendError (ipSendRefusalOf f)
  | .record (.Upward (.Transport _ dg)) =>
      match dg.specific with
      | .Acquiring => .acquired (arrivalOf dg)
      | _ => .arrival (arrivalOf dg)
  | .record (.Upward (.Error _ e)) => .icmp (erroredOf e)
  | .record (.ProbeDue _ n) => .probeDue (pathNoticeOf n)

/-- What UDP hands up stands for this `rfc/udp` `Up`. -/
def upRel : Up' → Udp.Host.Up Msg → Prop
  | .record (.Icmp _ rp e), u => u = .result (.icmp (.passedUp (portOfRec rp) (icmpOf e)))
  | .record (.IpResult _ (.Refused f)), u => u = .result (.sendError (.passedUp (ipSendRefusalOf f)))
  | .record (.Sent (.Refused r)), u => u = .result (.send (.refused (udpSendRefusalOf r)))
  | .answer a, u => answerUp a u
  | _, _ => False

/-- What UDP hands down stands for this `rfc/udp` `ToIp`. -/
def downRel : Item Rd Rf → Udp.Host.ToIp → Prop
  | .unit rq octets, .send o =>
      o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
      o.source = addrOcts rq.source ∧
      o.destination = addrOcts rq.destination ∧
      o.protocol = rq.protocol.val ∧
      o.tos = rq.tos.val ∧
      o.hopLimit = rq.hop_limit.map (·.val) ∧
      o.dontFragment = rq.dont_fragment ∧
      o.initializing = rq.initializing ∧
      o.receiverLimit = none ∧
      o.options = [] ∧
      o.payload = octs octets ∧
      rq.payload.val = octets.length
  | .request rq, .send o =>
      o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
      o.source = addrOcts rq.source ∧
      o.destination = addrOcts rq.destination ∧
      o.protocol = rq.protocol.val ∧
      o.tos = rq.tos.val ∧
      o.hopLimit = rq.hop_limit.map (·.val) ∧
      o.dontFragment = rq.dont_fragment ∧
      o.initializing = rq.initializing ∧
      o.receiverLimit = none ∧
      o.options = [] ∧
      rq.payload.val = o.payload.length
  | .refusal pu, .portUnreachable a => a = arrivalOf pu.datagram
  | _, _ => False

/-- A refusal from UDP holds the datagram IP handed it. -/
def backRel (pu : Rf) (b : Bl) : Prop :=
  ∃ proto, b = .Upward (.Transport proto pu.datagram)

/-- Any arrival from below (`Takes.arrive`) is one `rfc/udp` step, preserves
`Sim`, and hands back its datagram on refusal. -/
theorem arrive_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) (b : Bl)
    (facts : Udp.Host.Facts) (hset : facts.settings = { receiveBuffer := some c.cap })
    (hhosts : facts.hostAddresses = hostAddressesOf c)
    (htp : facts.sendTunnelPorts = Udp.noTunnelPorts) :
    ∃ a s',
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩).arrive s now b = ok (a, s') ∧
      a ≠ .Held ∧
      Hands backRel b a ∧
      ∃ ev q', ev.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q ev q' ∧
        ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
        List.Forall₂ upRel (match a with | .Up x => [.record x] | _ => []) ev.up ∧
        List.Forall₂ downRel (match a with | .Refused f => [.refusal f] | _ => []) ev.down ∧
        Sim refM refP rowsI addrL BOOT c s' q' (ups ++ (match a with | .Up x => [.record x] | _ => [])) n := by
  cases b with
  | Upward u =>
    cases u with
    | Transport proto dg =>
      by_cases hsp : dg.specific = .Acquiring
      · obtain ⟨s', htake, r, host', hstep, hsim⟩ :=
          take_acquiring_sim refM mutM refP mutP rowsI addrL BOOT hM hP hRows hcfg.1 hs dg hsp
        refine ⟨.Done, s', htake, (fun h => by cases h), trivial,
          .step (.acquiredArrival { receiveBuffer := some c.cap } (arrivalOf dg)) (.arrival r),
          { q with host := host' }, hset.symm,
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩,
          by simp [belowOf, hsp, Udp.Host.Ev.below], rfl, .nil, .nil, by simpa using hsim⟩
      obtain ⟨a, s', htake, hpu, r, host', hstep, hd8, hmatch, hsim⟩ :=
        take_sim refM mutM refP mutP rowsI addrL BOOT hM hP hRows hcfg.1 hs dg hsp
      refine ⟨a, s', htake, (fun h => by subst h; exact hmatch), ?_,
        .step (.arrival { receiveBuffer := some c.cap } (arrivalOf dg)) (.arrival r),
        { q with host := host' }, hset.symm,
        ⟨(fun _ h => by cases h),
          (fun _ _ pu hev hr ctx hctx hnf => by
            cases hev; cases hr; exact hd8 pu ctx rfl hctx hnf),
          hstep, rfl, rfl, rfl⟩,
        by rcases hh : dg.specific <;> simp [belowOf, hh, Udp.Host.Ev.below] at hsp ⊢,
        rfl, ?_, ?_, ?_⟩
      · cases a with
        | Refused pu => exact ⟨proto, by rw [hpu pu rfl]⟩
        | _ => trivial
      · cases a <;> first | exact .nil | exact False.elim hmatch
      · cases a with
        | Done =>
          cases r with
          | unclaimed b => cases b with
            | true => exact absurd rfl hmatch
            | false => exact .nil
          | _ => exact .nil
        | Refused pu =>
          rw [hmatch]
          exact .cons (show arrivalOf dg = arrivalOf pu.datagram by rw [hpu pu rfl]) .nil
        | Up _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
      · cases a with
        | Done => simpa using hsim
        | Refused _ => simpa using hsim
        | Up _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
    | Error proto te =>
      obtain ⟨a, hrep, r, hstep, hmatch⟩ := report_sim refM mutM refP mutP rowsI addrL BOOT hRows hcfg hs te
      refine ⟨a, s, by dsimp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple, Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]; simp [hrep],
        (fun h => by subst h; exact hmatch),
        ?_, .step (.icmp (hostAddressesOf c) Udp.noTunnelPorts (erroredOf te)) (.icmp r), q,
        ⟨hhosts.symm, htp.symm⟩,
        ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_⟩
      · cases a with
        | Done => trivial
        | Up x => trivial
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => rw [hmatch]; exact .nil
        | Up x =>
          cases x with
          | Icmp _ rp e' =>
            obtain ⟨heq, rfl⟩ := hmatch
            exact .cons (by simp [upRel, heq]) .nil
          | _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => rw [hmatch]; exact .nil
        | Up x =>
          cases x with
          | Icmp _ rp e' => obtain ⟨-, rfl⟩ := hmatch; exact .nil
          | _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => simpa using hs
        | Up x => exact sim_ups hs (fun hd => by rw [handlePort_append])
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
  | ProbeDue _ pn =>
    refine ⟨.Done, s, rfl, (fun h => by cases h), trivial,
      .step (.probeDue (pathNoticeOf pn)) (.probe .declined), q,
      trivial, ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), rfl, rfl, rfl, rfl⟩,
      rfl, rfl, .nil, .nil, by simpa using hs⟩

/-! ## Prepare, pull, emit, unsent, wake, and recoverability -/

theorem hostAddr4_not_group {s4 : U32} (h : group4 s4 = ok false) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V4 (core.num.U32.to_be_bytes s4))
  simp only [lift, bind_ok, from_to_u32] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

theorem hostAddr6_not_group {s6 : U128} (h : group6 s6 = ok false) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V6 (core.num.U128.to_be_bytes s6))
  simp only [lift, bind_ok, from_to_u128] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

private theorem eq_replicate_zero_of_all {l : List U8} (h : (octs l).all (· == 0) = true) :
    l = List.replicate l.length 0#u8 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hb : b = 0#u8 := UScalar.eq_of_val_eq (by
      have := congrArg UInt8.toNat h.1; simpa [UInt8.toNat] using this)
    rw [hb, List.length_cons, List.replicate_succ]
    exact congrArg (0#u8 :: ·) (ih h.2)

theorem hostAddr4_not_zero {s4 : U32} (h : s4 ≠ 0#u32) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).zero = false := by
  cases hz : (toAddress (.V4 (core.num.U32.to_be_bytes s4))).zero
  · rfl
  · exfalso; apply h
    have heq := eq_replicate_zero_of_all hz
    have harr : core.num.U32.to_be_bytes s4 = Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8] := by
      apply Std.Array.ext
      rw [heq]; simp
    have h0 := congrArg core.num.U32.from_be_bytes harr
    rw [from_to_u32] at h0
    rw [h0]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide

theorem hostAddr6_not_zero {s6 : U128} (h : s6 ≠ 0#u128) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).zero = false := by
  cases hz : (toAddress (.V6 (core.num.U128.to_be_bytes s6))).zero
  · rfl
  · exfalso; apply h
    have heq := eq_replicate_zero_of_all hz
    have harr : core.num.U128.to_be_bytes s6 = Std.Array.make 16#usize (List.replicate 16 0#u8) := by
      apply Std.Array.ext
      rw [heq]; simp
    have h0 := congrArg core.num.U128.from_be_bytes harr
    rw [from_to_u128] at h0
    rw [h0]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    decide

/-- The configuration's `Udp.Host.Facts` are coherent (`Facts.Coherent`)
whenever `CfgOk c`, `facts.ephemeral.Permitted`, and every environment draw
is valid for `facts.ephemeral`. -/
theorem factsCoherent_of_cfg {c : Cfg} (hcfg : CfgOk c) (facts : Udp.Host.Facts)
    (hset : facts.settings = { receiveBuffer := some c.cap })
    (hsbuf : facts.sendBuffer = some c.cap)
    (hmopt : facts.maxSendOptions = some 0)
    (hhosts : facts.hostAddresses = hostAddressesOf c)
    (htp : facts.sendTunnelPorts = Udp.noTunnelPorts)
    (hfrag : facts.localFragmentation = false)
    (hsend : facts.sendFacts = sendFactsOf c)
    (hview : facts.host = hostViewOf c)
    (hef : facts.ephemeral.Permitted)
    (hdraw : ∀ k ports req, (facts.ephemeralDraw k ports req).Valid facts.ephemeral) :
    facts.Coherent := by
  have hvalid : ∀ a ∈ hostAddressesOf c, a.groupAddress = false ∧ a.zero = false := by
    intro a ha
    simp only [hostAddressesOf, List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at ha
      · simp only [hc4, ↓reduceIte, List.mem_singleton] at ha
        subst ha
        exact ⟨hostAddr4_not_group (hcfg.2.1 hc4), hostAddr4_not_zero hc4⟩
    · by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at ha
      · simp only [hc6, ↓reduceIte, List.mem_singleton] at ha
        subst ha
        exact ⟨hostAddr6_not_group (hcfg.2.2.1 hc6), hostAddr6_not_zero hc6⟩
    · simp only [List.mem_map, List.mem_filter, bne_iff_ne] at ha
      obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := ha
      exact ⟨hostAddr4_not_group (hcfg.2.2.2.1 x hx).1, hostAddr4_not_zero hx0⟩
    · simp only [List.mem_map, List.mem_filter, bne_iff_ne] at ha
      obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := ha
      exact ⟨hostAddr6_not_group (hcfg.2.2.2.2 x hx), hostAddr6_not_zero hx0⟩
  refine ⟨by rw [hview, hhosts]; rfl,
    (by rw [hset]; intro cap hc; simp only [Option.some.injEq] at hc; subst hc; exact hcfg.1),
    (by rw [hsbuf]; intro cap hc; simp only [Option.some.injEq] at hc; subst hc; exact hcfg.1),
    by rw [hhosts]; exact hvalid,
    ⟨by rw [hview]; exact hvalid, ?_⟩, hef, hdraw, fun ports boots req => ?_⟩
  · intro remote tos a hget
    rw [hview] at hget
    simp only [hostViewOf] at hget
    cases remote with
    | v4 d hd =>
      simp only [Udp.Host.Address.isV4, ↓reduceIte] at hget
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at hget
      · simp only [hc4, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact ⟨by rw [hview]; simp [hostViewOf, hostAddressesOf, hc4],
          by simp [Udp.Host.Address.sameFamily, toAddress, Udp.Host.Address.isV4]⟩
    | v6 d hd =>
      simp only [Udp.Host.Address.isV4, Bool.false_eq_true, ↓reduceIte] at hget
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at hget
      · simp only [hc6, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact ⟨by rw [hview]; simp [hostViewOf, hostAddressesOf, hc6],
          by simp [Udp.Host.Address.sameFamily, toAddress, Udp.Host.Address.isV4]⟩
  · rw [hsend, hhosts, htp, hfrag, hview, hsbuf, hmopt]
    exact ⟨rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), rfl, (fun _ => Or.inl rfl), rfl,
      fun _ _ => by simp only [sendFactsOf, hostViewOf]; cases req.destination.isV4 <;> rfl⟩

/-- Removing the head of row `k`'s list from `(List.range n).flatMap g`
matches removing that element from any permutation `L`. -/
theorem perm_flatMap_tail {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (rest L : List α)
    (hk : k < n) (hgk : g k = x :: rest) (hperm : ((List.range n).flatMap g).Perm L) :
    ∃ pre post, L = pre ++ x :: post ∧
      ((List.range n).flatMap (fun i => if i = k then rest else g i)).Perm (pre ++ post) := by
  have hstep : ∀ m, k < m →
      ((List.range m).flatMap g).Perm
        (x :: (List.range m).flatMap (fun i => if i = k then rest else g i)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton]
      by_cases e : k = m
      · subst e
        have hpre : (List.range k).flatMap (fun i => if i = k then rest else g i) =
            (List.range k).flatMap g := by
          apply List.flatMap_congr
          intro i hi
          rw [List.mem_range] at hi
          simp [show i ≠ k by omega]
        rw [hpre, hgk]
        simp only [↓reduceIte]
        exact List.perm_middle
      · have hlt : k < m := by omega
        have hne : m ≠ k := fun h => e h.symm
        simp only [hne, ↓reduceIte]
        exact ((ih hlt).append_right (g m)).trans (by simp only [List.cons_append]; exact .refl _)
  have h1 : L.Perm (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)) :=
    hperm.symm.trans (hstep n hk)
  obtain ⟨pre, post, hL⟩ := List.append_of_mem (h1.mem_iff.2 List.mem_cons_self)
  refine ⟨pre, post, hL, ?_⟩
  have h2 : (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)).Perm
      (x :: (pre ++ post)) := by
    rw [hL] at h1
    exact h1.symm.trans List.perm_middle
  exact (List.perm_cons x).1 h2

/-- A row's place is not `UNFIT`, the mark of a datagram `set_sizes` dropped. -/
theorem ne_unfit {at' n : Usize} (h : at'.val < n.val) : at' ≠ UNFIT := by
  intro e
  rw [e] at h
  have hn := n.hBounds
  simp only [UNFIT, core.num.Usize.MAX] at h
  scalar_tac

/-- A datagram `fits_family` refuses fits no `rfc/udp` send. -/
theorem not_fits_rfc (r : fictionet_core.addresses.Address) (len s4 s6 : Usize)
    (hf : fits_family r len s4 s6 ≠ ok true) :
    ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
      req.destination.isV4 = (match (generalizing := false) r with | .V4 _ => true | .V6 _ => false) →
      req.data.length = len.val → req.options = [] → req.srcPort < 65536 →
      req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
      f.mmsS = (match (generalizing := false) r with | .V4 _ => s4.val | .V6 _ => s6.val) →
      ¬ Udp.Host.SendFits f req := by
  intro f req h1 h2 h3 h4 h5 h6 hroute h7 hfits
  obtain ⟨b3, hb3, hb3v⟩ : ∃ b3, fits_family r len s4 s6 = ok b3 ∧
      (b3 = true ↔ Udp.Host.SendFits f req) := by
    revert h1 h7
    rcases r with a | a <;> intro h1 h7
    · exact UdpLayerSend.fits_family_rfc (.V4 a) len s4 s6 f req h1 h2 h3 hroute h4 h5 h6 h7
    · exact UdpLayerSend.fits_family_rfc (.V6 a) len s4 s6 f req h1 h2 h3 hroute h4 h5 h6 h7
  exact hf (by rw [hb3, hb3v.2 hfits])

/-- Popping the oldest send from socket `at'` preserves `Sim` and removes its
`(req, rep)` entry from `q.sending`. -/
theorem sim_tx_pop {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8} {q' : Queue M P}
    (hatn : at'.val < n.val) (hrow : rowsI.row s.rows at' = ok (some sock))
    (hrm : rowsI.row_mut s.rows at' = ok (some sock, back))
    (hv : View refM refP sock.tx (m :: rest) met pay)
    (hv' : View refM refP q' rest met pay)
    (turn' chosen' : Usize) (se' : Option Nr) (sea' : Usize)
    (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT) :
    ∃ req rep pre post, SendOf c pay.val m (req, rep) ∧ q.sending = pre ++ (req, rep) :: post ∧
      Sim refM refP rowsI addrL BOOT c
        ({ s with rows := back (some { sock with tx := q' }), turn := turn', chosen := chosen', send_error := se', send_error_at := sea' } : Udp X M P R AD)
        { q with host := { q.host with sent := sent' }, sending := pre ++ post, errors := errs' }
        ups n := by
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hr0 := hg at' sock hatn hrow
  obtain ⟨es0, met0, pay0, hv0, hcap0, hfa0⟩ := hr0.tx
  obtain ⟨hes, hmet, hpay⟩ := view_det hv0 hv
  rcases hes with rfl; rcases hmet with rfl; rcases hpay with rfl
  generalize hgk : g at'.val = g0 at hfa0
  cases hfa0 with
  | cons hsend hrest =>
    rename_i p grest
    rcases p with ⟨req, rep⟩
    obtain ⟨pre, post, hsplit, hperm'⟩ :=
      perm_flatMap_tail g n.val at'.val (req, rep) grest q.sending hatn hgk hperm
    set sock1 : Socket M P := { sock with tx := q' } with hsock1
    obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows at' sock back hrm sock1
    refine ⟨req, rep, pre, post, hsend, hsplit,
      ⟨hs.config.1, hs.config.2.1, hs.config.2.2.1, hs.config.2.2.2.1, hs.config.2.2.2.2.1, hsea',
        hs.config.2.2.2.2.2.2⟩,
      hs.ephemeral,
      by show rowsI.count (back (some sock1)) = ok n; rw [hcnt, hs.count],
      by show Udp.Host.udpSlotCount rowsI (back (some sock1)) = c.slotCount
         rw [udpSlotCount_row_mut rowsI hRows hs.count hrow hrm, hs.slots],
      ?_, hs.nodup, ?_, hs.heldPorts, herrs', hbound', ?_, hs.far,
      boot_replace hs.boot rfl at' sock sock1 hrow hrow' rfl rfl rfl rfl, hs.bootstrapMode⟩
    · intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        by_cases e : i = at'
        · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, sock1, hatn, (by show rowsI.row (back (some sock1)) i = _; rw [hrow']; simp),
            hpi, rfl⟩
        · exact ⟨i, si, hi, (by show rowsI.row (back (some sock1)) i = _; rw [hrow', ite_eq_right e]; exact hsi), hpi, rfl⟩
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        dsimp only at hsi
        rw [hrow'] at hsi
        by_cases e : i = at'
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, sock, hatn, hrow, hpi, rfl⟩
        · rw [ite_eq_right e] at hsi; exact ⟨i, si, hi, hsi, hpi, rfl⟩
    · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      dsimp only at hs1 hs2
      rw [hrow'] at hs1 hs2
      by_cases e1 : i1 = at'
      · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
        rw [ite_eq_right (Ne.symm hne)] at hs2
        exact hs.apart i1 i2 sock s2 hi1 hi2 hrow hs2 hp1 hp2 hne
      · rw [ite_eq_right e1] at hs1
        by_cases e2 : i2 = at'
        · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
          exact hs.apart i1 i2 s1 sock hi1 hi2 hs1 hrow hp1 hp2 hne
        · rw [ite_eq_right e2] at hs2
          exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
    · refine ⟨fun i => if i = at'.val then grest else g i, fun i si hi hsi => ?_,
        fun i hi hsi => ?_, hperm'⟩
      · dsimp only at hsi
        rw [hrow'] at hsi
        by_cases e : i = at'
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          simp only [↓reduceIte]
          exact ⟨hr0.handle, hr0.rx, rest, met0, pay0, hv', hcap0, hrest⟩
        · have hev : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact row_congr (hg i si hi hsi) rfl rfl
      · dsimp only at hsi
        rw [hrow'] at hsi
        by_cases e : i = at'
        · rw [ite_eq_left e] at hsi; simp at hsi
        · have hev : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact hgn i hi hsi

/-- A chain of factual `rfc/udp` steps from `q` to `q'`. -/
inductive RunSteps (facts : Udp.Host.Facts) :
    Udp.Host.Run → List (Udp.Host.Ev Msg) → Udp.Host.Run → Prop
  | nil {q : Udp.Host.Run} : RunSteps facts q [] q
  | cons {q q1 q2 : Udp.Host.Run} {e : Udp.Host.Ev Msg} {es : List (Udp.Host.Ev Msg)} :
      e.Factual facts q → Udp.Host.RunStep q e q1 → RunSteps facts q1 es q2 →
      RunSteps facts q (e :: es) q2

/-- Checking the sources of one socket (`Socket::check_source`) keeps `Sim`:
the socket stands for the same receive port and the same sends. -/
theorem sim_check_source {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    (hatn : at'.val < n.val) (hrow : rowsI.row s.rows at' = ok (some sock))
    (hrm : rowsI.row_mut s.rows at' = ok (some sock, back)) :
    ∃ sock', Socket.check_source refM mutM refP mutP addrL sock c.s4 c.s6 s.addresses = ok sock' ∧
      Sim refM refP rowsI addrL BOOT c ({ s with rows := back (some sock') } : Udp X M P R AD) q ups n := by
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hr0 := hg at' sock hatn hrow
  obtain ⟨sock', hck, hp, ha, hr, hrx, -, hb, htx⟩ :=
    check_source_row refM mutM refP mutP hM sock hr0.tx c.s4 c.s6 rfl rfl addrL s.addresses
      hs.config.2.2.2.2.1
  obtain ⟨hcnt, hrows⟩ := hRows.1.2 s.rows at' sock back hrm sock'
  have hpo : portOfSock sock' = portOfSock sock := by simp [portOfSock, hp, ha, hr]
  have hrow' : ∀ j, rowsI.row (back (some sock')) j =
      if j = at' then ok (some sock') else rowsI.row s.rows j := hrows
  have conv : ∀ k sk, rowsI.row (back (some sock')) k = ok (some sk) →
      ∃ sk0, rowsI.row s.rows k = ok (some sk0) ∧ portOfSock sk = portOfSock sk0 ∧
        sk.port = sk0.port := by
    intro k sk h
    rw [hrow'] at h
    by_cases e : k = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨sock, hrow, hpo, hp⟩
    · rw [ite_eq_right e] at h; exact ⟨sk, h, rfl, rfl⟩
  refine ⟨sock', hck, hs.config, hs.ephemeral,
    by show rowsI.count (back (some sock')) = ok n; rw [hcnt, hs.count],
    by show Udp.Host.udpSlotCount rowsI (back (some sock')) = c.slotCount
       rw [udpSlotCount_row_mut rowsI hRows hs.count hrow hrm, hs.slots],
    fun p => ?_, hs.nodup, fun i j si sj hi hj hsi hsj hpi hpj hij => ?_, hs.heldPorts, hs.errs,
    hs.sentBound, ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩, hs.far,
    boot_replace hs.boot rfl at' sock sock' hrow hrows hp hb ha hr, hs.bootstrapMode⟩
  · rw [hs.ports p]
    constructor
    · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
      by_cases e : i = at'
      · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        exact ⟨i, sock', hi, by show rowsI.row (back (some sock')) i = _; rw [hrow']; simp,
          by rw [hp]; exact hpi, hpo.symm⟩
      · exact ⟨i, si, hi, by show rowsI.row (back (some sock')) i = _; rw [hrow', ite_eq_right e]; exact hsi,
          hpi, rfl⟩
    · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
      obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
      exact ⟨i, si0, hi, hsi0, by rw [← hpi']; exact hpi, hpoi⟩
  · show ¬ (portOfSock si).Overlaps (portOfSock sj)
    obtain ⟨si0, hsi0, hpoi, hpi'⟩ := conv i si hsi
    obtain ⟨sj0, hsj0, hpoj, hpj'⟩ := conv j sj hsj
    rw [hpoi, hpoj]
    exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 (by rw [← hpi']; exact hpi) (by rw [← hpj']; exact hpj) hij
  · change rowsI.row (back (some sock')) j = ok (some sj) at hsj
    rw [hrow'] at hsj
    by_cases e : j = at'
    · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
      obtain ⟨es, met, pay, hv, hcap, hdg, h0, hheld⟩ := hr0.rx
      have hent : heldOfEntry sock' pay.val = heldOfEntry sock pay.val := by
        funext m; simp [heldOfEntry, hpo, hp]
      refine ⟨by rw [hr0.handle, hp, hpo], ⟨es, met, pay, by rw [hrx]; exact hv, hcap, hdg,
        fun e => h0 (by rw [← hp]; exact e), fun e => ?_⟩, htx⟩
      rw [hent, hpo]
      exact hheld (by rw [← hp]; exact e)
    · rw [ite_eq_right e] at hsj
      exact row_congr (hg j sj hj hsj) rfl rfl
  · change rowsI.row (back (some sock')) j = ok none at hsj
    rw [hrow'] at hsj
    by_cases e : j = at'
    · subst e; simp at hsj
    · rw [ite_eq_right e] at hsj; exact hgn j hj hsj

/-- `first_copy` answers what `first` answers. -/
theorem first_copy_eq {X M P R AD : Type} (mem : memory.Memory X M P R AD) (self : Udp X M P R AD)
    (at' : Usize) (o : Option Meta) (h : Udp.first mem self at' = ok o) :
    Udp.first_copy mem self at' = ok o := by
  unfold Udp.first_copy
  rw [h]
  cases o <;> simp [bind_ok]

/-- `awaits_source` answers `false` for a datagram that does not fit. -/
theorem awaits_source_false {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (m : Meta)
    (hf : fits_family m.remote m.len self.size4_max self.size6_max = ok false) :
    Udp.awaits_source mem self m = ok false := by
  unfold Udp.awaits_source
  rcases hl : m.local with u | u <;> rcases hr : m.remote with y | y <;> rw [hr] at hf <;>
    simp [lift, hf]

/-- `held_source` answers `false` for a datagram that does not fit. -/
theorem held_source_false_of_unfit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (m : Meta)
    (hA : UdpQueue.AddrReads mem.AddressListInst self.addresses)
    (hf : fits_family m.remote m.len self.size4_max self.size6_max = ok false) :
    Udp.held_source mem self m = ok false := by
  obtain ⟨b, hb⟩ := UdpQueue.same_family_total m.local m.remote
  obtain ⟨sc, hsc⟩ := UdpQueue.check_total mem.AddressListInst self.source4 self.source6
    self.addresses hA m.local
  unfold Udp.held_source
  simp only [hb, hsc, hf, bind_ok]
  cases sc <;> simp

theorem runs_of_runSteps {facts : Udp.Host.Facts} {l es : List (Udp.Host.Ev Msg)}
    {q q' : Udp.Host.Run}
    (hr : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (hs : RunSteps facts q es q') :
    Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ es) q' := by
  induction hs generalizing l with
  | nil => simpa using hr
  | @cons _ _ _ e es hf hstep _ ih =>
    rw [show l ++ (e :: es) = (l ++ [e]) ++ es by simp]
    exact ih (Rfc.Runs.snoc hr ⟨hf, hstep⟩)

/-- Changing only `Socket.deferred` preserves `Row`. -/
theorem row_deferred_congr {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {c : Cfg} {q : Udp.Host.Run} {ups : List Up'}
    {i : Usize} {s : Socket M P} {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (hr : Row refM refP c q ups i s g) (d : Bool) :
    Row refM refP c q ups i { s with deferred := d } g :=
  ⟨hr.handle, hr.rx, hr.tx⟩

/-- `Udp.clear_deferred_loop` clears `deferred := false` on every populated socket
from `at'` up to `count`, preserving row count, slot count, and all other fields. -/
theorem clear_deferred_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) (count : Usize) :
    ∀ (k : Nat) (at' : Usize) (rows : R), count.val - at'.val = k → at'.val ≤ count.val →
      rowsI.count rows = ok count →
      ∃ rows', Udp.clear_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          rows count at' = ok rows' ∧
        rowsI.count rows' = ok count ∧
        Udp.Host.udpSlotCount rowsI rows' = Udp.Host.udpSlotCount rowsI rows ∧
        (∀ i, i.val < at'.val → rowsI.row rows' i = rowsI.row rows i) ∧
        (∀ i, at'.val ≤ i.val → i.val < count.val →
          (rowsI.row rows i = ok none → rowsI.row rows' i = ok none) ∧
          (∀ sock, rowsI.row rows i = ok (some sock) →
            rowsI.row rows' i = ok (some { sock with deferred := false }))) := by
  intro k
  induction k with
  | zero =>
    intro at' rows hk hle hcnt
    have hlt : ¬ at' < count := by scalar_tac
    refine ⟨rows, by rw [Udp.clear_deferred_loop]; simp [hlt], hcnt, rfl, fun _ _ => rfl,
      fun i hi1 hi2 => by omega⟩
  | succ k ih =>
    intro at' rows hk hle hcnt
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 rows at'
    rcases o with _ | sock
    · have hback := hRows.2.2 rows at' back hrm
      obtain ⟨rows', hloop, hcnt', hslots', hpre, hpost⟩ :=
        ih at1 rows (by omega) (by omega) hcnt
      refine ⟨rows', by rw [Udp.clear_deferred_loop]; simp [hlt, hrm, hback, hat1, hloop],
        hcnt', hslots', fun i hi => hpre i (by omega), fun i hi1 hi2 => ?_⟩
      by_cases e : i = at'
      · subst e
        exact ⟨fun _ => (hpre i (by omega)).trans hro, fun sock hs => by rw [hro] at hs; simp at hs⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact hpost i (by omega) hi2
    · set sock1 : Socket M P := { sock with deferred := false } with hsock1
      obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 rows at' sock back hrm sock1
      have hslots1 : Udp.Host.udpSlotCount rowsI (back (some sock1)) =
          Udp.Host.udpSlotCount rowsI rows :=
        udpSlotCount_row_mut rowsI hRows hcnt hro hrm
      obtain ⟨rows', hloop, hcnt', hslots', hpre, hpost⟩ :=
        ih at1 (back (some sock1)) (by omega) (by omega) (by rw [hcnt1, hcnt])
      refine ⟨rows', ?_, hcnt', by rw [hslots', hslots1], fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · rw [Udp.clear_deferred_loop]
        simp [hlt, hrm, hat1, hsock1]
        exact hloop
      · rw [hpre i (by omega), hrow1, ite_eq_right (fun e => by subst e; omega)]
      · by_cases e : i = at'
        · subst e
          refine ⟨fun h => by rw [hro] at h; simp at h, fun sock' hs => ?_⟩
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
          rw [hpre i (by omega), hrow1]; simp [hsock1]
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          have hri := hpost i (by omega) hi2
          rw [hrow1, ite_eq_right e] at hri
          exact hri

/-- `Udp.clear_deferred` clears `deferred_at` to `U64.MAX` and clears `deferred`
on every populated socket, preserving `Sim` with no RFC state change. -/
theorem clear_deferred_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) :
    ∃ s',
      Udp.clear_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s = ok s' ∧
      Sim refM refP rowsI addrL BOOT c s' q ups n ∧
      s'.deferred_at = core.num.U64.MAX ∧
      s'.turn = s.turn ∧ s'.chosen = s.chosen ∧
      s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at ∧
      (∀ i, i.val < n.val →
        (rowsI.row s.rows i = ok none → rowsI.row s'.rows i = ok none) ∧
        (∀ sock, rowsI.row s.rows i = ok (some sock) →
          rowsI.row s'.rows i = ok (some { sock with deferred := false }))) := by
  obtain ⟨rows', hloop, hcnt', hslots', -, hpost⟩ :=
    clear_deferred_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hRows n n.val 0#usize s.rows
      (by simp) (by simp) hs.count
  have hrow_rel : ∀ i, i.val < n.val →
      (rowsI.row s.rows i = ok none → rowsI.row rows' i = ok none) ∧
      (∀ sock, rowsI.row s.rows i = ok (some sock) →
        rowsI.row rows' i = ok (some { sock with deferred := false })) :=
    fun i hi => hpost i (by simp) hi
  have hrow_back : ∀ i s', i.val < n.val → rowsI.row rows' i = ok (some s') →
      ∃ s0, rowsI.row s.rows i = ok (some s0) ∧ s' = { s0 with deferred := false } := by
    intro i s' hi hsi
    obtain ⟨o, -, hro, -⟩ := hRows.1.1 s.rows i
    rcases o with _ | s0
    · rw [(hrow_rel i hi).1 hro] at hsi; simp at hsi
    · have h1 := (hrow_rel i hi).2 s0 hro
      rw [h1, Result.ok.injEq, Option.some.injEq] at hsi
      exact ⟨s0, hro, hsi.symm⟩
  have hrow_none_back : ∀ i, i.val < n.val → rowsI.row rows' i = ok none →
      rowsI.row s.rows i = ok none := by
    intro i hi hni
    obtain ⟨o, -, hro, -⟩ := hRows.1.1 s.rows i
    rcases o with _ | s0
    · exact hro
    · rw [(hrow_rel i hi).2 s0 hro] at hni; simp at hni
  refine ⟨{ s with rows := rows', deferred_at := core.num.U64.MAX }, ?_, ?_, rfl, rfl, rfl, rfl, rfl, hrow_rel⟩
  · unfold Udp.clear_deferred
    simp [hs.count, hloop]
  · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    refine ⟨hs.config, hs.ephemeral, hcnt', by rw [hslots', hs.slots], ?_, hs.nodup, ?_,
      hs.heldPorts, hs.errs, hs.sentBound, ?_, hs.far,
      boot_congr hs.boot rfl
        (fun i s0 hi hro => ⟨_, (hrow_rel i hi).2 s0 hro, rfl, rfl, rfl, rfl⟩)
        (fun i s' hi hro' => by
          obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hro'
          exact ⟨s0, hro, rfl, rfl, rfl, rfl⟩), hs.bootstrapMode⟩
    · intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, s0, hi, hro, hp0, hp⟩
        exact ⟨i, { s0 with deferred := false }, hi, (hrow_rel i hi).2 s0 hro, hp0, hp⟩
      · rintro ⟨i, s', hi, hro', hp0, hp⟩
        obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hro'
        exact ⟨i, s0, hi, hro, hp0, hp⟩
    · intro i j si sj hi hj hsi hsj hpi hpj hij
      obtain ⟨si0, hsi0, rfl⟩ := hrow_back i si hi hsi
      obtain ⟨sj0, hsj0, rfl⟩ := hrow_back j sj hj hsj
      exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 hpi hpj hij
    · refine ⟨g, fun i s' hi hsi => ?_, fun i hi hni => hgn i hi (hrow_none_back i hi hni), hperm⟩
      obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hsi
      exact row_deferred_congr (hg i s0 hi hro) false

/-- `Udp.next_sender_deferred_loop` scans `count` rows starting at `a0`,
returning the first populated row with `tx.len > 0` and `deferred = false`. -/
theorem next_sender_deferred_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (t : R) (count : Usize) (a0 : Nat) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' seen : Usize), count.val - seen.val = k → seen.val ≤ count.val →
      (seen.val < count.val → at'.val = (a0 + seen.val) % count.val) →
      ∃ r, Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          t count at' seen = ok r ∧
        match r with
        | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ s.deferred = false
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (a0 + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
            s.tx.len = 0#usize ∨ s.deferred = true := by
  intro k
  induction k with
  | zero =>
    intro at' seen hk _ _
    refine ⟨none, ?_, fun k' hk1 hk2 => by omega⟩
    rw [Udp.next_sender_deferred_loop]
    have : ¬ seen < count := by scalar_tac
    simp only [this, ↓reduceIte]
  | succ k ih =>
    intro at' seen hk hle hat
    have hlt : seen < count := by scalar_tac
    have hatv := hat (by scalar_tac)
    have hc0 : 0 < count.val := by scalar_tac
    have hatlt : at'.val < count.val := by rw [hatv]; exact Nat.mod_lt _ hc0
    obtain ⟨seen1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hs1v ha1v
    have hnext : ∃ nx : Usize,
        (if at1 = count then
          Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
            t count 0#usize seen1
        else
          Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
            t count at1 seen1) =
          Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
            t count nx seen1 ∧
        (seen1.val < count.val → nx.val = (a0 + seen1.val) % count.val) := by
      by_cases he : at1 = count
      · refine ⟨0#usize, by simp [he], fun _ => ?_⟩
        have hv : at1.val = count.val := by rw [he]
        have : (a0 + seen.val) % count.val + 1 = count.val := by rw [← hatv]; omega
        have hd := Nat.div_add_mod (a0 + seen.val) count.val
        have e : a0 + seen.val + 1 = count.val * ((a0 + seen.val) / count.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        show (0#usize).val = _
        rw [hs1v, ← Nat.add_assoc, e, Nat.mul_mod_right]; rfl
      · refine ⟨at1, by simp [he], fun _ => ?_⟩
        have hv : at1.val ≠ count.val := fun e => he (UScalar.eq_of_val_eq e)
        rw [ha1v, hatv, hs1v, ← Nat.add_assoc]
        have h1 : (a0 + seen.val) % count.val + 1 < count.val := by rw [← hatv]; omega
        rw [Nat.add_mod (a0 + seen.val) 1, Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact (Nat.mod_eq_of_lt h1).symm
    obtain ⟨nx, hnx, hnxv⟩ := hnext
    obtain ⟨r, hr, hm⟩ := ih nx seen1 (by omega) (by omega) hnxv
    obtain ⟨o, ho⟩ := hrow at'
    have rest : (∀ s, rowsI.row t at' = ok (some s) → s.tx.len = 0#usize ∨ s.deferred = true) →
        (match (generalizing := false) r with
          | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
              s.tx.len ≠ 0#usize ∧ s.deferred = false
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (a0 + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
              s.tx.len = 0#usize ∨ s.deferred = true) := by
      intro hhere
      rcases r with _ | j
      · intro k' hk1 hk2 j hj s hs
        by_cases e : k' = seen.val
        · subst e
          have : j = at' := UScalar.eq_of_val_eq (by rw [hj, hatv])
          subst this
          exact hhere s hs
        · exact hm k' (by omega) hk2 j hj s hs
      · exact hm
    rcases o with _ | s
    · refine ⟨r, ?_, rest (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.next_sender_deferred_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hs1, ha1]
      rw [hnx, hr]
    · by_cases hlen : s.tx.len > 0#usize
      · have hne : s.tx.len ≠ 0#usize := by
          intro e; have : 0 < s.tx.len.val := hlen; rw [e] at this; simp at this
        cases hdef : s.deferred with
        | false =>
          refine ⟨some at', ?_, hatlt, s, ho, hne, hdef⟩
          rw [Udp.next_sender_deferred_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, Bool.false_eq_true]
        | true =>
          refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
          · rw [Udp.next_sender_deferred_loop]
            simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, hs1, ha1]
            rw [hnx, hr]
          · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'
            exact Or.inr hdef
      · have hlenv : s.tx.len.val = 0 := by
          have : ¬ (0 < s.tx.len.val) := hlen; omega
        refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
        · rw [Udp.next_sender_deferred_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hs1, ha1]
          rw [hnx, hr]
        · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'
          exact Or.inl (UScalar.eq_of_val_eq (by rw [hlenv]; rfl))

/-- Shared sender-selection step used by both `Takes.pull` and `Layer.prepare`:
clears deferrals when `now ≠ deferred_at` and selects the next ready row,
preserving `Sim` and guaranteeing idempotence when re-evaluated at the same `now`. -/
theorem select_sender_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) :
    ∃ s1 r,
      (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) s now
        ok (u2, at1)) = ok (s1, r) ∧
      Sim refM refP rowsI addrL BOOT c s1 q ups n ∧
      s1.send_error = s.send_error ∧ s1.send_error_at = s.send_error_at ∧
      s1.turn = s.turn ∧
      (s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now) ∧
      (s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at → s1.deferred_at = core.num.U64.MAX) ∧
      (∀ u : Udp X M P R AD, u.rows = s1.rows → u.turn = s1.turn → u.deferred_at = s1.deferred_at →
        (if u.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) u
          ok (u, at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) u now
          ok (u2, at1)) = ok (u, r)) ∧
      match r with
      | some at' => at'.val < n.val ∧ ∃ sock, rowsI.row s1.rows at' = ok (some sock) ∧
          sock.tx.len ≠ 0#usize
      | none => ∀ i sock, i.val < n.val → rowsI.row s1.rows i = ok (some sock) →
          sock.tx.len = 0#usize ∨
            (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true) := by
  have hnext_of : ∀ (u : Udp X M P R AD), rowsI.count u.rows = ok n →
      ∃ r, Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) u = ok r ∧
        (∀ u' : Udp X M P R AD, u'.rows = u.rows → u'.turn = u.turn →
          Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) u' = ok r) ∧
        match r with
        | some at' => at'.val < n.val ∧ ∃ sock, rowsI.row u.rows at' = ok (some sock) ∧
            sock.tx.len ≠ 0#usize
        | none => ∀ i sock, i.val < n.val → rowsI.row u.rows i = ok (some sock) →
            sock.tx.len = 0#usize := by
    intro u hucnt
    have hrow : ∀ i, ∃ o, rowsI.row u.rows i = ok o := fun i => by
      obtain ⟨o, _, h, _⟩ := hRows.1.1 u.rows i; exact ⟨o, h⟩
    set a0 : Usize := if u.turn < n then u.turn else 0#usize with ha0
    obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT u.rows n a0.val
      hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
        simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
        rw [Nat.mod_eq_of_lt]
        rw [ha0]; split
        · scalar_tac
        · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
    have hns : ∀ u' : Udp X M P R AD, u'.rows = u.rows → u'.turn = u.turn →
        Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) u' = ok r := by
      intro u' hr' ht'
      unfold Udp.next_sender
      simp only [hr', ht', hucnt, bind_ok]
      rw [show (if u.turn < n then ok u.turn else ok 0#usize : Result Usize) = ok a0 by
        rw [ha0]; split <;> rfl, bind_ok]
      exact hr
    refine ⟨r, hns u rfl rfl, hns, ?_⟩
    rcases r with _ | at'
    · intro i sock hi hsi
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm sock hsi
    · exact hm
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hns, hns', hm⟩ := hnext_of s hs.count
    refine ⟨s, r, by simp [hdef, hns], hs, rfl, rfl, rfl, Or.inl hdef,
      fun h => absurd hdef h,
      fun u hr ht hd => by simp [hd, hdef, hns' u hr ht], ?_⟩
    rcases r with _ | at'
    · intro i sock hi hsi; exact Or.inl (hm i sock hi hsi)
    · exact hm
  · by_cases hnow : now = s.deferred_at
    · have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
        obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
      set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
      obtain ⟨r, hr, hm⟩ := next_sender_deferred_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT
        s.rows n a0.val hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
          simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
          rw [Nat.mod_eq_of_lt]
          rw [ha0]; split
          · scalar_tac
          · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
      have hnsd : ∀ u' : Udp X M P R AD, u'.rows = s.rows → u'.turn = s.turn →
          Udp.next_sender_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) u' = ok r := by
        intro u' hr' ht'
        unfold Udp.next_sender_deferred
        simp only [hr', ht', hs.count, bind_ok]
        rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
          rw [ha0]; split <;> rfl, bind_ok]
        exact hr
      have hbne : (now != s.deferred_at) = false := by simp [hnow]
      refine ⟨s, r, ?_, hs, rfl, rfl, rfl, Or.inr hnow.symm,
        fun _ hne => absurd hnow hne, fun u hr' ht' hd' => ?_, ?_⟩
      · simp only [hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hbne, hnsd s rfl rfl]
      · simp only [hd', hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hd', hbne, hnsd u hr' ht']
      · rcases r with _ | at'
        · intro i sock hi hsi
          obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
          rcases hm k (by simp) hk i hkv.symm sock hsi with h0 | hd
          · exact Or.inl h0
          · exact Or.inr ⟨hnow.symm, hdef, hd⟩
        · exact ⟨hm.1, let ⟨sock, hsock, hne, _⟩ := hm.2; ⟨sock, hsock, hne⟩⟩
    · obtain ⟨s1, hclr, hsim1, hd1, ht1, -, hse1, hsea1, -⟩ :=
        clear_deferred_spec refM mutM refP mutP rowsI addrL BOOT hRows hs
      obtain ⟨r, hns, hns', hm⟩ := hnext_of s1 hsim1.count
      have hbne : (now != s.deferred_at) = true := by simp [hnow]
      refine ⟨s1, r, ?_, hsim1, hse1, hsea1, ht1, Or.inl hd1, fun _ _ => hd1,
        fun u hr' ht' hd' => by simp [hd', hd1, hns' u hr' ht'], ?_⟩
      · simp only [hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hbne, hclr, hns]
      · rcases r with _ | at'
        · intro i sock hi hsi; exact Or.inl (hm i sock hi hsi)
        · exact hm

/-- `Layer.deferred` marks the chosen socket deferred at `now` (when `chosen < count`
and `now < U64.MAX`) and advances `turn`, preserving `Sim` with no RFC change. -/
theorem deferred_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) :
    ∃ s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s now = ok s' ∧
      Sim refM refP rowsI addrL BOOT c s' q ups n := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen
  simp only [hs.count, bind_ok]
  by_cases hcond : ((s.chosen < n) && (now < core.num.U64.MAX)) = true
  · simp only [hcond, ↓reduceIte]
    have hlt : s.chosen.val < n.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.1
    obtain ⟨next, hnext, -⟩ := usize_succ s.chosen n hlt
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows s.chosen
    rcases o with _ | sock
    · have hback := hRows.2.2 s.rows s.chosen back hrm
      by_cases hnl : next < n
      · refine ⟨{ s with turn := next, chosen := core.num.Usize.MAX, deferred_at := now }, ?_,
          ⟨hs.config, hs.ephemeral, hs.count, hs.slots, hs.ports, hs.nodup,
            hs.apart, hs.heldPorts, hs.errs, hs.sentBound, hs.rows, hs.far, hs.boot, hs.bootstrapMode⟩⟩
        simp [hrm, hback, hnext, hnl]; intro h; scalar_tac
      · refine ⟨{ s with turn := 0#usize, chosen := core.num.Usize.MAX, deferred_at := now }, ?_,
          ⟨hs.config, hs.ephemeral, hs.count, hs.slots, hs.ports, hs.nodup,
            hs.apart, hs.heldPorts, hs.errs, hs.sentBound, hs.rows, hs.far, hs.boot, hs.bootstrapMode⟩⟩
        simp [hrm, hback, hnext, hnl]; intro h; scalar_tac
    · set sock1 : Socket M P := { sock with deferred := true } with hsock1
      obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 s.rows s.chosen sock back hrm sock1
      have hslots1 : Udp.Host.udpSlotCount rowsI (back (some sock1)) =
          Udp.Host.udpSlotCount rowsI s.rows :=
        udpSlotCount_row_mut rowsI hRows hs.count hro hrm
      set s_next : Udp X M P R AD :=
        { s with
          rows := back (some sock1)
          turn := if next < n then next else 0#usize
          chosen := core.num.Usize.MAX
          deferred_at := now } with hs_next
      have hsim_rows : Sim refM refP rowsI addrL BOOT c s_next q ups n := by
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        refine ⟨hs.config, hs.ephemeral, by rw [hcnt1, hs.count], by rw [hslots1, hs.slots],
          ?_, hs.nodup, ?_, hs.heldPorts, hs.errs, hs.sentBound, ?_, hs.far,
          boot_replace hs.boot rfl s.chosen sock sock1 hro hrow1 rfl rfl rfl rfl, hs.bootstrapMode⟩
        · intro p
          rw [hs.ports p]
          constructor
          · rintro ⟨i, s0, hi, hri, hp0, hp⟩
            by_cases e : i = s.chosen
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hri; subst hri
              exact ⟨s.chosen, sock1, hi, by rw [hrow1]; simp, hp0, hp⟩
            · exact ⟨i, s0, hi, by rw [hrow1]; simp [e, hri], hp0, hp⟩
          · rintro ⟨i, s', hi, hri', hp0, hp⟩
            rw [hrow1] at hri'
            by_cases e : i = s.chosen
            · subst e
              simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hri'; subst hri'
              exact ⟨s.chosen, sock, hi, hro, hp0, hp⟩
            · simp only [e, ↓reduceIte] at hri'
              exact ⟨i, s', hi, hri', hp0, hp⟩
        · intro i j si sj hi hj hsi hsj hpi hpj hij
          rw [hrow1] at hsi hsj
          by_cases ei : i = s.chosen <;> by_cases ej : j = s.chosen
          · exact absurd (ei.trans ej.symm) hij
          · subst ei
            simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
            simp only [ej, ↓reduceIte] at hsj
            exact hs.apart s.chosen j sock sj hi hj hro hsj hpi hpj hij
          · subst ej
            simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            simp only [ei, ↓reduceIte] at hsi
            exact hs.apart i s.chosen si sock hi hj hsi hro hpi hpj hij
          · simp only [ei, ej, ↓reduceIte] at hsi hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
        · refine ⟨g, fun i s' hi hsi => ?_, fun i hi hni => ?_, hperm⟩
          · rw [hrow1] at hsi
            by_cases e : i = s.chosen
            · subst e
              simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              exact row_deferred_congr (hg s.chosen sock hi hro) true
            · simp only [e, ↓reduceIte] at hsi
              exact hg i s' hi hsi
          · rw [hrow1] at hni
            by_cases e : i = s.chosen
            · subst e; simp at hni
            · simp only [e, ↓reduceIte] at hni
              exact hgn i hi hni
      refine ⟨s_next, ?_, hsim_rows⟩
      by_cases hnl : next < n
      · simp [hrm, hnext, hnl, hsock1, hs_next]; intro h; scalar_tac
      · simp [hrm, hnext, hnl, hsock1, hs_next]; intro h; scalar_tac
  · simp only [hcond, ↓reduceIte]
    exact ⟨{ s with chosen := core.num.Usize.MAX }, rfl,
      ⟨hs.config, hs.ephemeral, hs.count, hs.slots, hs.ports, hs.nodup, hs.apart, hs.heldPorts,
        hs.errs, hs.sentBound, hs.rows, hs.far, hs.boot, hs.bootstrapMode⟩⟩

/-- `Layer.unblocked` clears all deferrals when `deferred_at ≠ U64.MAX` and is a
no-op otherwise, preserving `Sim` with no RFC state change. -/
theorem unblocked_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) :
    ∃ s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s = ok s' ∧
      Sim refM refP rowsI addrL BOOT c s' q ups n := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [hdef], hs⟩
  · obtain ⟨s', hclr, hsim', -⟩ := clear_deferred_spec refM mutM refP mutP rowsI addrL BOOT hRows hs
    exact ⟨s', by simp [hdef, hclr], hsim'⟩

/-- `Udp.wake_deferred_loop` returns `0` if any non-deferred socket in `[at', count)`
has a queued datagram, `U64.MAX - 1` if only deferred sockets (or `anyDef`) do,
and `U64.MAX` otherwise. -/
theorem wake_deferred_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (t : R) (count : Usize) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize) (anyDef : Bool), count.val - at'.val = k → at'.val ≤ count.val →
      ∃ w : U64,
        Udp.wake_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          t count anyDef at' = ok w ∧
        (w = core.num.U64.MAX →
          anyDef = false ∧
          ∀ i sock, at'.val ≤ i.val → i.val < count.val → rowsI.row t i = ok (some sock) →
            sock.tx.len = 0#usize) ∧
        ((∀ i sock, at'.val ≤ i.val → i.val < count.val → rowsI.row t i = ok (some sock) →
            sock.tx.len = 0#usize) → anyDef = false → w = core.num.U64.MAX) ∧
        ((∀ i sock, at'.val ≤ i.val → i.val < count.val → rowsI.row t i = ok (some sock) →
            sock.tx.len = 0#usize ∨ sock.deferred = true) →
          w ≠ core.num.U64.MAX → w.val = U64.max - 1) := by
  have hmax_sub : ∃ u : U64, core.num.U64.MAX - 1#u64 = ok u ∧ u.val = U64.max - 1 := by
    obtain ⟨u, hu, huv, -⟩ := ok_of_spec (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by
      simp [core.num.U64.MAX, U64.max_eq, U64.rMax]))
    refine ⟨u, hu, ?_⟩
    have hm : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    have h1 : (1#u64).val = 1 := rfl
    omega
  intro k
  induction k with
  | zero =>
    intro at' anyDef hk hle
    have hlt : ¬ at' < count := by scalar_tac
    cases anyDef with
    | false =>
      refine ⟨core.num.U64.MAX, by rw [Udp.wake_deferred_loop]; simp [hlt],
        fun _ => ⟨rfl, fun i _ h1 h2 => by omega⟩, fun _ _ => rfl,
        fun _ hne => absurd rfl hne⟩
    | true =>
      obtain ⟨u, hu, huv⟩ := hmax_sub
      have hune : u ≠ core.num.U64.MAX := fun e => by
        have := congrArg UScalar.val e
        rw [huv] at this
        simp [core.num.U64.MAX, U64.max_eq, U64.rMax] at this
      refine ⟨u, by rw [Udp.wake_deferred_loop]; simp [hlt, hu],
        fun e => absurd e hune, (fun _ h => by cases h), fun _ _ => huv⟩
  | succ k ih =>
    intro at' anyDef hk hle
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, ho⟩ := hrow at'
    rcases o with _ | s
    · obtain ⟨w, hw, h1, h2, h3⟩ := ih at1 anyDef (by omega) (by omega)
      refine ⟨w, by rw [Udp.wake_deferred_loop]; simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hw],
        ?_, ?_, ?_⟩
      · intro hwm
        obtain ⟨had, hall⟩ := h1 hwm
        refine ⟨had, fun i sock hi1 hi2 hsi => ?_⟩
        by_cases e : i = at'
        · subst e; rw [ho] at hsi; simp at hsi
        · exact hall i sock (by have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hi2 hsi
      · intro hall had
        exact h2 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) had
      · intro hall hne
        exact h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne
    · by_cases hlen : s.tx.len > 0#usize
      · have hne0 : s.tx.len ≠ 0#usize := by
          intro e; have : 0 < s.tx.len.val := hlen; rw [e] at this; simp at this
        cases hdef : s.deferred with
        | false =>
          have h0ne : (0#u64 : U64) ≠ core.num.U64.MAX := by decide
          refine ⟨0#u64, by
              rw [Udp.wake_deferred_loop]
              simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, Bool.false_eq_true],
            fun e => absurd e h0ne,
            fun hall _ => absurd (hall at' s (le_refl _) hltv ho) hne0,
            fun hall _ => by
              rcases hall at' s (le_refl _) hltv ho with h0 | hd
              · exact absurd h0 hne0
              · rw [hdef] at hd; cases hd⟩
        | true =>
          obtain ⟨w, hw, h1, h2, h3⟩ := ih at1 true (by omega) (by omega)
          refine ⟨w, by
              rw [Udp.wake_deferred_loop]
              simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, hat1, hw],
            (fun hwm => by obtain ⟨htr, -⟩ := h1 hwm; cases htr),
            fun hall _ => absurd (hall at' s (le_refl _) hltv ho) hne0,
            fun hall hne => h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne⟩
      · have hlen0 : s.tx.len = 0#usize := UScalar.eq_of_val_eq (by
          have : ¬ (0 < s.tx.len.val) := hlen; show s.tx.len.val = 0; omega)
        obtain ⟨w, hw, h1, h2, h3⟩ := ih at1 anyDef (by omega) (by omega)
        refine ⟨w, by
            rw [Udp.wake_deferred_loop]
            simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hat1, hw],
          ?_, ?_, ?_⟩
        · intro hwm
          obtain ⟨had, hall⟩ := h1 hwm
          refine ⟨had, fun i sock hi1 hi2 hsi => ?_⟩
          by_cases e : i = at'
          · subst e; rw [ho, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact hlen0
          · exact hall i sock (by have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hi2 hsi
        · intro hall had
          exact h2 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) had
        · intro hall hne
          exact h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne

/-- `Takes.pull` hands up any queued IP SEND refusal under `rfc/udp`'s
`deliverError` rule (RFC 1122 3.4, 4.1.4), or refuses up a queued send that no
longer fits IP's `MMS_S` under `rfc/udp`'s `failSend` rule (RFC 1191 6.2; RFC
8201 5.2), checking its socket's sources again (`unsendable`), preserving
`Sim`. -/
theorem pull_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ p s' es q',
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩).pull s now = ok (p, s') ∧
      (∀ e ∈ es, e.Factual facts q) ∧
      (es = [] ∧ q' = q ∨ ∃ e, es = [e] ∧ Udp.Host.RunStep (Message := Msg) q e q') ∧
      es.flatMap Udp.Host.Ev.below = [] ∧ es.flatMap Udp.Host.Ev.above = [] ∧
      List.Forall₂ upRel (match p with | .Up x => [.record x] | _ => []) (es.flatMap Udp.Host.Ev.up) ∧
      es.flatMap Udp.Host.Ev.down = [] ∧
      Sim refM refP rowsI addrL BOOT c s' q' (ups ++ (match p with | .Up x => [.record x] | _ => [])) n ∧
      p ≠ .Taken := by
  cases hse : s.send_error with
  | some f =>
    have herrs : q.errors = [ipSendRefusalOf f] := by rw [hs.errs, hse]
    have hpos : 0 < q.host.sent := by have := hs.sentBound; rw [herrs] at this; simp at this; omega
    have hU : s.send_error_at ≠ UNFIT := by
      rcases hs.config.2.2.2.2.2.1 with h | h
      · rw [hse] at h; cases h
      · exact h
    let st0 := q.host
    set q' : Udp.Host.Run := { q with host := { st0 with sent := st0.sent - 1 }, errors := [] }
    refine ⟨.Up (.IpResult (some s.send_error_at) (.Refused f)), { s with send_error := none },
      [.deliverError (ipSendRefusalOf f)], q', ?_,
      fun e he => by simp at he; subst he; trivial,
      Or.inr ⟨_, rfl, ⟨[], [], herrs, rfl⟩, ⟨hpos, rfl, rfl⟩, rfl, rfl⟩,
      rfl, rfl, .cons rfl .nil, rfl, ?_, fun h => by cases h⟩
    · simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
        hse, hU]
    · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
      refine ⟨⟨hs.config.1, hs.config.2.1, hs.config.2.2.1, hs.config.2.2.2.1, hs.config.2.2.2.2.1,
          Or.inl rfl, hs.config.2.2.2.2.2.2⟩, hs.ephemeral, hs.count, hs.slots, hs.ports, hs.nodup, hs.apart, hs.heldPorts, rfl,
        by simp [q'], ⟨g, fun i si hi hsi => row_congr (hg i si hi hsi) rfl (by rw [handlePort_append]),
          fun i hi hsi => by rw [handlePort_append]; exact hgn i hi hsi, hperm⟩,
        fun i hi => by rw [handlePort_append]; exact hs.far i hi, hs.boot, hs.bootstrapMode⟩
  | none =>
    obtain ⟨s1, r, hsel, hsim1, hse1, -, -, -, -, -, hm⟩ :=
      select_sender_spec refM mutM refP mutP rowsI addrL BOOT hRows hs now
    rcases r with _ | at'
    · refine ⟨.Nothing, s1, [], q, ?_, (fun _ h => by cases h), Or.inl ⟨rfl, rfl⟩, rfl, rfl, .nil, rfl,
        (by simpa using hsim1), fun h => by cases h⟩
      simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
        hse, bind_ok]
      rw [hsel]; simp
    · obtain ⟨hatn, sock, hsock, hne⟩ := hm
      obtain ⟨g, hg, hgn, hperm⟩ := hsim1.rows
      obtain ⟨es0, met, pay, hv, -, hfa⟩ := (hg at' sock hatn hsock).tx
      cases es0 with
      | nil =>
        exfalso; apply hne; apply UScalar.eq_of_val_eq; simpa using hv.len
      | cons m rest =>
        have hfr := front_view refM mutM refP mutP hv
        have hfirst : Udp.first ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 at' = ok (some m) := by
          unfold Udp.first; simp [hsock, hfr]
        obtain ⟨hB, hBp, -⟩ := hsim1.boot
        have hrow1 : ∀ i, ∃ o, rowsI.row s1.rows i = ok o := fun i => by
          obtain ⟨o, _, h, _⟩ := hRows.1.1 s1.rows i; exact ⟨o, h⟩
        have hunsp : unspecified_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
            memory.Memory X M P R AD) m s1.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
          rw [hB]; exact unspecified_source_spec c.boot refM mutM refP mutP rowsI addrL m s1.bootstrap hsim1.bootstrapMode
        by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
        · -- Queued from 0.0.0.0 under the bootstrap permission.
          have hus : unspecified_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
              memory.Memory X M P R AD) m s1.bootstrap = ok true := by rw [hunsp, hU]
          obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
              memory.Memory X M P R AD) s1 m = ok b ∧
              (b = true ↔ (unspecOf m.entry && acquiringOf c.boot) = true ∧ BootsNow rowsI s1.rows n m ∧
                fits_family m.remote m.len s1.size4_max s1.size6_max = ok true) := by
            rw [hB]; exact sendable_unspecified_spec c.boot refM mutM refP mutP rowsI addrL s1 hsim1.bootstrapMode m n
              hsim1.count hrow1
          cases b
          · -- Its port's binding no longer holds the permission, or it no longer fits:
            -- `unsendable` drops it and refuses it up (`failSend`).
            obtain ⟨hs4, hs6, hz4, hz6, hA1, -⟩ := hsim1.config
            obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s1.rows at'
            rw [hsock, Result.ok.injEq] at hr'; subst hr'
            obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
            have href := refuse_spec refM mutM refP mutP rowsI addrL BOOT s1 at' sock back hrm q' hpop
            have hsim1' : Sim refM refP rowsI addrL BOOT c s1 q ups n := hsim1
            obtain ⟨req, rep, pre, post, hsendOf, hsplit, hsim_pop⟩ :=
              sim_tx_pop refM refP rowsI addrL BOOT hRows hsim1' hatn hsock hrm hv hv' s1.turn s1.chosen
                s1.send_error s1.send_error_at q.host.sent q.errors hsim1.errs hsim1.sentBound
                hsim1.config.2.2.2.2.2.1
            obtain ⟨⟨sp, sc, _, _, _, hent, hsp, -, -, -, hsrc⟩, hdest, hdp, hdata, ⟨hopt, -⟩, -⟩ :=
              hsendOf
            have hsc : sc = SourceCheck.Unspecified := by
              have h1 : unspecOf m.entry = true := by
                simp only [Bool.and_eq_true] at hU; exact hU.1
              rw [hent] at h1
              cases sc <;> first | rfl | simp [unspecOf] at h1
            obtain ⟨-, -, -, hzl, hbsl, hreqsrc⟩ : sc = SourceCheck.Unspecified ∧
                c.boot = .Acquiring ∧ (toAddress m.local).isV4 = true ∧ (toAddress m.local).zero = true ∧
                bootSendOf .Acquiring m.local m.remote = true ∧ req.source = some (toAddress m.local) := by
              rcases hsrc with ⟨hne, -⟩ | h
              · exact absurd hsc hne
              · exact h
            set s2 : Udp X M P R AD := { s1 with rows := back (some { sock with tx := q' }) } with hs2def
            have hsim2 : Sim refM refP rowsI addrL BOOT c s2 { q with sending := pre ++ post } ups n :=
              hsim_pop
            obtain ⟨o2, back2, hr2, hrm2⟩ := hRows.1.1 s2.rows at'
            have hr2' : rowsI.row s2.rows at' = ok (some { sock with tx := q' }) := by
              obtain ⟨-, hrows⟩ := hRows.1.2 s1.rows at' sock back hrm { sock with tx := q' }
              show rowsI.row (back (some { sock with tx := q' })) at' = _
              rw [hrows]; simp
            rw [hr2', Result.ok.injEq] at hr2; subst hr2
            obtain ⟨sock'', hck, hsim3⟩ :=
              sim_check_source refM mutM refP mutP rowsI addrL BOOT hM hRows hsim2 hatn hr2' hrm2
            have hck' : Socket.check_source refM mutM refP mutP addrL { sock with tx := q' } s2.source4 s2.source6
                s2.addresses = ok sock'' := by
              show Socket.check_source refM mutM refP mutP addrL { sock with tx := q' } s1.source4 s1.source6
                s2.addresses = ok sock''
              rw [hs4, hs6]; exact hck
            set q_next : Udp.Host.Run := { q with sending := pre ++ post } with hq_next
            obtain ⟨fit, hfit, -⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
            cases fit
            · -- It no longer fits: `DoesNotFit`.
              have hnotfit : ¬ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap req) req := by
                have hfit_buf : m.offset.val + m.len.val ≤ pay.length :=
                  UdpRing.layout_bounds hv.layout (UdpQueue.run m)
                    (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
                have hfit_buf' : m.offset.val + m.len.val ≤ pay.val.length := hfit_buf
                have hdatalen : req.data.length = m.len.val := by
                  rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
                have hfam_dst : req.destination.isV4 =
                    (match m.remote with | .V4 _ => true | .V6 _ => false) := by
                  rw [← hdest]; cases m.remote <;> rfl
                have hmms : (sendFactsOf c q.host.ports q.host.bootstrap req).mmsS =
                    (match m.remote with | .V4 _ => s1.size4_max.val | .V6 _ => s1.size6_max.val) := by
                  show (if req.destination.isV4 then c.z4.val else c.z6.val) = _
                  rw [hfam_dst]
                  cases m.remote <;> simp [hz4, hz6]
                exact not_fits_rfc m.remote m.len s1.size4_max s1.size6_max (by rw [hfit]; simp) _ req
                  hfam_dst hdatalen hopt (by rw [← hsp]; scalar_tac) (by rw [← hdp]; scalar_tac) rfl rfl
                  hmms
              have hun : Udp.unsendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 at' now =
                  ok (.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') }) := by
                unfold Udp.unsendable
                rw [first_copy_eq _ _ _ _ hfirst]
                simp only [hfirst, bind_ok, hus, ↓reduceIte, hfit, Bool.false_eq_true, href]
                simp [href, hrm2, hck']
              have hsim_next : Sim refM refP rowsI addrL BOOT c { s2 with rows := back2 (some sock'') } q_next
                  (ups ++ [.record (.Sent (.Refused .DoesNotFit))]) n :=
                sim_ups hsim3 (fun hd => by rw [handlePort_append])
              refine ⟨.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') },
                [.failSend (sendFactsOf c q.host.ports q.host.bootstrap req) req rep .doesNotFit], q_next, ?_,
                (fun e he => by
                  simp at he; subst he
                  show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _
                  rw [hsendFacts]),
                Or.inr ⟨_, rfl, ⟨pre, post, hsplit, rfl⟩, ⟨hnotfit, rfl⟩, rfl, rfl⟩,
                rfl, rfl, .cons rfl .nil, rfl, hsim_next, fun h => by cases h⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
                Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
                hse, bind_ok]
              rw [hsel]; simp [hfirst, hus, hb, hun]
            · -- It fits, so its port's binding no longer holds the permission: 0.0.0.0 is
              -- no source it may use now, `SourceNotLocal`.
              have hnb : ¬ BootsNow rowsI s1.rows n m := fun hbn =>
                absurd (hbv.2 ⟨hU, hbn, hfit⟩) (by simp)
              have hbf : (sendFactsOf c q.host.ports q.host.bootstrap req).bootstrap = false := by
                simp only [sendFactsOf]
                rw [Bool.eq_false_iff]
                intro hany
                rw [List.any_eq_true] at hany
                obtain ⟨p, hp, hpp⟩ := hany
                obtain ⟨i, si, hi, hsi, hs0', hsib, -, rfl⟩ := (hBp p).1 hp
                have hsip : si.port = sp := by
                  apply UScalar.eq_of_val_eq
                  rw [hsp]
                  simpa [portOfSock] using hpp
                apply hnb
                refine ⟨hbsl, i, si, hi, hsi, ?_, ?_, hsib⟩
                · rw [hent, hsip]; rfl
                · rw [hent]; show sp ≠ 0#u16; rw [← hsip]; exact hs0'
              have hnotlocal : Udp.Host.RefusalAllowed (sendFactsOf c q.host.ports q.host.bootstrap req) req
                  .sourceNotLocal := by
                refine ⟨toAddress m.local, hreqsrc, ?_⟩
                rintro (⟨-, -, hz⟩ | hinit)
                · rw [hzl] at hz; cases hz
                · simp [Udp.Host.InitializationSend, hbf] at hinit
              have hun : Udp.unsendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 at' now =
                  ok (.Up (.Sent (.Refused .SourceNotLocal)), { s2 with rows := back2 (some sock'') }) := by
                unfold Udp.unsendable
                rw [first_copy_eq _ _ _ _ hfirst]
                simp only [hfirst, bind_ok, hus, ↓reduceIte, hfit, Bool.false_eq_true, href]
                simp [href, hrm2, hck']
              have hsim_next : Sim refM refP rowsI addrL BOOT c { s2 with rows := back2 (some sock'') } q_next
                  (ups ++ [.record (.Sent (.Refused .SourceNotLocal))]) n :=
                sim_ups hsim3 (fun hd => by rw [handlePort_append])
              refine ⟨.Up (.Sent (.Refused .SourceNotLocal)), { s2 with rows := back2 (some sock'') },
                [.failSend (sendFactsOf c q.host.ports q.host.bootstrap req) req rep .sourceNotLocal], q_next, ?_,
                (fun e he => by
                  simp at he; subst he
                  show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _
                  rw [hsendFacts]),
                Or.inr ⟨_, rfl, ⟨pre, post, hsplit, rfl⟩, ⟨hnotlocal, rfl⟩, rfl, rfl⟩,
                rfl, rfl, .cons rfl .nil, rfl, hsim_next, fun h => by cases h⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
                Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
                hse, bind_ok]
              rw [hsel]; simp [hfirst, hus, hb, hun]
          · -- Sendable: nothing to pull (prepare will take it).
            refine ⟨.Nothing, s1, [], q, ?_, (fun _ h => by cases h), Or.inl ⟨rfl, rfl⟩, rfl, rfl,
              .nil, rfl, (by simpa using hsim1), fun h => by cases h⟩
            simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
              Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
              hse, bind_ok]
            rw [hsel]; simp [hfirst, hus, hb]
        have hus : unspecified_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
            memory.Memory X M P R AD) m s1.bootstrap = ok false := by rw [hunsp]; simpa using hU
        obtain ⟨b, hb, hbv⟩ := sendable_spec refM mutM refP mutP rowsI addrL BOOT s1 m
        cases b
        · -- Not sendable: it no longer fits (its source passed when it was queued), so
          -- `unsendable` drops it and refuses it up (`failSend .doesNotFit`).
          generalize hgk : g at'.val = g0 at hfa
          cases hfa with
          | cons hsendOf0 _ =>
          obtain ⟨hs4, hs6, hz4, hz6, hA1, -⟩ := hsim1.config
          have hf0 : fits_family m.remote m.len s1.size4_max s1.size6_max = ok false := by
            obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
            cases f
            · exact hf
            · exfalso
              obtain ⟨⟨sp, sc, _, _, _, hent, -, -, -, -, hsrc⟩, -⟩ := hsendOf0
              have hne := hbv.1
              apply Bool.false_ne_true
              apply hbv.2
              refine ⟨?_, hf⟩
              rcases hsrc with ⟨-, -, h0 | ⟨-, hsc⟩⟩ | ⟨hsc, hcb, -⟩
              · right; rw [hs4, hs6]; exact h0
              · left; rw [hent, hsc]; rfl
              · exfalso; apply hU; rw [hent, hsc, hcb]; rfl
          obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s1.rows at'
          rw [hsock, Result.ok.injEq] at hr'; subst hr'
          obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
          have href := refuse_spec refM mutM refP mutP rowsI addrL BOOT s1 at' sock back hrm q' hpop
          have hsim1' : Sim refM refP rowsI addrL BOOT c s1 q ups n := hsim1
          obtain ⟨req, rep, pre, post, hsendOf, hsplit, hsim_pop⟩ :=
            sim_tx_pop refM refP rowsI addrL BOOT hRows hsim1' hatn hsock hrm hv hv' s1.turn s1.chosen
              s1.send_error s1.send_error_at q.host.sent q.errors hsim1.errs hsim1.sentBound
              hsim1.config.2.2.2.2.2.1
          have hnotfit : ¬ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap req) req := by
            obtain ⟨⟨sp, _, _, _, _, hent, hsp, -, -, -, -⟩, hdest, hdp, hdata, ⟨hopt, -⟩, -⟩ := hsendOf
            have hfit_buf : m.offset.val + m.len.val ≤ pay.length :=
              UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
            have hfit_buf' : m.offset.val + m.len.val ≤ pay.val.length := hfit_buf
            have hdatalen : req.data.length = m.len.val := by
              rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
            have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
              rw [← hdest]; cases m.remote <;> rfl
            have hmms : (sendFactsOf c q.host.ports q.host.bootstrap req).mmsS =
                (match m.remote with | .V4 _ => s1.size4_max.val | .V6 _ => s1.size6_max.val) := by
              show (if req.destination.isV4 then c.z4.val else c.z6.val) = _
              rw [hfam_dst]
              cases m.remote <;> simp [hz4, hz6]
            exact not_fits_rfc m.remote m.len s1.size4_max s1.size6_max (by rw [hf0]; simp) _ req
              hfam_dst hdatalen hopt (by rw [← hsp]; scalar_tac) (by rw [← hdp]; scalar_tac) rfl rfl hmms
          -- The socket's sources are checked again after the drop.
          set s2 : Udp X M P R AD := { s1 with rows := back (some { sock with tx := q' }) } with hs2def
          have hsim2 : Sim refM refP rowsI addrL BOOT c s2 { q with sending := pre ++ post } ups n := hsim_pop
          obtain ⟨o2, back2, hr2, hrm2⟩ := hRows.1.1 s2.rows at'
          have hr2' : rowsI.row s2.rows at' = ok (some { sock with tx := q' }) := by
            obtain ⟨-, hrows⟩ := hRows.1.2 s1.rows at' sock back hrm { sock with tx := q' }
            show rowsI.row (back (some { sock with tx := q' })) at' = _
            rw [hrows]; simp
          rw [hr2', Result.ok.injEq] at hr2; subst hr2
          obtain ⟨sock'', hck, hsim3⟩ :=
            sim_check_source refM mutM refP mutP rowsI addrL BOOT hM hRows hsim2 hatn hr2' hrm2
          have hheld : Udp.held_source ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 m = ok false :=
            held_source_false_of_unfit _ s1 m ⟨⟨_, hA1.1⟩, ⟨_, hA1.2⟩⟩ hf0
          have haw : Udp.awaits_source ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 m = ok false :=
            awaits_source_false _ s1 m hf0
          have hck' : Socket.check_source refM mutM refP mutP addrL { sock with tx := q' } s2.source4 s2.source6
              s2.addresses = ok sock'' := by
            show Socket.check_source refM mutM refP mutP addrL { sock with tx := q' } s1.source4 s1.source6
              s2.addresses = ok sock''
            rw [hs4, hs6]; exact hck
          have hun : Udp.unsendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 at' now =
              ok (.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') }) := by
            unfold Udp.unsendable
            rw [first_copy_eq _ _ _ _ hfirst]
            simp only [hfirst, bind_ok, hus, hheld, haw, Bool.false_eq_true, ↓reduceIte, href]
            simp [href, hrm2, hck']
          set q_next : Udp.Host.Run := { q with sending := pre ++ post } with hq_next
          have hsim_next : Sim refM refP rowsI addrL BOOT c { s2 with rows := back2 (some sock'') } q_next
              (ups ++ [.record (.Sent (.Refused .DoesNotFit))]) n :=
            sim_ups hsim3 (fun hd => by rw [handlePort_append])
          refine ⟨.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') },
            [.failSend (sendFactsOf c q.host.ports q.host.bootstrap req) req rep .doesNotFit], q_next, ?_,
            (fun e he => by simp at he; subst he; show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts]),
            Or.inr ⟨_, rfl, ⟨pre, post, hsplit, rfl⟩, ⟨hnotfit, rfl⟩, rfl, rfl⟩,
            rfl, rfl, .cons rfl .nil, rfl, hsim_next, fun h => by cases h⟩
          simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
            Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
            hse, bind_ok]
          rw [hsel]; simp [hfirst, hus, hb, hun]
        · -- Sendable: nothing to pull (prepare will take it).
          refine ⟨.Nothing, s1, [], q, ?_, (fun _ h => by cases h), Or.inl ⟨rfl, rfl⟩, rfl, rfl,
            .nil, rfl, (by simpa using hsim1), fun h => by cases h⟩
          simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
            Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
            hse, bind_ok]
          rw [hsel]; simp [hfirst, hus, hb]

/-- A queued send's source as `rfc/udp` judges it, with `f`'s bootstrap
permission (`f.bootstrap`): one of the host's addresses, valid and not an
initialization send; or 0.0.0.0 under the permission while its port's
binding holds it, valid as an initialization send; or 0.0.0.0 once its
port's binding no longer holds it, refused `SourceNotLocal`. -/
theorem sendOf_source {c : Cfg} (hcfg : CfgOk c) {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} (f : Udp.Host.SendFacts)
    (hhost : f.hostAddresses = hostAddressesOf c) (hsend : SendOf c pay m (req, rep)) :
    ∃ A, SameIp m.local m.remote A ∧
      ((unspecOf m.entry = false ∧ resolved m.local c.s4 c.s6 = ok m.local ∧
          Udp.Host.SourceOk f (toAddress m.local) req.destination ∧
          Udp.Host.InitializationSend f (toAddress m.local) req.destination = false) ∨
        (unspecOf m.entry = true ∧ c.boot = .Acquiring ∧ f.bootstrap = true ∧
          Udp.Host.SourceOk f (toAddress m.local) req.destination ∧
          Udp.Host.InitializationSend f (toAddress m.local) req.destination = true) ∨
        (unspecOf m.entry = true ∧ c.boot = .Acquiring ∧ f.bootstrap = false ∧
          Udp.Host.RefusalAllowed f req .sourceNotLocal)) := by
  obtain ⟨⟨sp, sc, _, _, _, hent, -, -, -, -, hsrc⟩, hdest, -, -, -, -, -, -⟩ := hsend
  rcases hsrc with ⟨hsc, hres, hsok⟩ | ⟨hsc, hcb, hv4, hz, hbs, hreq⟩
  · obtain ⟨A, hA, hmem, hgrp, hzero⟩ := src_facts hcfg (hsok.imp id And.left) hres
    have hun : unspecOf m.entry = false := by
      rw [hent]; cases sc <;> first | rfl | exact absurd rfl hsc
    have hinit : Udp.Host.InitializationSend f (toAddress m.local) req.destination = false := by
      simp [Udp.Host.InitializationSend, hzero]
    exact ⟨A, hA, Or.inl ⟨hun, hres, Or.inl ⟨by rw [hhost]; exact hmem, hgrp, hzero⟩, hinit⟩⟩
  · obtain ⟨-, -, -, hlb, A, hA⟩ := bootSendOf_true hbs
    have hun : unspecOf m.entry = true := by rw [hent, hsc]; rfl
    have hlb' : req.destination.limitedBroadcast = true := by rw [← hdest]; exact hlb
    cases hb : f.bootstrap
    · refine ⟨A, hA, Or.inr (Or.inr ⟨hun, hcb, rfl, toAddress m.local, hreq, ?_⟩)⟩
      rintro (⟨-, -, hz'⟩ | hi)
      · rw [hz] at hz'; cases hz'
      · simp [Udp.Host.InitializationSend, hb] at hi
    · have hi : Udp.Host.InitializationSend f (toAddress m.local) req.destination = true := by
        simp [Udp.Host.InitializationSend, hb, hv4, hz, hlb']
      exact ⟨A, hA, Or.inr (Or.inl ⟨hun, hcb, rfl, Or.inr hi, hi⟩)⟩

/-- The IP send of a queued send whose source `rfc/udp` finds valid and
that fits, with the pseudo-header addresses `A` and the initialization flag
of the send (`InitializationSend`): allowed by `rfc/udp`. -/
theorem sendOf_allowed {c : Cfg} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address}
    (ports boots : List Udp.Host.ReceivePort) {A : Udp.IpAddrs}
    (hsend : SendOf c pay m (req, rep)) (hA : SameIp m.local m.remote A)
    (hsok : Udp.Host.SourceOk (sendFactsOf c ports boots req) (toAddress m.local) req.destination)
    (hsfits : Udp.Host.SendFits (sendFactsOf c ports boots req) req) :
    Udp.Host.SendAllowed (sendFactsOf c ports boots req) req
      (.sent { ipv6 := !req.destination.isV4
               source := (toAddress m.local).octets
               destination := req.destination.octets
               protocol := Udp.protocolNumber.toNat
               tos := Udp.Host.sendTos req.tos
               hopLimit := req.ttl.map UInt8.toNat
               dontFragment := req.dontFragment
               initializing := Udp.Host.InitializationSend (sendFactsOf c ports boots req)
                 (toAddress m.local) req.destination
               options := []
               payload := Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
                 (Udp.transmittedChecksum (Udp.computedChecksum A
                   (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) } rep) := by
  obtain ⟨-, hdest, -, -, ⟨hopt, hrl⟩, hrep, hssrc, -⟩ := hsend
  have hipA : Udp.Host.ipAddrs (toAddress m.local) req.destination = some A := by
    rw [← hdest]
    match m.local, m.remote, A, hA with
    | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
    | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
  have hchkAddrs : (Udp.Host.sendCtx (sendFactsOf c ports boots req) req A).checksumAddrs = A := by
    cases A <;> rfl
  have hssrc' : Udp.Host.sendSource (sendFactsOf c ports boots req) req = some (toAddress m.local) :=
    hssrc
  exact ⟨toAddress m.local, ⟨rfl, rfl, rfl⟩, rfl, hopt.symm, rfl, rfl, rfl, rfl, hrl.symm,
    hssrc', (fun a ha => by dsimp only at hrep; rw [hrep, Option.some.injEq] at ha; exact ha.symm),
    hsok, rfl, hsfits, A, hipA,
    hsfits.1.1, hsfits.1.2.1, hsfits.1.2.2, _, rfl, Or.inl (by rw [hchkAddrs])⟩

/-- While a socket holding the bootstrap permission is bound to the port a
queued send is from (`BootsNow`), its send facts read the permission. -/
theorem bootstrap_of_bootsNow {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {addrL : memory.AddressList AD} {BOOT : Result Bootstrap} {c : Cfg}
    {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (hB : BOOT = ok .Acquiring)
    {m : Meta} {pay : List U8} {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address}
    (hbn : BootsNow rowsI s.rows n m) (hsend : SendOf c pay m (req, rep))
    (ports : List Udp.Host.ReceivePort) :
    (sendFactsOf c ports q.host.bootstrap req).bootstrap = true := by
  obtain ⟨-, j, sj, hj, hsj, hp, hp0, hb⟩ := hbn
  obtain ⟨⟨sp, _, _, _, _, hent, hsp, -⟩, -⟩ := hsend
  have hcb : c.boot = .Acquiring := by
    have h := hs.boot.1.symm.trans hB
    rw [Result.ok.injEq] at h; exact h
  simp only [sendFactsOf, List.any_eq_true, beq_iff_eq]
  refine ⟨portOfSock sj, (hs.boot.2.1 _).2 ⟨j, sj, hj, hsj, by rw [hp]; exact hp0, hb, hcb, rfl⟩, ?_⟩
  simp [portOfSock, hp, hent, portOfEntry, hsp]

/-- `boots` of an entry without the mark, or in a memory whose sockets may
not hold the permission: no. -/
theorem boots_false_of {X M P R AD : Type} (mem : memory.Memory X M P R AD) (s : Udp X M P R AD)
    (m : Meta) (h : unspecified_source mem m s.bootstrap = ok false) : Udp.boots mem s m = ok false := by
  unfold Udp.boots; simp [h]

/-- The state `prepare = ok (some hd, s1)` leaves behind for `emit` or `unsent`. -/
def Ready {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (_refA : memory.AddressList AD) (BOOT : Result Bootstrap)
    (s : Udp X M P R AD) (n : Usize) (hd : fictionet_core.layer.Header Rd) : Prop :=
  s.send_error = none ∧
  ∃ at' sock met pay m rest addrR initializing,
    s.chosen = at' ∧ at'.val < n.val ∧ rowsI.row s.rows at' = ok (some sock) ∧
    View refM refP sock.tx (m :: rest) met pay ∧
    fits_family m.remote m.len s.size4_max s.size6_max = ok true ∧
    HEADER + m.len = ok hd.len ∧
    send_of addrR m.remote m.entry hd.len initializing = ok hd.requested ∧
    hd.least = 0#usize ∧
    ((initializing = false ∧ (∀ b, BOOT = ok b → (unspecOf m.entry && acquiringOf b) = false) ∧
        resolved m.local s.source4 s.source6 = ok addrR) ∨
      (initializing = true ∧ addrR = m.local ∧ unspecOf m.entry = true ∧ BOOT = ok .Acquiring ∧
        BootsNow rowsI s.rows n m))

/-- `Layer.prepare` holds back while an IP SEND error is waiting to be pulled,
when all remaining queued sends are deferred at `now`, or while the next
non-deferred queued send no longer fits the effective `MMS_S` (leaving it for
`pull` to refuse up); otherwise it selects the next non-deferred queued send.
It emits no RFC event, preserves `Sim`, guarantees `q.errors = []` and that
every non-empty send queue is deferred at `now` when both `prepare = none` and
`pull = Nothing` at `now`, clears deferrals when `now ≠ deferred_at`, and leaves
`Ready` with `hd.len ≤ 65535` when returning `some hd`. -/
theorem prepare_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) (now : U64) :
    ∃ o s1,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s now = ok (o, s1) ∧
      Sim refM refP rowsI addrL BOOT c s1 q ups n ∧
      (s.send_error = none → s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at →
        s1.deferred_at = core.num.U64.MAX) ∧
      (o = none → ∀ s'',
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩).pull s1 now = ok (.Nothing, s'') →
        s1.send_error = none ∧ q.errors = [] ∧
        (∀ i sock, i.val < n.val → rowsI.row s1.rows i = ok (some sock) →
          sock.tx.len = 0#usize ∨
            (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true))) ∧
      (∀ hd, o = some hd → hd.len.val ≤ 65535 ∧ Ready refM refP rowsI addrL BOOT s1 n hd) := by
  cases hse : s.send_error with
  | some f =>
    refine ⟨none, { s with chosen := core.num.Usize.MAX }, ?_,
      ⟨hs.config, hs.ephemeral, hs.count, hs.slots, hs.ports, hs.nodup, hs.apart, hs.heldPorts,
        by show q.errors = _; rw [hs.errs], hs.sentBound, hs.rows, hs.far, hs.boot, hs.bootstrapMode⟩,
      (fun h => by cases h),
      fun _ s'' hpull => by
        have hU : s.send_error_at ≠ UNFIT := by
          rcases hs.config.2.2.2.2.2.1 with h | h
          · rw [hse] at h; cases h
          · exact h
        simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
          Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
          hse, hU] at hpull,
      fun _ h => by cases h⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp [hse]
  | none =>
    have herrs : q.errors = [] := by rw [hs.errs, hse]
    obtain ⟨s0, r, hsel, hsim0, hse0, -, -, -, hclr_def, hidem, hm⟩ :=
      select_sender_spec refM mutM refP mutP rowsI addrL BOOT hRows hs now
    have hse0' : s0.send_error = none := hse0.trans hse
    rcases r with _ | at'
    · refine ⟨none, { s0 with chosen := core.num.Usize.MAX }, ?_,
        ⟨hsim0.config, hsim0.ephemeral, hsim0.count, hsim0.slots, hsim0.ports, hsim0.nodup,
          hsim0.apart, hsim0.heldPorts, hsim0.errs, hsim0.sentBound, hsim0.rows, hsim0.far, hsim0.boot, hsim0.bootstrapMode⟩,
        (fun _ h1 h2 => hclr_def h1 h2),
        (fun _ _ _ => ⟨hse0', herrs, hm⟩), fun _ h => by cases h⟩
      unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      simp only [hse, bind_ok]
      rw [hsel]; simp
    · obtain ⟨hatn, sock, hsock, hne⟩ := hm
      obtain ⟨g, hg, hgn, hperm⟩ := hsim0.rows
      obtain ⟨es, met, pay, hv, hcap, hfa⟩ := (hg at' sock hatn hsock).tx
      cases es with
      | nil =>
        exfalso; apply hne; apply UScalar.eq_of_val_eq; simpa using hv.len
      | cons m rest =>
        generalize hgk : g at'.val = g0 at hfa
        cases hfa with
        | cons hsendOf hrestfa =>
          have hfr := front_view refM mutM refP mutP hv
          have hfirst : Udp.first ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s0 at' = ok (some m) := by
            unfold Udp.first; simp [hsock, hfr]
          obtain ⟨hB, -, -⟩ := hsim0.boot
          have hrow0 : ∀ i, ∃ o, rowsI.row s0.rows i = ok o := fun i => by
            obtain ⟨o, _, h, _⟩ := hRows.1.1 s0.rows i; exact ⟨o, h⟩
          have hunsp : unspecified_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
              memory.Memory X M P R AD) m s0.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
            rw [hB]; exact unspecified_source_spec c.boot refM mutM refP mutP rowsI addrL m s0.bootstrap hsim0.bootstrapMode
          by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
          · -- Queued from 0.0.0.0 under the bootstrap permission: `prepare_unspecified`.
            have hus : unspecified_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
                memory.Memory X M P R AD) m s0.bootstrap = ok true := by rw [hunsp, hU]
            obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
                memory.Memory X M P R AD) s0 m = ok b ∧
                (b = true ↔ (unspecOf m.entry && acquiringOf c.boot) = true ∧ BootsNow rowsI s0.rows n m ∧
                  fits_family m.remote m.len s0.size4_max s0.size6_max = ok true) := by
              rw [hB]; exact sendable_unspecified_spec c.boot refM mutM refP mutP rowsI addrL s0 hsim0.bootstrapMode m n
                hsim0.count hrow0
            cases b
            · -- Not sendable: `prepare` returns `none`, and `pull` refuses it, never `Nothing`.
              obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s0.rows at'
              rw [hsock, Result.ok.injEq] at hr'; subst hr'
              obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
              have href := refuse_spec refM mutM refP mutP rowsI addrL BOOT
                ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' sock back hrm q' hpop
              refine ⟨none, { s0 with chosen := core.num.Usize.MAX }, ?_,
                ⟨hsim0.config, hsim0.ephemeral, hsim0.count, hsim0.slots, hsim0.ports, hsim0.nodup,
                  hsim0.apart, hsim0.heldPorts, by show q.errors = _; rw [hsim0.errs],
                  hsim0.sentBound, hsim0.rows, hsim0.far, hsim0.boot, hsim0.bootstrapMode⟩,
                (fun _ h1 h2 => hclr_def h1 h2),
                fun _ s'' hpull => ?_, fun _ h => by cases h⟩
              · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                simp only [hse, bind_ok]
                rw [hsel]; simp [hfirst, hus, Udp.prepare_unspecified, hb]
              · exfalso
                obtain ⟨hs4, hs6, -, -, hA0, -⟩ := hsim0.config
                have hsel' := hidem { s0 with chosen := core.num.Usize.MAX } rfl rfl rfl
                have hfirst' : Udp.first (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                    { s0 with chosen := core.num.Usize.MAX } at' = ok (some m) := hfirst
                have hb' : Udp.sendable_unspecified (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
                    memory.Memory X M P R AD) { s0 with chosen := core.num.Usize.MAX } m = ok false := hb
                obtain ⟨sock'', hck, -⟩ := check_source_row (c := c) refM mutM refP mutP hM
                  { sock with tx := q' } ⟨rest, met, pay, hv', hcap, hrestfa⟩ s0.source4 s0.source6 hs4 hs6
                  addrL s0.addresses hA0
                obtain ⟨o2, back2, hr2, hrm2⟩ := hRows.1.1 (back (some { sock with tx := q' })) at'
                have hr2' : rowsI.row (back (some { sock with tx := q' })) at' =
                    ok (some { sock with tx := q' }) := by
                  obtain ⟨-, hrows⟩ := hRows.1.2 s0.rows at' sock back hrm { sock with tx := q' }
                  rw [hrows]; simp
                rw [hr2', Result.ok.injEq] at hr2; subst hr2
                obtain ⟨fit, hfit, -⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
                obtain ⟨r, st, hun⟩ : ∃ r st, Udp.unsendable (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
                    memory.Memory X M P R AD) ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD)
                    at' now = ok (.Up r, st) := by
                  have hfit' : fits_family m.remote m.len
                      ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD).size4_max
                      ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD).size6_max = ok fit := hfit
                  unfold Udp.unsendable
                  rw [first_copy_eq _ _ _ _ hfirst']
                  cases fit <;>
                    simp only [hfirst', bind_ok, hus, ↓reduceIte, hfit', Bool.false_eq_true, href] <;>
                    exact ⟨_, _, by simp [href, hrm2, hA0, hck]; exact ⟨rfl, rfl⟩⟩
                have hpull' := hpull
                rw [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at hpull'
                dsimp only at hpull'
                unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull'
                rw [hse0'] at hpull' hsel' hfirst' hb' hun
                simp only [bind_ok] at hpull'
                rw [hsel'] at hpull'
                simp [hfirst', hus, hb', hun] at hpull'
            · -- Sendable: from 0.0.0.0, marked as part of the host's address initialization.
              obtain ⟨hUb, hbn, hfam⟩ := hbv.1 rfl
              have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
                obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
                rw [hfam, Result.ok.injEq] at hb2
                exact hb2v hb2.symm
              obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
                simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
              obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
                unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
              obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i true = ok rq := by
                unfold send_of; split <;> simp [hl]
              have hile : i.val ≤ 65535 := by
                have := UdpLayerSend.header_val
                simp only [Udp.maxLength] at hsmall; omega
              have hun1 : unspecOf m.entry = true := by
                simp only [Bool.and_eq_true] at hU; exact hU.1
              have hB' : BOOT = ok .Acquiring := by
                rw [hB]
                simp only [Bool.and_eq_true] at hU
                cases hcb : c.boot with
                | Acquiring => rfl
                | Off => rw [hcb] at hU; simp [acquiringOf] at hU
              refine ⟨some ⟨i, rq, 0#usize⟩, { s0 with chosen := at' }, ?_,
                ⟨hsim0.config, hsim0.ephemeral, hsim0.count, hsim0.slots, hsim0.ports, hsim0.nodup,
                  hsim0.apart, hsim0.heldPorts, by show q.errors = _; rw [hsim0.errs],
                  hsim0.sentBound, hsim0.rows, hsim0.far, hsim0.boot, hsim0.bootstrapMode⟩,
                (fun _ h1 h2 => hclr_def h1 h2),
                (fun h => by cases h), fun hd hhd => ?_⟩
              · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                simp only [hse, bind_ok]
                rw [hsel]
                simp [hfirst, hus, Udp.prepare_unspecified, hb, hi, hrq]
              · rw [Option.some.injEq] at hhd; subst hhd
                exact ⟨hile, hse0', at', sock, met, pay, m, rest, m.local, true, rfl, hatn, hsock, hv,
                  hfam, hi, hrq, rfl, Or.inr ⟨rfl, rfl, hun1, hB', hbn⟩⟩
          have hus : unspecified_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
              memory.Memory X M P R AD) m s0.bootstrap = ok false := by rw [hunsp]; simpa using hU
          obtain ⟨b, hb, hbv⟩ := sendable_spec refM mutM refP mutP rowsI addrL BOOT s0 m
          cases b
          · -- Not sendable: `prepare` returns `none`, and `pull` returns `Up`, never `Nothing`.
            obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s0.rows at'
            rw [hsock, Result.ok.injEq] at hr'; subst hr'
            obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
            have href := refuse_spec refM mutM refP mutP rowsI addrL BOOT
              ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' sock back hrm q' hpop
            refine ⟨none, { s0 with chosen := core.num.Usize.MAX }, ?_,
              ⟨hsim0.config, hsim0.ephemeral, hsim0.count, hsim0.slots, hsim0.ports, hsim0.nodup,
                hsim0.apart, hsim0.heldPorts, by show q.errors = _; rw [hsim0.errs],
                hsim0.sentBound, hsim0.rows, hsim0.far, hsim0.boot, hsim0.bootstrapMode⟩,
              (fun _ h1 h2 => hclr_def h1 h2),
              fun _ s'' hpull => ?_, fun _ h => by cases h⟩
            · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              simp only [hse, bind_ok]
              rw [hsel]; simp [hfirst, hus, hb]
            · exfalso
              obtain ⟨hs4, hs6, -, -, hA0, -⟩ := hsim0.config
              have hf0 : fits_family m.remote m.len s0.size4_max s0.size6_max = ok false := by
                obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
                cases f
                · exact hf
                · exfalso
                  obtain ⟨⟨sp, sc, _, _, _, hent, -, -, -, -, hsrc⟩, -⟩ := hsendOf
                  apply Bool.false_ne_true
                  apply hbv.2
                  refine ⟨?_, hf⟩
                  rcases hsrc with ⟨-, -, h0 | ⟨-, hsc⟩⟩ | ⟨hsc, hcb, -⟩
                  · right; rw [hs4, hs6]; exact h0
                  · left; rw [hent, hsc]; rfl
                  · exfalso; apply hU; rw [hent, hsc, hcb]; rfl
              have hsel' := hidem { s0 with chosen := core.num.Usize.MAX } rfl rfl rfl
              have hfirst' : Udp.first (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                  { s0 with chosen := core.num.Usize.MAX } at' = ok (some m) := hfirst
              have hb' : Udp.sendable (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                  { s0 with chosen := core.num.Usize.MAX } m = ok false := hb
              have hheld : Udp.held_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                  ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) m = ok false :=
                held_source_false_of_unfit _ _ m ⟨⟨_, hA0.1⟩, ⟨_, hA0.2⟩⟩ hf0
              have haw : Udp.awaits_source (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                  ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) m = ok false :=
                awaits_source_false _ _ m hf0
              obtain ⟨sock'', hck, -⟩ := check_source_row (c := c) refM mutM refP mutP hM
                { sock with tx := q' } ⟨rest, met, pay, hv', hcap, hrestfa⟩ s0.source4 s0.source6 hs4 hs6
                  addrL s0.addresses hA0
              obtain ⟨o2, back2, hr2, hrm2⟩ := hRows.1.1 (back (some { sock with tx := q' })) at'
              have hr2' : rowsI.row (back (some { sock with tx := q' })) at' = ok (some { sock with tx := q' }) := by
                obtain ⟨-, hrows⟩ := hRows.1.2 s0.rows at' sock back hrm { sock with tx := q' }
                rw [hrows]; simp
              rw [hr2', Result.ok.injEq] at hr2; subst hr2
              have hun : Udp.unsendable (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
                  ({ s0 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' now =
                  ok (.Up (.Sent (.Refused .DoesNotFit)),
                    ({ s0 with chosen := core.num.Usize.MAX, rows := back2 (some sock'') } : Udp X M P R AD)) := by
                unfold Udp.unsendable
                rw [first_copy_eq _ _ _ _ hfirst']
                simp only [hfirst', bind_ok, hus, hheld, haw, Bool.false_eq_true, ↓reduceIte, href]
                simp [href, hrm2, hA0, hck]
              have hpull' := hpull
              rw [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at hpull'
              dsimp only at hpull'
              unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull'
              rw [hse0'] at hpull' hsel' hfirst' hb' hun
              simp only [bind_ok] at hpull'
              rw [hsel'] at hpull'
              simp [hfirst', hus, hb', hun] at hpull'
          · -- Sendable: prepare header for `emit` / `unsent`.
            obtain ⟨hs4, hs6, -, -, hA0, -, hcfg⟩ := hsim0.config
            obtain ⟨-, hfam⟩ := hbv.1 rfl
            have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
              obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
              rw [hfam, Result.ok.injEq] at hb2
              exact hb2v hb2.symm
            obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
              simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
            have haddrR : resolved m.local s0.source4 s0.source6 = ok m.local := by
              obtain ⟨⟨sp, sc, _, _, _, hent, -, -, -, -, hsrc⟩, -⟩ := hsendOf
              rcases hsrc with ⟨-, hres0, -⟩ | ⟨hsc, hcb, -⟩
              · rw [hs4, hs6]; exact hres0
              · exact absurd (show (unspecOf m.entry && acquiringOf c.boot) = true by
                  rw [hent, hsc, hcb]; rfl) hU
            obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
              unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
            obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i false = ok rq := by
              unfold send_of; split <;> simp [hl]
            have hile : i.val ≤ 65535 := by
              have := UdpLayerSend.header_val
              simp only [Udp.maxLength] at hsmall; omega
            refine ⟨some ⟨i, rq, 0#usize⟩, { s0 with chosen := at' }, ?_,
              ⟨hsim0.config, hsim0.ephemeral, hsim0.count, hsim0.slots, hsim0.ports, hsim0.nodup,
                hsim0.apart, hsim0.heldPorts, by show q.errors = _; rw [hsim0.errs],
                hsim0.sentBound, hsim0.rows, hsim0.far, hsim0.boot, hsim0.bootstrapMode⟩,
              (fun _ h1 h2 => hclr_def h1 h2),
              (fun h => by cases h), fun hd hhd => ?_⟩
            · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              simp only [hse, bind_ok]
              rw [hsel]
              simp [hfirst, hus, hb, haddrR, hi, hrq]
            · rw [Option.some.injEq] at hhd; subst hhd
              exact ⟨hile, hse0', at', sock, met, pay, m, rest, m.local, false, rfl, hatn, hsock, hv,
                hfam, hi, hrq, rfl, Or.inl ⟨rfl, fun b hb' => by
                  rw [hB, Result.ok.injEq] at hb'; subst hb'; simpa using hU, haddrR⟩⟩

/-- `fictionet_interface_datagrams.length` preserves any length up to 65535. -/
theorem datagrams_length_val {len : Usize} {l : U32} (h : len.val ≤ 65535)
    (hl : fictionet_interface_datagrams.length len = ok l) : l.val = len.val := by
  unfold fictionet_interface_datagrams.length at hl
  simp only [lift, bind_ok] at hl
  have hmax : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [U32.cast_Usize_val_eq]; rfl
  have hng : ¬ (len > UScalar.cast .Usize core.num.U32.MAX) := by
    show ¬ (UScalar.cast .Usize core.num.U32.MAX).val < len.val; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hng), Result.ok.injEq] at hl
  rw [← hl]
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

/-- A sendable entry, given any valid computed-checksum UDP encoding of its
datagram, satisfies `rfc/udp`'s `SendAllowed` under the configured send facts
(with its reported source) and matches `downRel` both for `.unit`
(`emit`) and `.request` (`unsent`). -/
theorem sendable_ipSend {c : Cfg} {st : Udp.Host.State} {z4 z6 : Usize} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address}
    {addrR : fictionet_core.addresses.Address} {hdLen : Usize} {initializing : Bool} {rq : Rd}
    (hz4 : z4 = c.z4) (hz6 : z6 = c.z6)
    (hcfg : CfgOk c)
    (hfam : fits_family m.remote m.len z4 z6 = ok true)
    (hadd : HEADER + m.len = ok hdLen)
    (hrq : send_of addrR m.remote m.entry hdLen initializing = ok rq)
    (hsend : SendOf c pay m (req, rep)) (hfit : m.offset.val + m.len.val ≤ pay.length)
    (hcase : (initializing = false ∧ (unspecOf m.entry && acquiringOf c.boot) = false ∧
        resolved m.local c.s4 c.s6 = ok addrR) ∨
      (initializing = true ∧ addrR = m.local ∧ unspecOf m.entry = true ∧
        (sendFactsOf c st.ports st.bootstrap req).bootstrap = true)) :
    ∃ (A : Udp.IpAddrs) (sp : U16),
      SameIp addrR m.remote A ∧ sp.val = req.srcPort ∧
      hdLen.val = 8 + req.data.length ∧
      Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap req) req ∧
      ∀ outBytes : Udp.Bytes,
        outBytes = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
          (Udp.transmittedChecksum (Udp.computedChecksum A
            (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) →
        ∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap req) req (.sent o rep) ∧
          downRel (.request rq) (.send o) ∧
          (∀ raw : List U8, octs raw = outBytes → downRel (.unit rq raw) (.send o)) := by
  set effF := sendFactsOf c st.ports st.bootstrap req with heffF
  obtain ⟨A, hA, hsrc3⟩ := sendOf_source hcfg effF rfl hsend
  have hsend' := hsend
  obtain ⟨⟨sp, sc, tos, hl, df, hent, hsp, htos, hhl, hdf, -⟩, hdest, hdp, hdata, ⟨hopt, hrl⟩, hrep,
    hssrc, -⟩ := hsend'
  obtain ⟨haddr_eq, hsrcOk, hinit_val⟩ : addrR = m.local ∧
      Udp.Host.SourceOk effF (toAddress m.local) req.destination ∧
      Udp.Host.InitializationSend effF (toAddress m.local) req.destination = initializing := by
    rcases hcase with ⟨rfl, hU, hres⟩ | ⟨rfl, hadr, hun, hbt⟩
    · rcases hsrc3 with ⟨-, hres0, hok, hi⟩ | ⟨hun, hcb, -⟩ | ⟨hun, hcb, -⟩
      · rw [hres0, Result.ok.injEq] at hres; exact ⟨hres.symm, hok, hi⟩
      all_goals exact absurd (show (unspecOf m.entry && acquiringOf c.boot) = true by
        rw [hun, hcb]; rfl) (by rw [hU]; simp)
    · rcases hsrc3 with ⟨hun', -⟩ | ⟨-, -, -, hok, hi⟩ | ⟨-, -, hbf, -⟩
      · rw [hun] at hun'; cases hun'
      · exact ⟨hadr, hok, hi⟩
      · rw [hbt] at hbf; cases hbf
  subst haddr_eq
  have hdatalen : req.data.length = m.len.val := by
    rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len z4 z6
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdLen_val : hdLen.val = 8 + m.len.val := by
    obtain ⟨i', hi', hiv'⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
      simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
    rw [hadd, Result.ok.injEq] at hi'; subst hi'; rw [hiv', hHv]
  have hdLe : hdLen.val ≤ 65535 := by simp only [Udp.maxLength] at hsmall; omega
  obtain ⟨l, hl_ok⟩ : ∃ l, fictionet_interface_datagrams.length hdLen = ok l := by
    unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
  have hl_val : l.val = hdLen.val := datagrams_length_val hdLe hl_ok
  rw [hent] at hrq; simp [send_of, hl_ok] at hrq; subst hrq
  have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hdest]; cases m.remote <;> rfl
  have hsfits : Udp.Host.SendFits effF req := by
    have hmms : effF.mmsS = (match m.remote with | .V4 _ => z4.val | .V6 _ => z6.val) := by
      rw [heffF]
      show (if req.destination.isV4 then c.z4.val else c.z6.val) = _
      rw [hfam_dst]
      cases m.remote <;> simp [hz4, hz6]
    have hfrag : effF.localFragmentation = false := by
      rw [heffF]; rfl
    have hroute : effF.route = [] := by
      rw [heffF]; rfl
    revert hfam_dst hmms hfam
    cases m.remote with
    | V4 a =>
      intro hfam hfam_dst hmms
      obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V4 a) m.len z4 z6
        effF req hfam_dst hdatalen hopt hroute (by rw [← hsp]; scalar_tac)
        (by rw [← hdp]; scalar_tac) hfrag hmms
      rw [hfam, Result.ok.injEq] at hb3
      exact hb3v.1 hb3.symm
    | V6 a =>
      intro hfam hfam_dst hmms
      obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V6 a) m.len z4 z6
        effF req hfam_dst hdatalen hopt hroute (by rw [← hsp]; scalar_tac)
        (by rw [← hdp]; scalar_tac) hfrag hmms
      rw [hfam, Result.ok.injEq] at hb3
      exact hb3v.1 hb3.symm
  have hipA : Udp.Host.ipAddrs (toAddress m.local) req.destination = some A := by
    rw [← hdest]
    match m.local, m.remote, A, hA with
    | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
    | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
  have hhl_map : req.ttl.map UInt8.toNat = hl.map (·.val) := by
    rw [← hhl]; cases hl <;> rfl
  refine ⟨A, sp, hA, hsp, by omega, hsfits, fun outBytes hout => ?_⟩
  set o : Udp.Host.IpSend :=
    { ipv6 := !req.destination.isV4
      source := (toAddress m.local).octets
      destination := req.destination.octets
      protocol := Udp.protocolNumber.toNat
      tos := Udp.Host.sendTos req.tos
      hopLimit := req.ttl.map UInt8.toNat
      dontFragment := req.dontFragment
      initializing := Udp.Host.InitializationSend effF (toAddress m.local) req.destination
      options := []
      payload := outBytes } with hodef
  have hout_len : outBytes.length = hdLen.val := by
    rw [hout, Udp.layout_eq, List.length_append, Udp.length_headerBytes]
    simp only [Udp.headerLen]; omega
  have hchkAddrs : (Udp.Host.sendCtx effF req A).checksumAddrs = A := by
    rw [heffF]
    cases A <;> rfl
  have hproto : Udp.protocolNumber.toNat = PROTOCOL.val := by simp only [PROTOCOL]; rfl
  have hipv6 : (!req.destination.isV4) = (match m.remote with | .V4 _ => false | .V6 _ => true) := by
    rw [hfam_dst]; cases m.remote <;> rfl
  have hssrc' : Udp.Host.sendSource effF req = some (toAddress m.local) := by
    rw [heffF]; exact hssrc
  refine ⟨o, ?_, ?_, ?_⟩
  · rw [hodef, hout]; exact sendOf_allowed st.ports st.bootstrap hsend hA hsrcOk hsfits
  · refine ⟨hipv6, toAddress_octets' m.local, by simp only [o]; rw [← hdest, toAddress_octets'],
      hproto, htos.symm, hhl_map, hdf.symm, hinit_val, rfl, rfl, by show l.val = outBytes.length; omega⟩
  · intro raw hraw
    refine ⟨hipv6, toAddress_octets' m.local, by simp only [o]; rw [← hdest, toAddress_octets'],
      hproto, htos.symm, hhl_map, hdf.symm, hinit_val, rfl, rfl, hraw.symm,
      by show l.val = raw.length; rw [← octs_length, hraw]; omega⟩

/-- Every entry satisfying `SendOf` that fits is allowed by `rfc/udp` an IP
send, or, from 0.0.0.0 once its port's binding no longer holds the bootstrap
permission, a `SourceNotLocal` refusal. -/
theorem sendOf_sendAllowed {c : Cfg} (hcfg : CfgOk c) {st : Udp.Host.State} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address}
    (hsend : SendOf c pay m (req, rep))
    (hsfits : Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap req) req) :
    (∃ o : Udp.Host.IpSend,
      Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap req) req (.sent o rep)) ∨
    Udp.Host.RefusalAllowed (sendFactsOf c st.ports st.bootstrap req) req .sourceNotLocal := by
  obtain ⟨A, hA, h3⟩ := sendOf_source hcfg (sendFactsOf c st.ports st.bootstrap req) rfl hsend
  rcases h3 with ⟨-, -, hok, -⟩ | ⟨-, -, -, hok, -⟩ | ⟨-, -, -, hrf⟩
  · exact Or.inl ⟨_, sendOf_allowed st.ports st.bootstrap hsend hA hok hsfits⟩
  · exact Or.inl ⟨_, sendOf_allowed st.ports st.bootstrap hsend hA hok hsfits⟩
  · exact Or.inr hrf

/-- `Layer.emit` writes the prepared datagram, pops its entry, logs one
`rfc/udp` `.send` event (incrementing `host.sent`), and preserves `Sim`. -/
theorem emit_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim refM refP rowsI addrL BOOT c s1 q ups n) (hready : Ready refM refP rowsI addrL BOOT s1 n hd)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 out' ev q2,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 now out = ok (s2, out') ∧
      out'.length = hd.len.val ∧
      ev.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q ev q2 ∧
      ev.below = [] ∧ ev.above = [] ∧ ev.up = [] ∧
      List.Forall₂ downRel [.unit hd.requested out'.val] ev.down ∧
      Sim refM refP rowsI addrL BOOT c s2 q2 ups n ∧
      q2.sending.length < q.sending.length := by
  obtain ⟨hse, at', sock, met, pay, m, rest, addrR, initializing, hch, hatn, hsock, hv, hfam, hadd, hrq,
    -, hcase⟩ := hready
  obtain ⟨hs4, hs6, hz4, hz6, hsA, hsU⟩ := hs.config
  obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s1.rows at'
  rw [hsock, Result.ok.injEq] at hr'; subst hr'
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
  obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
    have := n.hBounds; scalar_tac))
  obtain ⟨req, rep, pre, post, hsendOf, hsplit, hsim2⟩ :=
    sim_tx_pop refM refP rowsI addrL BOOT hRows hs hatn hsock hrm hv hv' t1 core.num.Usize.MAX
      s1.send_error s1.send_error_at (q.host.sent + 1) q.errors hs.errs
      (Nat.le_trans hs.sentBound (Nat.le_succ _)) hs.config.2.2.2.2.2.1
  have hfit : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hcase' : (initializing = false ∧ (unspecOf m.entry && acquiringOf c.boot) = false ∧
        resolved m.local c.s4 c.s6 = ok addrR) ∨
      (initializing = true ∧ addrR = m.local ∧ unspecOf m.entry = true ∧
        (sendFactsOf c q.host.ports q.host.bootstrap req).bootstrap = true) := by
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, h2 c.boot hs.boot.1, by rw [← hs4, ← hs6]; exact h3⟩
    · exact Or.inr ⟨h1, h2, h3, bootstrap_of_bootsNow hs h4 h5 hsendOf _⟩
  obtain ⟨A, sp, hA, hsp, hdlen_eq, -, hmk⟩ :=
    sendable_ipSend (st := q.host) hz4 hz6 hsU.2 hfam hadd hrq hsendOf hfit hcase'
  obtain ⟨⟨sp', _, tos, hl, df, hent, hsp', _, _, _, _⟩, _, hdp, hdata, _⟩ := hsendOf
  dsimp only at hsp' hdp hdata
  have hsp_eq : sp' = sp := UScalar.eq_of_val_eq (by omega)
  rcases hsp_eq with rfl
  have hne : sock.tx.len ≠ 0#usize := by intro h; have := hv.len; rw [h] at this; simp at this
  have hst' : sock.tx.start.val < met.length := hv.start
  have hfr := front_view refM mutM refP mutP hv
  have h0 := hv.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst', List.getElem?_eq_getElem hst', Option.some.injEq] at h0
  have hmeq : met.val[sock.tx.start.val]'hst' = m := h0
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
    have hfit' : m.offset.val + m.len.val ≤ pay.val.length := hfit
    simp only [List.length_take, List.length_drop]; omega
  have hdlen_m : hd.len.val = 8 + m.len.val := by
    rw [hdlen_eq, ← hdata, octs_length, octetsOf]; exact congrArg (8 + ·) hdatalen
  have hout' : out.length = 8 + m.len.val := by rw [hout, hdlen_m]
  obtain ⟨d, hd_ok, hdv⟩ := front_data_spec refM mutM refP mutP sock.tx met pay hv.hmeta hv.hpay
    hne hst' (by rw [hmeq]; exact hfit) (by rw [hmeq]; simp [Meta.options, hent])
  rw [hmeq] at hdv
  have hdl : d.length = m.len.val := by show d.val.length = _; rw [hdv]; exact hdatalen
  have hAc : SameIp addrR m.remote ({ addrs := A } : Udp.SendCtx).checksumAddrs := by
    rw [checksumAddrs_eq]; exact hA
  obtain ⟨x, hx, hsame⟩ := udp_addresses_spec addrR m.remote _ hAc
  rw [checksumAddrs_eq] at hsame
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  obtain ⟨sum0, sum1, s2', s3, out2, imb, cnt, hbegin, hs2', hcopy, hseal, hout2_lay, -⟩ :=
    begin_copy_seal_rfc x A hsame sp' m.port hd.len d out (by omega) hout
      (by simp only [Udp.maxLength] at hsmall; omega)
  rw [hdv] at hout2_lay
  have hout2_eq : octs out2.val = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) := by
    have hdgram : (⟨sp'.val, m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ :
        Udp.Datagram) = ⟨req.srcPort, req.dstPort, req.data⟩ := by
      rw [hsp', hdp]; exact congrArg (Udp.Datagram.mk _ _) hdata
    rw [hout2_lay, hdgram]
  obtain ⟨ipO, hallow, -, hdown⟩ := hmk (octs out2.val) hout2_eq
  set s2 : Udp X M P R AD :=
    { s1 with rows := back (some { sock with tx := q' }), turn := t1, chosen := core.num.Usize.MAX }
  have hfirst : Udp.first (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
      ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' = ok (some m) := by
    unfold Udp.first; simp [hsock, hfr]
  obtain ⟨bt, hfb, hloc⟩ : ∃ bt, Udp.first_boots (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
      memory.Memory X M P R AD) ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' = ok bt ∧
      (if bt then ok m.local else resolved m.local s1.source4 s1.source6) = ok addrR := by
    rcases hcase with ⟨-, h2, h3⟩ | ⟨-, h2, h3, h4, h5⟩
    · refine ⟨false, ?_, by simpa using h3⟩
      unfold Udp.first_boots; rw [hfirst]; simp only [bind_ok]
      apply boots_false_of
      rw [hs.boot.1, unspecified_source_spec c.boot refM mutM refP mutP rowsI addrL m _ hs.bootstrapMode, h2 c.boot hs.boot.1]
    · refine ⟨true, ?_, by simp [h2]⟩
      unfold Udp.first_boots; rw [hfirst]; simp only [bind_ok]
      have hrow1 : ∀ i, ∃ o, rowsI.row s1.rows i = ok o := fun i => by
        obtain ⟨o, _, h, _⟩ := hRows.1.1 s1.rows i; exact ⟨o, h⟩
      have capable : c.boot = .Acquiring := Result.ok_injective (hs.boot.1.symm.trans h4)
      obtain ⟨cb, hcb, hcbv⟩ := boots_spec .Acquiring refM mutM refP mutP rowsI addrL
        ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) (hs.bootstrapMode.trans capable) m n hs.count hrow1
      rw [h4, hcb, hcbv.2 ⟨by simp [h3, acquiringOf], h5⟩]
  have hemit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 now out = ok (s2, out2) := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
    have hlenout : Slice.len out = hd.len := UScalar.eq_of_val_eq (by rw [slice_len_val, hout])
    rw [hch]
    simp [s2, lift, hfb, hloc, hrm, hfr, hadd, hlenout, hent, hx, hbegin, hd_ok, hs2', hcopy, hseal,
      hpop, ht1]
  have hout2_len : out2.length = hd.len.val := by
    show out2.val.length = _
    rw [← octs_length, hout2_eq, Udp.layout_eq, List.length_append, Udp.length_headerBytes, hdlen_eq]
    rfl
  exact ⟨_, out2, .send (sendFactsOf c q.host.ports q.host.bootstrap req) req rep ipO,
    { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post },
    hemit, hout2_len,
    by show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts],
    ⟨⟨pre, post, hsplit, rfl⟩, ⟨hallow, rfl⟩, rfl, rfl⟩,
    rfl, rfl, rfl, .cons (hdown out2.val rfl) .nil, hsim2, by rw [hsplit]; simp⟩

/-- `Layer.unsent` drops the prepared datagram, records IP's SEND refusal for
`pull`, logs `.send` (handing the SEND request down) followed by `.takeError`
(taking IP's SEND error), and preserves `Sim`. -/
theorem unsent_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim refM refP rowsI addrL BOOT c s1 q ups n) (hready : Ready refM refP rowsI addrL BOOT s1 n hd)
    (now : U64) (f : Nr)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 es q2,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 now f = ok s2 ∧
      RunSteps facts q es q2 ∧
      es.flatMap Udp.Host.Ev.below = [belowOf (.never f)] ∧
      es.flatMap Udp.Host.Ev.above = [] ∧
      es.flatMap Udp.Host.Ev.up = [] ∧
      List.Forall₂ downRel [.request hd.requested] (es.flatMap Udp.Host.Ev.down) ∧
      Sim refM refP rowsI addrL BOOT c s2 q2 ups n ∧
      q2.sending.length < q.sending.length := by
  obtain ⟨hse, at', sock, met, pay, m, rest, addrR, initializing, hch, hatn, hsock, hv, hfam, hadd, hrq,
    -, hcase⟩ := hready
  obtain ⟨hs4, hs6, hz4, hz6, hsA, hsU⟩ := hs.config
  have herrs0 : q.errors = [] := by rw [hs.errs, hse]
  obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s1.rows at'
  rw [hsock, Result.ok.injEq] at hr'; subst hr'
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
  obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
    have := n.hBounds; scalar_tac))
  obtain ⟨req, rep, pre, post, hsendOf, hsplit, hsim2⟩ :=
    sim_tx_pop refM refP rowsI addrL BOOT hRows hs hatn hsock hrm hv hv' t1 core.num.Usize.MAX
      (some f) at' (q.host.sent + 1) [ipSendRefusalOf f] rfl (by simp) (Or.inr (ne_unfit hatn))
  have hfit : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hcase' : (initializing = false ∧ (unspecOf m.entry && acquiringOf c.boot) = false ∧
        resolved m.local c.s4 c.s6 = ok addrR) ∨
      (initializing = true ∧ addrR = m.local ∧ unspecOf m.entry = true ∧
        (sendFactsOf c q.host.ports q.host.bootstrap req).bootstrap = true) := by
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, h2 c.boot hs.boot.1, by rw [← hs4, ← hs6]; exact h3⟩
    · exact Or.inr ⟨h1, h2, h3, bootstrap_of_bootsNow hs h4 h5 hsendOf _⟩
  obtain ⟨A, sp, -, -, -, -, hmk⟩ :=
    sendable_ipSend (st := q.host) hz4 hz6 hsU.2 hfam hadd hrq hsendOf hfit hcase'
  set outBytes : Udp.Bytes := Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
    (Udp.transmittedChecksum (Udp.computedChecksum A
      (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) with houtBytes
  obtain ⟨ipO, hallow, hdown, -⟩ := hmk outBytes rfl
  set s2 : Udp X M P R AD :=
    { s1 with rows := back (some { sock with tx := q' }), turn := t1, chosen := core.num.Usize.MAX,
              send_error := some f, send_error_at := at' }
  have href := refuse_spec refM mutM refP mutP rowsI addrL BOOT
    ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' sock back hrm q' hpop
  have hunsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s1 now f = ok s2 := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    rw [hch]
    simp [s2, href, ht1]
  set q1 : Udp.Host.Run :=
    { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post }
  set q2 : Udp.Host.Run :=
    { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post,
             errors := [ipSendRefusalOf f] }
  refine ⟨_, [.send (sendFactsOf c q.host.ports q.host.bootstrap req) req rep ipO,
      .takeError (ipSendRefusalOf f)], q2,
    hunsent,
    RunSteps.cons (q1 := q1)
      (by show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts])
      ⟨⟨pre, post, hsplit, rfl⟩, ⟨hallow, rfl⟩, rfl, rfl⟩
      (RunSteps.cons (q1 := q2) trivial
        ⟨by simp [q1, herrs0], rfl, rfl, by simp [q1, q2, herrs0], rfl⟩ .nil),
    rfl, rfl, rfl, .cons hdown .nil, hsim2, by simp only [q2]; rw [hsplit]; simp⟩

/-- `Layer.wake` always returns in any `Sim` state, returns `U64.MAX` iff no
sends are queued (`q.sending = []`), and returns `U64.MAX - 1` when all
non-empty send queues are deferred. -/
theorem wake_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI addrL BOOT c s q ups n) :
    ∃ w : U64,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s = ok w ∧
      (q.sending = [] ↔ w = core.num.U64.MAX) ∧
      ((∀ i sock, i.val < n.val → rowsI.row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize ∨ (s.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)) →
        w ≠ core.num.U64.MAX →
        w.val = U64.max - 1 ∧ s.deferred_at ≠ core.num.U64.MAX ∧
          ∃ i sock, i.val < n.val ∧ rowsI.row s.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize) := by
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  have hnil_of_all0 : (∀ i sock, i.val < n.val → rowsI.row s.rows i = ok (some sock) →
      sock.tx.len = 0#usize) → q.sending = [] := by
    intro hall0
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    have hflat : (List.range n.val).flatMap g = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      rw [List.mem_range] at hj
      have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
      let ji : Usize := UScalar.ofNatCore j hjb
      have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
      obtain ⟨o, ho⟩ := hrow ji
      rcases o with _ | sock
      · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
      · have htx0 := hall0 ji sock (by omega) ho
        obtain ⟨es, met, pay, hv, -, hfa⟩ := (hg ji sock (by omega) ho).tx
        have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by have := hv.len; rw [htx0] at this; simpa using this.symm)
        subst hes0
        rw [List.forall₂_nil_left_iff] at hfa
        rwa [hjv] at hfa
    rw [hflat] at hperm
    exact List.perm_nil.1 hperm.symm
  have hall0_of_nil : q.sending = [] → ∀ i sock, i.val < n.val → rowsI.row s.rows i = ok (some sock) →
      sock.tx.len = 0#usize := by
    intro hnil i sock hi hsock
    obtain ⟨g, hg, _, hperm⟩ := hs.rows
    obtain ⟨es0, met, pay, hv, hfa⟩ := (hg i sock hi hsock).tx
    have hge : g i.val = [] := by
      have hfl : (List.range n.val).flatMap g = [] := by rw [hnil] at hperm; exact List.Perm.eq_nil hperm
      exact List.flatMap_eq_nil_iff.mp hfl i.val (List.mem_range.mpr hi)
    have hes_nil : es0 = [] := by
      cases es0 with
      | nil => rfl
      | cons _ _ => rw [hge] at hfa; cases hfa.2
    exact UScalar.eq_of_val_eq (by rw [hv.len, hes_nil]; rfl)
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
    obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT s.rows n a0.val
      hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
        simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
        rw [Nat.mod_eq_of_lt]
        rw [ha0]; split
        · scalar_tac
        · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
    have hns : Udp.next_sender ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s = ok r := by
      unfold Udp.next_sender
      simp only [hs.count, bind_ok]
      rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
        rw [ha0]; split <;> rfl, bind_ok, hr]
    cases r with
    | none =>
      have hall0 : ∀ i sock, i.val < n.val → rowsI.row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize := by
        intro i sock hi hsi
        obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
        exact hm k (by simp) hk i hkv.symm sock hsi
      refine ⟨core.num.U64.MAX, by
          unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          simp [hdef, hns],
        ⟨fun _ => rfl, fun _ => hnil_of_all0 hall0⟩,
        fun _ hne => absurd rfl hne⟩
    | some at' =>
      obtain ⟨hatn, sock, hsock, hne⟩ := hm
      refine ⟨0#u64, by
          unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          simp [hdef, hns],
        ⟨fun hnil => absurd (hall0_of_nil hnil at' sock hatn hsock) hne,
         fun h0 => absurd h0 (by decide)⟩,
        fun hall _ => by
          rcases hall at' sock hatn hsock with h0 | ⟨hdne, -⟩
          · exact absurd h0 hne
          · exact absurd hdef hdne⟩
  · obtain ⟨w, hw, h1, h2, h3⟩ := wake_deferred_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT
      s.rows n hrow n.val 0#usize false (by simp) (by simp)
    have hwd : Udp.wake_deferred ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ s = ok w := by
      unfold Udp.wake_deferred; simp [hs.count, hw]
    refine ⟨w, by
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        simp [hdef, hwd],
      ⟨fun hnil => h2 (fun i sock _ hi hsi => hall0_of_nil hnil i sock hi hsi) rfl,
       fun hwm => hnil_of_all0 (fun i sock hi hsi => (h1 hwm).2 i sock (by simp) hi hsi)⟩,
      fun hall hne => ?_⟩
    have hwval : w.val = U64.max - 1 :=
      h3 (fun i sock _ hi hsi => (hall i sock hi hsi).imp id And.right) hne
    have hex : ∃ i sock, i.val < n.val ∧ rowsI.row s.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize := by
      by_contra hno
      push Not at hno
      exact hne (h2 (fun i sock _ hi hsi => hno i sock hi hsi) rfl)
    exact ⟨hwval, hdef, hex⟩

/-- Every reachable `Sim` state in `Udp.Host.form Msg facts` is `Recoverable`
from any time `t`: every queued send can be drained by `.send` (when it fits
IP's `MMS_S`) or `.failSend .doesNotFit` (when it no longer fits), and every queued IP SEND error can then be drained by
`.deliverError` (since `q.errors.length ≤ q.host.sent`). -/
theorem recoverable_udp {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {addrL : memory.AddressList AD} {BOOT : Result Bootstrap}
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    {l : List (Udp.Host.Ev Msg)} {q : Udp.Host.Run}
    (hrun : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (hs : Sim refM refP rowsI addrL BOOT c s q ups n)
    (t : Nat) :
    (Udp.Host.form Msg facts).Recoverable l t := by
  have hallSend : ∀ p ∈ q.sending,
      ∀ st : Udp.Host.State,
        (∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap p.1) p.1 (.sent o p.2)) ∨
        ∃ r, Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap p.1) p.1 (.refused r) := by
    intro p hp st
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    have hmem := hperm.symm.mem_iff.1 hp
    rw [List.mem_flatMap] at hmem
    obtain ⟨j, hj, hpg⟩ := hmem
    rw [List.mem_range] at hj
    have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
    let ji : Usize := UScalar.ofNatCore j hjb
    have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
    obtain ⟨o, -, hro, -⟩ := hRows.1.1 s.rows ji
    rcases o with _ | sock
    · have hnil := (hgn ji (by omega) hro).1
      rw [hjv] at hnil; rw [hnil] at hpg; cases hpg
    · obtain ⟨es, met, pay, hv, -, hfa⟩ := (hg ji sock (by omega) hro).tx
      rw [hjv] at hfa
      have hex : ∃ m ∈ es, SendOf c pay.val m p := by
        have hmem : ∀ {l1 l2}, List.Forall₂ (SendOf c pay.val) l1 l2 → p ∈ l2 →
            ∃ m ∈ l1, SendOf c pay.val m p := by
          intro l1 l2 hfa' hp'
          induction hfa' with
          | nil => cases hp'
          | cons h _ ih =>
            rcases List.mem_cons.1 hp' with rfl | hp''
            · exact ⟨_, List.mem_cons_self, h⟩
            · obtain ⟨m, hm, hsm⟩ := ih hp''
              exact ⟨m, List.mem_cons_of_mem _ hm, hsm⟩
        exact hmem hfa hpg
      obtain ⟨m, -, hsm⟩ := hex
      by_cases hsf : Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap p.1) p.1
      · rcases sendOf_sendAllowed hs.config.2.2.2.2.2.2 hsm hsf with h | h
        · exact Or.inl h
        · exact Or.inr ⟨.sourceNotLocal, h⟩
      · exact Or.inr ⟨.doesNotFit, hsf⟩
  -- First drain `q.errors` once `q.sending = []`.
  have hdrainErrs : ∀ (es : List StackBoundary.SendRefusal) (l : List (Udp.Host.Ev Msg))
      (q : Udp.Host.Run),
      q.sending = [] → q.errors = es → es.length ≤ q.host.sent →
      Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
        (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q →
      (Udp.Host.form Msg facts).Recoverable l t := by
    intro es
    induction es with
    | nil =>
      intro l q hsn her _ hr
      exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), q, by simpa using hr, hsn, her⟩
    | cons r rest ih =>
      intro l q hsn her hle hr
      have hpos : 0 < q.host.sent := by simp at hle; omega
      set e : Udp.Host.Ev Msg := .deliverError r
      set q1 : Udp.Host.Run :=
        { q with host := { q.host with sent := q.host.sent - 1 }, errors := rest }
      have hstep : Udp.Host.RunStep (Message := Msg) q e q1 :=
        ⟨⟨[], rest, her, rfl⟩, ⟨hpos, rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨ext, hown, hfrom, hfin⟩ :=
        ih (l ++ [e]) q1 hsn rfl (by simp at hle; simp [q1]; omega)
          (Rfc.Runs.snoc hr ⟨trivial, hstep⟩)
      refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
      · intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨rfl, rfl⟩
        · exact hown e' he'
      · intro e' he' t' ht'
        rcases List.mem_cons.1 he' with rfl | he'
        · cases ht'
        · exact hfrom e' he' t' ht'
  -- Drain `q.sending` via `.send` or `.failSend`, then drain `q.errors`.
  have hdrainSend : ∀ (ss : List (Udp.Host.SendRequest × Option Udp.Host.Address))
      (l : List (Udp.Host.Ev Msg)) (q : Udp.Host.Run),
      q.sending = ss → q.errors.length ≤ q.host.sent →
      (∀ p ∈ ss, ∀ st : Udp.Host.State,
        (∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap p.1) p.1 (.sent o p.2)) ∨
        ∃ r, Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap p.1) p.1 (.refused r)) →
      Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
        (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q →
      (Udp.Host.form Msg facts).Recoverable l t := by
    intro ss
    induction ss with
    | nil =>
      intro l q hq hle _ hr
      exact hdrainErrs q.errors l q hq rfl hle hr
    | cons p rest ih =>
      intro l q hq hle hall hr
      rcases p with ⟨req, rep⟩
      rcases hall (req, rep) List.mem_cons_self q.host with ⟨o, hallow⟩ | ⟨rf, hrefuse⟩
      · set e : Udp.Host.Ev Msg := .send (sendFactsOf c q.host.ports q.host.bootstrap req) req rep o
        set q1 : Udp.Host.Run :=
          { q with host := { q.host with sent := q.host.sent + 1 }, sending := rest }
        have hf : e.Factual facts q := by
          show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts]
        have hstep : Udp.Host.RunStep (Message := Msg) q e q1 :=
          ⟨⟨[], rest, hq, rfl⟩, ⟨hallow, rfl⟩, rfl, rfl⟩
        obtain ⟨ext, hown, hfrom, hfin⟩ :=
          ih (l ++ [e]) q1 rfl (Nat.le_trans hle (Nat.le_succ _))
            (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp'))
            (Rfc.Runs.snoc hr ⟨hf, hstep⟩)
        refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨rfl, rfl⟩
          · exact hown e' he'
        · intro e' he' t' ht'
          rcases List.mem_cons.1 he' with rfl | he'
          · cases ht'
          · exact hfrom e' he' t' ht'
      · set e : Udp.Host.Ev Msg := .failSend (sendFactsOf c q.host.ports q.host.bootstrap req) req rep rf
        set q1 : Udp.Host.Run := { q with sending := rest }
        have hf : e.Factual facts q := by
          show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts]
        have hstep : Udp.Host.RunStep (Message := Msg) q e q1 :=
          ⟨⟨[], rest, hq, rfl⟩, ⟨hrefuse, rfl⟩, rfl, rfl⟩
        obtain ⟨ext, hown, hfrom, hfin⟩ :=
          ih (l ++ [e]) q1 rfl hle
            (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp'))
            (Rfc.Runs.snoc hr ⟨hf, hstep⟩)
        refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨rfl, rfl⟩
          · exact hown e' he'
        · intro e' he' t' ht'
          rcases List.mem_cons.1 he' with rfl | he'
          · cases ht'
          · exact hfrom e' he' t' ht'
  exact hdrainSend q.sending l q rfl hs.sentBound hallSend hrun


/-! ## Constructor (`Udp::new`) -/

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => rw [bind_tc_ok] at h; exact ⟨a, rfl, h⟩
  | vis e k => rw [bind_tc_vis] at h; exact absurd h.symm ok_not_vis
  | div =>
    rw [bind_tc_div] at h
    exact absurd h.symm (by intro h'; have := congrArg Result.match h'; simp at this)

/-- When `memory.queues_fit_loop` returns `ok true`, every populated socket
from `at'` up to `count` has receive and send queues whose metadata and payload
slices meet `layout` and fit `half`. -/
theorem queues_fit_loop_spec {M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (rows : R) (layout : memory.Layout) (half count : Usize) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      memory.queues_fit_loop refM refP rowsI rows layout half count at' = ok true →
      ∀ (i : Usize) (sock : Socket M P), at'.val ≤ i.val → i.val < count.val →
        rowsI.row rows i = ok (some sock) →
        ∃ rxm rxp txm txp,
          refM.as_ref sock.rx.meta = ok rxm ∧ refP.as_ref sock.rx.payload = ok rxp ∧
          refM.as_ref sock.tx.meta = ok txm ∧ refP.as_ref sock.tx.payload = ok txp ∧
          layout.entries.val ≤ rxm.length ∧ rxm.length ≤ half.val ∧
          layout.entries.val ≤ txm.length ∧ txm.length ≤ half.val ∧
          layout.payload_bytes.val ≤ rxp.length ∧ rxp.length ≤ half.val ∧
          layout.payload_bytes.val ≤ txp.length ∧ txp.length ≤ half.val := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle _ i _ hi1 hi2 _; omega
  | succ k ih =>
    intro at' hk hle hloop i sock hi1 hi2 hsi
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    rw [memory.queues_fit_loop] at hloop
    simp only [hlt, ↓reduceIte] at hloop
    obtain ⟨o, hro, hloop⟩ := bind_eq_ok hloop
    rcases o with _ | row
    · obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
      rw [hat1, bind_ok] at hloop
      by_cases e : i = at'
      · subst e; rw [hro] at hsi; simp at hsi
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact ih at1 (by omega) (by omega) hloop i sock (by omega) hi2 hsi
    · obtain ⟨rxm, hrxm, hloop⟩ := bind_eq_ok hloop
      obtain ⟨txm, htxm, hloop⟩ := bind_eq_ok hloop
      obtain ⟨rxp, hrxp, hloop⟩ := bind_eq_ok hloop
      obtain ⟨txp, htxp, hloop⟩ := bind_eq_ok hloop
      split at hloop; · simp at hloop
      split at hloop; · simp at hloop
      split at hloop; · simp at hloop
      split at hloop; · simp at hloop
      rename_i hc1 hc2 hc3 hc4
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
      rw [hat1, bind_ok] at hloop
      by_cases e : i = at'
      · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
        have h1 := slice_len_val rxm
        have h2 := slice_len_val txm
        have h3 := slice_len_val rxp
        have h4 := slice_len_val txp
        have hb1 : layout.entries.val ≤ rxm.length ∧ rxm.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc1
          have : ¬ (Slice.len rxm).val < layout.entries.val := hc1.1
          have : ¬ half.val < (Slice.len rxm).val := hc1.2
          omega
        have hb2 : layout.entries.val ≤ txm.length ∧ txm.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc2
          have : ¬ (Slice.len txm).val < layout.entries.val := hc2.1
          have : ¬ half.val < (Slice.len txm).val := hc2.2
          omega
        have hb3 : layout.payload_bytes.val ≤ rxp.length ∧ rxp.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc3
          have : ¬ (Slice.len rxp).val < layout.payload_bytes.val := hc3.1
          have : ¬ half.val < (Slice.len rxp).val := hc3.2
          omega
        have hb4 : layout.payload_bytes.val ≤ txp.length ∧ txp.length ≤ half.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc4
          have : ¬ (Slice.len txp).val < layout.payload_bytes.val := hc4.1
          have : ¬ half.val < (Slice.len txp).val := hc4.2
          omega
        exact ⟨rxm, rxp, txm, txp, hrxm, hrxp, htxm, htxp,
          hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact ih at1 (by omega) (by omega) hloop i sock (by omega) hi2 hsi

/-- `Udp.new_loop` closes and clears every populated socket from `at'` up to
`count`, preserving row count, slot count, and every slice's backing buffer. -/
theorem new_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) (count : Usize) :
    ∀ (k : Nat) (at' : Usize) (rows : R), count.val - at'.val = k → at'.val ≤ count.val →
      rowsI.count rows = ok count →
      ∃ rows', Udp.new_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD)
          count rows at' = ok rows' ∧
        rowsI.count rows' = ok count ∧
        Udp.Host.udpSlotCount rowsI rows' = Udp.Host.udpSlotCount rowsI rows ∧
        (∀ i, i.val < at'.val → rowsI.row rows' i = rowsI.row rows i) ∧
        (∀ i, at'.val ≤ i.val → i.val < count.val →
          (rowsI.row rows i = ok none → rowsI.row rows' i = ok none) ∧
          (∀ sock, rowsI.row rows i = ok (some sock) → rowsI.row rows' i = ok (some
            (Socket.mk 0#u16 false none SourceCheck.Unchecked SourceCheck.Unchecked none Bootstrap.Off
              (Queue.mk sock.rx.meta sock.rx.payload 0#usize 0#usize 0#usize none)
              (Queue.mk sock.tx.meta sock.tx.payload 0#usize 0#usize 0#usize none))))) := by
  intro k
  induction k with
  | zero =>
    intro at' rows hk hle hcnt
    have hlt : ¬ at' < count := by scalar_tac
    refine ⟨rows, by rw [Udp.new_loop]; simp [hlt], hcnt, rfl, fun _ _ => rfl,
      fun i hi1 hi2 => by omega⟩
  | succ k ih =>
    intro at' rows hk hle hcnt
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 rows at'
    rcases o with _ | sock
    · have hback := hRows.2.2 rows at' back hrm
      obtain ⟨rows', hloop, hcnt', hslots', hpre, hpost⟩ :=
        ih at1 rows (by omega) (by omega) hcnt
      refine ⟨rows', by rw [Udp.new_loop]; simp [hlt, hrm, hback, hat1, hloop],
        hcnt', hslots', fun i hi => hpre i (by omega), fun i hi1 hi2 => ?_⟩
      by_cases e : i = at'
      · subst e
        exact ⟨fun _ => (hpre i (by omega)).trans hro, fun sock hs => by rw [hro] at hs; simp at hs⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact hpost i (by omega) hi2
    · set sock1 : Socket M P :=
        Socket.mk 0#u16 false none SourceCheck.Unchecked SourceCheck.Unchecked none Bootstrap.Off
          (Queue.mk sock.rx.meta sock.rx.payload 0#usize 0#usize 0#usize none)
          (Queue.mk sock.tx.meta sock.tx.payload 0#usize 0#usize 0#usize none) with hsock1
      have hclose : Socket.close refM mutM refP mutP sock =
          ok (Socket.mk 0#u16 sock.deferred none SourceCheck.Unchecked SourceCheck.Unchecked none
            Bootstrap.Off (Queue.mk sock.rx.meta sock.rx.payload 0#usize 0#usize 0#usize none) sock.tx) := by
        unfold Socket.close Queue.clear; simp
      have hclear : Queue.clear refM mutM refP mutP sock.tx =
          ok (Queue.mk sock.tx.meta sock.tx.payload 0#usize 0#usize 0#usize none) := rfl
      obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 rows at' sock back hrm sock1
      have hslots1 : Udp.Host.udpSlotCount rowsI (back (some sock1)) =
          Udp.Host.udpSlotCount rowsI rows :=
        udpSlotCount_row_mut rowsI hRows hcnt hro hrm
      obtain ⟨rows', hloop, hcnt', hslots', hpre, hpost⟩ :=
        ih at1 (back (some sock1)) (by omega) (by omega) (by rw [hcnt1, hcnt])
      refine ⟨rows', ?_, hcnt', by rw [hslots', hslots1], fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · rw [Udp.new_loop]
        simp [hlt, hrm, hclose, hclear, hat1, hsock1]
        exact hloop
      · rw [hpre i (by omega), hrow1, ite_eq_right (fun e => by subst e; omega)]
      · by_cases e : i = at'
        · subst e
          refine ⟨fun h => by rw [hro] at h; simp at h, fun sock' hs => ?_⟩
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
          rw [hpre i (by omega), hrow1]; simp [hsock1]
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          have hri := hpost i (by omega) hi2
          rw [hrow1, ite_eq_right e] at hri
          exact hri

/-- `any_group`'s IPv4 loop answers `false` only when no address from `at'`
on is a group address, nor was one found before. -/
theorem any_group_loop0_spec (v4 : Slice U32) :
    ∀ (k : Nat) (at' : Usize) (found : Bool), v4.length - at'.val = k →
      ∃ b, any_group_loop0 v4 at' found = ok b ∧ (b = false → found = false ∧
        ∀ j, at'.val ≤ j → ∀ x, v4.val[j]? = some x → group4 x = ok false) := by
  have hmax : v4.length ≤ Usize.max := v4.property
  intro k
  induction k with
  | zero =>
    intro at' found hk
    have : ¬ at' < Slice.len v4 := by
      intro h; have : at'.val < (Slice.len v4).val := h; rw [slice_len_val] at this; omega
    refine ⟨found, by rw [any_group_loop0]; simp only [this, ↓reduceIte],
      fun h => ⟨h, fun j hj x hx => ?_⟩⟩
    have := (List.getElem?_eq_some_iff.1 hx).1
    have : v4.length = v4.val.length := rfl
    omega
  | succ k ih =>
    intro at' found hk
    have hlt' : at'.val < v4.length := by omega
    have hlt : at' < Slice.len v4 := by
      show at'.val < (Slice.len v4).val; rw [slice_len_val]; exact hlt'
    cases found
    · obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec v4 at' hlt')
      obtain ⟨g, hg, -⟩ := group4_spec x
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := ih at1 g (by simp at hat1v; omega)
      refine ⟨r, by rw [any_group_loop0]; simp only [hlt, ↓reduceIte, Bool.false_eq_true, hx, hg,
        bind_ok, hat1, hr], fun hrf => ⟨rfl, fun j hj y hy => ?_⟩⟩
      obtain ⟨hg0, hrest⟩ := hrv hrf
      by_cases e : j = at'.val
      · subst e
        rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hy
        have : y = x := by rw [← hy, hxv]
        rw [this, hg, hg0]
      · exact hrest j (by simp at hat1v; omega) y hy
    · exact ⟨true, by rw [any_group_loop0]; simp only [hlt, ↓reduceIte], fun h => by cases h⟩

/-- The same for `any_group`'s IPv6 loop. -/
theorem any_group_loop1_spec (v6 : Slice U128) :
    ∀ (k : Nat) (at' : Usize) (found : Bool), v6.length - at'.val = k →
      ∃ b, any_group_loop1 v6 found at' = ok b ∧ (b = false → found = false ∧
        ∀ j, at'.val ≤ j → ∀ x, v6.val[j]? = some x → group6 x = ok false) := by
  have hmax : v6.length ≤ Usize.max := v6.property
  intro k
  induction k with
  | zero =>
    intro at' found hk
    have : ¬ at' < Slice.len v6 := by
      intro h; have : at'.val < (Slice.len v6).val := h; rw [slice_len_val] at this; omega
    refine ⟨found, by rw [any_group_loop1]; simp only [this, ↓reduceIte],
      fun h => ⟨h, fun j hj x hx => ?_⟩⟩
    have := (List.getElem?_eq_some_iff.1 hx).1
    have : v6.length = v6.val.length := rfl
    omega
  | succ k ih =>
    intro at' found hk
    have hlt' : at'.val < v6.length := by omega
    have hlt : at' < Slice.len v6 := by
      show at'.val < (Slice.len v6).val; rw [slice_len_val]; exact hlt'
    cases found
    · obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec v6 at' hlt')
      obtain ⟨g, hg, -⟩ := group6_spec x
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := ih at1 g (by simp at hat1v; omega)
      refine ⟨r, by rw [any_group_loop1]; simp only [hlt, ↓reduceIte, Bool.false_eq_true, hx, hg,
        bind_ok, hat1, hr], fun hrf => ⟨rfl, fun j hj y hy => ?_⟩⟩
      obtain ⟨hg0, hrest⟩ := hrv hrf
      by_cases e : j = at'.val
      · subst e
        rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hy
        have : y = x := by rw [← hy, hxv]
        rw [this, hg, hg0]
      · exact hrest j (by simp at hat1v; omega) y hy
    · exact ⟨true, by rw [any_group_loop1]; simp only [hlt, ↓reduceIte], fun h => by cases h⟩

/-- `any_group` reads the host's addresses and answers `false` only when none
of them is a group address. -/
theorem any_group_spec {T : Type} (addrL : memory.AddressList T) (a : T) (b : Bool)
    (h : any_group addrL a = ok b) :
    ∃ v4 v6, addrL.ipv4 a = ok v4 ∧ addrL.ipv6 a = ok v6 ∧ (b = false →
      (∀ x ∈ v4.val, group4 x = ok false) ∧ ∀ x ∈ v6.val, group6 x = ok false) := by
  unfold any_group at h
  obtain ⟨v4, h4, h⟩ := bind_eq_ok h
  obtain ⟨v6, h6, h⟩ := bind_eq_ok h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  obtain ⟨f0, hf0, hf0v⟩ := any_group_loop0_spec v4 v4.length 0#usize false (by simp)
  obtain ⟨b1, hb1, hb1v⟩ := any_group_loop1_spec v6 v6.length 0#usize f (by simp)
  rw [hf0, Result.ok.injEq] at hf
  subst hf
  rw [hb1, Result.ok.injEq] at h
  subst h
  refine ⟨v4, v6, h4, h6, fun hbf => ?_⟩
  obtain ⟨hff, h6v⟩ := hb1v hbf
  obtain ⟨-, h4v⟩ := hf0v hff
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact h4v j (Nat.zero_le _) x hj
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact h6v j (Nat.zero_le _) x hj

theorem source4_of_loop_spec (v4 : Slice U32) :
    ∀ (k : Nat) (at' : Usize), v4.length - at'.val = k →
      ∃ i, source4_of_loop v4 at' = ok i ∧ (i ≠ 0#u32 → group4 i = ok false) ∧
        (i = 0#u32 → ∀ j x, at'.val ≤ j → v4.val[j]? = some x → x = 0#u32 ∨ group4 x = ok true) := by
  have hmax : v4.length ≤ Usize.max := v4.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨0#u32, ?_, fun h => absurd rfl h, fun _ j x hj hx => ?_⟩
    · rw [source4_of_loop]
      have : ¬ at' < Slice.len v4 := by
        intro h; have : at'.val < (Slice.len v4).val := h; rw [slice_len_val] at this; omega
      simp only [this, ↓reduceIte]
    · have := (List.getElem?_eq_some_iff.1 hx).1
      have : v4.length = v4.val.length := rfl
      omega
  | succ k ih =>
    intro at' hk
    have hlt' : at'.val < v4.length := by omega
    have hlt : at' < Slice.len v4 := by
      show at'.val < (Slice.len v4).val; rw [slice_len_val]; exact hlt'
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec v4 at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨g, hg, -⟩ := group4_spec x
    obtain ⟨r, hr, hr1, hr2⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : x ≠ 0#u32 ∧ g = false
    · refine ⟨x, ?_, fun _ => by rw [hg, hc.2], fun h => absurd h hc.1⟩
      have hxv0 : ¬ x.val = 0 := fun h => hc.1 (UScalar.eq_of_val_eq (by simpa using h))
      rw [source4_of_loop]; simp [hlt, hx, hg, hc.1, hc.2, hxv0]
    · refine ⟨r, ?_, hr1, fun h0 j y hj hy => ?_⟩
      · rw [source4_of_loop]
        have hcond : x = 0#u32 ∨ g = true := by
          by_cases hx0 : x = 0#u32
          · exact Or.inl hx0
          · right; cases g
            · exact absurd ⟨hx0, rfl⟩ hc
            · rfl
        rcases hcond with h | h
        · subst h; simp [hlt, hx, hg, hat1, hr]
        · simp [hlt, hx, hg, h, hat1, hr]
      · by_cases e : j = at'.val
        · subst e
          rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hy
          have hyx : y = x := by rw [← hy, hxv]
          rw [hyx]
          by_cases hx0 : x = 0#u32
          · exact Or.inl hx0
          · right; rw [hg]; cases g
            · exact absurd ⟨hx0, rfl⟩ hc
            · rfl
        · exact hr2 h0 j y (by simp at hat1v; omega) hy

theorem source4_of_spec {T : Type} (addrL : memory.AddressList T) (s4 : U32) (a : T) (v4 : Slice U32)
    (h4 : addrL.ipv4 a = ok v4) :
    ∃ i, source4_of addrL s4 a = ok i ∧ (s4 ≠ 0#u32 → i = s4) ∧
      (s4 = 0#u32 → (i ≠ 0#u32 → group4 i = ok false) ∧
        (i = 0#u32 → ∀ x ∈ v4.val, x = 0#u32 ∨ group4 x = ok true)) := by
  by_cases h0 : s4 = 0#u32
  · obtain ⟨i, hi, h1, h2⟩ := source4_of_loop_spec v4 v4.length 0#usize (by simp)
    refine ⟨i, by unfold source4_of; simp [h0, h4, hi], fun h => absurd h0 h, fun _ => ⟨h1, fun hi0 x hx => ?_⟩⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact h2 hi0 j x (Nat.zero_le _) hj
  · exact ⟨s4, by unfold source4_of; simp [h0], fun _ => rfl, fun h => absurd h h0⟩

/-- Successful construction reads and records the memory's bootstrap capability. -/
theorem new_configures_bootstrap {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) (start : Udp.new mem config host arenas = ok (some s₀)) :
    mem.BOOTSTRAP = ok s₀.bootstrap.mode := by
  unfold Udp.new at start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start; · simp at start
  obtain ⟨_, _, start⟩ := bind_eq_ok start
  split at start
  · obtain ⟨_, _, start⟩ := bind_eq_ok start
    obtain ⟨_, _, start⟩ := bind_eq_ok start
    obtain ⟨mode, configured, start⟩ := bind_eq_ok start
    unfold BootstrapMode.configured at configured
    obtain ⟨b, memoryMode, configured⟩ := bind_eq_ok configured
    have modeValue : mode = { mode := b, memory := () } := (Result.ok_injective configured).symm
    have stored : s₀.bootstrap = mode := by
      have frame := congrArg (fun value => value.bootstrap) (Option.some.inj (Result.ok_injective start))
      exact frame.symm
    rw [stored, modeValue]
    exact memoryMode
  · simp at start

/-- Any layer constructed by `Udp.new mem config host arenas = ok (some s₀)`
over lawful storage satisfies `CfgOk` and the initial simulation invariant `Sim`
for `c` determined purely from `(config, host, arenas)` (never naming `s₀`). -/
theorem new_sim {X M P R AD : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList AD) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) {b : Bootstrap} (hBOOT : BOOT = ok b)
    (hnew : Udp.new (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) config host arenas =
      ok (some s₀)) :
    let ad : memory.Addresses (Slice U32) (Slice U128) :=
      ⟨Udp.Host.readOr (addrL.ipv4 arenas.addresses) (Slice.new U32),
        Udp.Host.readOr (addrL.ipv6 arenas.addresses) (Slice.new U128)⟩
    let c : Cfg :=
      ⟨Udp.Host.readOr (source4_of addrL host.source4 arenas.addresses) host.source4, host.source6, host.size4_max, host.size6_max,
        config.payload_bytes.val, host.ephemeral_key, Udp.Host.udpSlotCount rowsI arenas.rows, ad, b⟩
    ∃ n, CfgOk c ∧
      Sim refM refP rowsI addrL BOOT c s₀ { host := { ports := [] }, sending := [], errors := [] } [] n := by
  dsimp only
  unfold Udp.new at hnew
  split at hnew; · simp at hnew
  rename_i hcfg_ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcfg_ok
  obtain ⟨hent_ne0, hpay_ge⟩ := hcfg_ok
  have hent_pos : 0 < config.entries.val := by
    by_contra h0
    exact hent_ne0 (UScalar.eq_of_val_eq (by show config.entries.val = 0; omega))
  have hmin_cap : Udp.Host.minReceiveBuffer false ≤ config.payload_bytes.val := by
    have hnot : ¬ config.payload_bytes.val < MIN_RECEIVE_BUFFER.val := hpay_ge
    have hmr : MIN_RECEIVE_BUFFER.val = 1452 := by unfold MIN_RECEIVE_BUFFER; rfl
    have hspec : Udp.Host.minReceiveBuffer false = 1452 := rfl
    omega
  obtain ⟨g4, hg4, -⟩ := group4_spec host.source4
  rw [hg4, bind_ok] at hnew
  split at hnew; · simp at hnew
  rename_i hg4_ok
  have hs4_ok : host.source4 ≠ 0#u32 → group4 host.source4 = ok false := by
    intro hne
    rw [hg4]
    cases g4 with
    | false => rfl
    | true =>
      exfalso; apply hg4_ok
      simp [hne]
  obtain ⟨g6, hg6, -⟩ := group6_spec host.source6
  rw [hg6, bind_ok] at hnew
  split at hnew; · simp at hnew
  rename_i hg6_ok
  have hs6_ok : host.source6 ≠ 0#u128 → group6 host.source6 = ok false := by
    intro hne
    rw [hg6]
    cases g6 with
    | false => rfl
    | true =>
      exfalso; apply hg6_ok
      simp [hne]
  obtain ⟨bg, hbg, hnew⟩ := bind_eq_ok hnew
  obtain ⟨v4, v6, had4, had6, hbgv⟩ := any_group_spec addrL arenas.addresses bg hbg
  have hadOf : (⟨Udp.Host.readOr (addrL.ipv4 arenas.addresses) (Slice.new U32),
      Udp.Host.readOr (addrL.ipv6 arenas.addresses) (Slice.new U128)⟩ :
      memory.Addresses (Slice U32) (Slice U128)) = ⟨v4, v6⟩ := by
    rw [Udp.Host.readOr_ok _ had4, Udp.Host.readOr_ok _ had6]
  obtain ⟨i4, hi4, hi4a, hi4b⟩ := source4_of_spec addrL host.source4 arenas.addresses v4 had4
  have hs4Of : Udp.Host.readOr (source4_of addrL host.source4 arenas.addresses) host.source4 = i4 :=
    Udp.Host.readOr_ok _ hi4
  rw [hadOf, hs4Of]
  set c : Cfg :=
    ⟨i4, host.source6, host.size4_max, host.size6_max,
      config.payload_bytes.val, host.ephemeral_key, Udp.Host.udpSlotCount rowsI arenas.rows, ⟨v4, v6⟩, b⟩
    with hcdef
  cases bg with
  | true => simp at hnew
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at hnew
  have hi4ok : i4 ≠ 0#u32 → group4 i4 = ok false := by
    intro hne
    by_cases hh : host.source4 = 0#u32
    · exact (hi4b hh).1 hne
    · rw [hi4a hh]; exact hs4_ok hh
  have hv4 : i4 = 0#u32 → ∀ x ∈ v4.val, x = 0#u32 := by
    intro h0 x hx
    have hh : host.source4 = 0#u32 := by
      by_contra hh; exact absurd (hi4a hh ▸ h0) hh
    rcases (hi4b hh).2 h0 x hx with h | h
    · exact h
    · rw [(hbgv rfl).1 x hx, Result.ok.injEq] at h; cases h
  have hcfgok : CfgOk c :=
    ⟨hmin_cap, hi4ok, hs6_ok, fun x hx => ⟨(hbgv rfl).1 x hx, fun h0 => hv4 h0 x hx⟩, (hbgv rfl).2⟩
  obtain ⟨need, hlay, hnew⟩ := bind_eq_ok hnew
  have hneed_fields : need.entries = config.entries ∧ need.payload_bytes = config.payload_bytes := by
    unfold memory.layout at hlay
    obtain ⟨i, -, hlay⟩ := bind_eq_ok hlay
    obtain ⟨i1, -, hlay⟩ := bind_eq_ok hlay
    obtain ⟨i2, -, hlay⟩ := bind_eq_ok hlay
    rw [Result.ok.injEq] at hlay
    rw [← hlay]; exact ⟨rfl, rfl⟩
  obtain ⟨n, hcnt, hnew⟩ := bind_eq_ok hnew
  split at hnew; · simp at hnew
  obtain ⟨b2, hqf, hnew⟩ := bind_eq_ok hnew
  cases b2 with
  | false => simp at hnew
  | true =>
    simp only [↓reduceIte] at hnew
    obtain ⟨half, hhalf, hhalfv⟩ := ok_of_spec (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
    have hhalf_le : half.val + half.val ≤ Usize.max := by
      have h2 : (2#usize).val = 2 := rfl
      have hm : (core.num.Usize.MAX).val = Usize.max := by scalar_tac
      rw [hhalfv, h2, hm]; omega
    unfold memory.queues_fit at hqf
    rw [hhalf, bind_ok, hcnt, bind_ok] at hqf
    have hfit := queues_fit_loop_spec refM refP rowsI arenas.rows need half n n.val 0#usize
      (by simp) (by simp) hqf
    obtain ⟨rows', hloop, hcnt', hslots', -, hpost⟩ :=
      new_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT hRows n n.val 0#usize arenas.rows
        (by simp) (by simp) hcnt
    rw [hloop, bind_ok, hi4, bind_ok] at hnew
    have mode : BootstrapMode.configured
        (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R AD) =
        ok { mode := b, memory := () } := by
      unfold BootstrapMode.configured
      change (BOOT >>= _) = _
      rw [hBOOT]
      simp only [Bind.bind, bind_ok]
    rw [mode, bind_ok, Result.ok.injEq, Option.some.injEq] at hnew
    subst hnew
    refine ⟨n, hcfgok, ?_⟩
    refine ⟨⟨rfl, rfl, rfl, rfl, ⟨had4, had6⟩, Or.inl rfl, hcfgok⟩, ⟨rfl, rfl⟩, hcnt', hslots', ?_, List.nodup_nil, ?_,
      (fun _ h => by cases h), rfl, (by simp), ?_, (fun _ _ => rfl), ⟨hBOOT, ?_, ?_⟩, rfl⟩
    · intro p
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro i sock hi hsi hp0
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, -, hro, -⟩ := hRows.1.1 arenas.rows i
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hp0; exact absurd rfl hp0
    · intro i _ si _ hi _ hsi _ hpi
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, -, hro, -⟩ := hRows.1.1 arenas.rows i
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hpi; exact absurd rfl hpi
    · refine ⟨fun _ => [], fun i sock hi hsi => ?_, fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, -, hro, -⟩ := hRows.1.1 arenas.rows i
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        subst hsi
        obtain ⟨rxm, rxp, txm, txp, hrxm, hrxp, htxm, htxp,
          h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfit i sock0 (by simp) hi hro
        rw [hneed_fields.1] at h1 h3
        rw [hneed_fields.2] at h5 h7
        have hpay_pos : 0 < config.payload_bytes.val := by
          have : Udp.Host.minReceiveBuffer false = 1452 := rfl
          omega
        refine ⟨by simp [handlePort],
          ⟨[], rxm, rxp, ⟨hrxm, hrxp, by omega, by simp, by simp, by change 0 < rxm.length; omega,
            fun _ hk => by simp at hk, by simp [UdpRing.Layout], by omega, by omega⟩,
            h5, (fun _ h => by cases h), (fun _ => rfl), (fun h => absurd rfl h)⟩,
          ⟨[], txm, txp, ⟨htxm, htxp, by omega, by simp, by simp, by change 0 < txm.length; omega,
            fun _ hk => by simp at hk, by simp [UdpRing.Layout], by omega, by omega⟩,
            h7, .nil⟩⟩
    · intro p
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro i sock hi hsi hp0
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, -, hro, -⟩ := hRows.1.1 arenas.rows i
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hp0; exact absurd rfl hp0
    · intro i sock hi hsi hb
      have ⟨hpN, hpS⟩ := hpost i (by simp) hi
      obtain ⟨o, -, hro, -⟩ := hRows.1.1 arenas.rows i
      rcases o with _ | sock0
      · rw [hpN hro] at hsi; simp at hsi
      · rw [hpS sock0 hro, Result.ok.injEq, Option.some.injEq] at hsi
        rw [← hsi] at hb; cases hb

end UdpLayerSim
