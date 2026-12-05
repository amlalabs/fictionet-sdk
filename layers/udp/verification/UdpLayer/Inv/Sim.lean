import RfcFormUdp
import RfcFormUdpReading
import StorageLaws
import LayerRfc
import UdpLayer.Lemmas.Queue
import UdpLayer.Lemmas.Rfc.OtherAddr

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

/-- The configuration: the interface's addresses and sizes (`source4`,
`source6`, `MMS_S` of each family), the octets each receive/send queue holds
at least, the RFC 6056 ephemeral-port seed, the populated socket slot count,
and the host's other addresses (`Udp.addresses`). -/
structure Cfg where
  s4 : U32
  s6 : U128
  z4 : Usize
  z6 : Usize
  cap : Nat
  ephemeralSeed : U32
  slotCount : Nat
  addrs : memory.Addresses
  boot : Bootstrap

/-- Valid configuration of the UDP layer: each receive queue holds at least
the RFC minimum receive buffer size (`Udp.Host.minReceiveBuffer false`,
RFC 1122 3.3.2 / RFC 8200 5), and any configured interface address is not a
group address (RFC 1122 3.2.1.3), nor any of the host's other addresses,
the host holds no other IPv4 address while the interface has none, and the
addresses do not carry `any_ip` (`Udp::new` refuses it): every address a
datagram goes from is one the host holds. -/
def CfgOk (c : Cfg) : Prop :=
  Udp.Host.minReceiveBuffer false ≤ c.cap ∧
  (c.s4 ≠ 0#u32 → group4 c.s4 = ok false) ∧
  (c.s6 ≠ 0#u128 → group6 c.s6 = ok false) ∧
  (∀ x ∈ c.addrs.v4.val, group4 x = ok false ∧ (c.s4 = 0#u32 → x = 0#u32)) ∧
  (∀ x ∈ c.addrs.v6.val, group6 x = ok false) ∧
  c.addrs.any_ip = false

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

/-- Environment draw corresponding to `ephemeral_draw seed (k % 2^32)`. -/
noncomputable def ephemeralDrawOf (seed : U32) (k : Nat) (_ : List Udp.Host.ReceivePort)
    (_ : Udp.Host.BindRequest) : Udp.Ephemeral.Draw := by
  classical
  let step : U32 := UScalar.ofNatCore (k % 2 ^ 32) (Nat.mod_lt k (by decide))
  exact if h : ∃ r, ephemeral_draw seed step = ok r then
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
        (OtherAddr c.addrs m.local m.remote ∧ sc = SourceCheck.Held))) ∨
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
structure Row
    (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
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
abbrev BootOk
    (c : Cfg) (t : R) (B : List Udp.Host.ReceivePort) (n : Usize) : Prop :=
  mem.BOOTSTRAP = ok c.boot ∧
    (∀ p, p ∈ B ↔ ∃ i s', i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s') ∧
      s'.port ≠ 0#u16 ∧ s'.bootstrap = .Acquiring ∧ c.boot = .Acquiring ∧ p = portOfSock s') ∧
    (∀ i s', i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s') → s'.bootstrap = .Acquiring →
      s'.port ≠ 0#u16 ∧ s'.address = none ∧ s'.remote = none)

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

variable {mem} in
/-- `Sim.boot` holds of rows that read the same at every place. -/
theorem boot_same
    {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c t B n) (hB : B' = B) (hsame : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j) :
    BootOk mem c t' B' n := by
  subst hB
  refine ⟨h.1, fun p => by rw [h.2.1 p]; simp [hsame], fun j sj hj hsj hbj => ?_⟩
  rw [hsame] at hsj
  exact h.2.2 j sj hj hsj hbj

variable {mem} in
/-- `Sim.boot` holds of rows whose sockets correspond one for one, each
keeping its port, permission, address and remote. -/
theorem boot_congr
    {c : Cfg} {t t' : R} {B B' : List Udp.Host.ReceivePort} {n : Usize}
    (h : BootOk mem c t B n) (hB : B' = B)
    (hfw : ∀ i s0, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0) → ∃ s1, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1) ∧
      s1.port = s0.port ∧ s1.bootstrap = s0.bootstrap ∧ s1.address = s0.address ∧ s1.remote = s0.remote)
    (hbw : ∀ i s1, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some s1) → ∃ s0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s0) ∧
      s1.port = s0.port ∧ s1.bootstrap = s0.bootstrap ∧ s1.address = s0.address ∧ s1.remote = s0.remote) :
    BootOk mem c t' B' n := by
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
structure Sim
    (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : s.source4 = c.s4 ∧ s.source6 = c.s6 ∧
    s.size4_max = c.z4 ∧ s.size6_max = c.z6 ∧
    mem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref s.addresses = ok c.addrs ∧ (s.send_error = none ∨ s.send_error_at ≠ UNFIT) ∧
    CfgOk c
  ephemeral : s.ephemeral_seed = c.ephemeralSeed ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 32
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n
  slots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows = c.slotCount
  ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some s') ∧
    s'.port ≠ 0#u16 ∧ p = portOfSock s'
  nodup : q.host.ports.Nodup
  apart : ∀ i j si sj, i.val < n.val → j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some si) →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 → i ≠ j →
    ¬ (portOfSock si).Overlaps (portOfSock sj)
  heldPorts : ∀ h ∈ q.host.held, h.port ∈ q.host.ports
  errs : q.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  sentBound : q.errors.length ≤ q.host.sent
  rows : ∃ g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address),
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
def RowsOk : Prop :=
  RowsLaw rowsI ∧ (∀ t n i, rowsI.count t = ok n → n.val ≤ i.val → rowsI.row t i = ok none) ∧
    ∀ t i back, rowsI.row_mut t i = ok (none, back) → back none = t

end UdpLayerSim
