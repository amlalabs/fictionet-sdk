import UdpEngineSpec
import IpEngineSpec

/-! Representation conversion at the datagram boundary. These lemmas are
parts of interface agreement, not a closing theorem: ICMP callbacks and the
addressless initialization case still require the owning engines to agree.
No protocol predicate is replaced by successful conversion. -/

namespace UdpIpBoundary

def octet (b : UInt8) : UdpSpec.Octet := ⟨b.toNat, b.toNat_lt_size⟩

theorem octet_roundtrip (b : UInt8) : UdpSpec.toU (octet b) = b := by
  cases b
  rfl

inductive HandoffError where
  | otherProtocol
  | addressWidth
  | noSpecificDestination
  | identificationUnsupported
  deriving DecidableEq

/-- IP has no SEND Id parameter, whereas UDP exposes one. Until that API is
reconciled this diagnostic adapter fails explicitly for a requested Id; it
does not add a refusal rule to either engine's transition relation. -/
def send (o : UdpSpec.Outgoing) : Except HandoffError StackBoundary.IpSend :=
  match o.id with
  | some _ => .error .identificationUnsupported
  | none => .ok {
      ipv6 := !o.source.isV4
      source := o.source.octets.map UdpSpec.toU
      destination := o.destination.octets.map UdpSpec.toU
      protocol := 17
      tos := (o.tos.map Fin.val).getD 0
      hopLimit := o.ttl.map Fin.val
      dontFragment := o.dontFragment
      options := o.options.map UdpSpec.toU
      payload := o.bytes.map UdpSpec.toU }

/-- A successful SEND conversion preserves its parameters and has no
requested Identification to lose. This is not total SEND agreement. -/
theorem send_parameters (o : UdpSpec.Outgoing) (request : StackBoundary.IpSend)
    (converted : send o = .ok request) :
    o.id = none ∧ request.ipv6 = !o.source.isV4 ∧ request.protocol = 17 ∧
    request.source = o.source.octets.map UdpSpec.toU ∧
    request.destination = o.destination.octets.map UdpSpec.toU ∧
    request.tos = (o.tos.map Fin.val).getD 0 ∧
    request.hopLimit = o.ttl.map Fin.val ∧
    request.dontFragment = o.dontFragment ∧
    request.options = o.options.map UdpSpec.toU ∧
    request.payload = o.bytes.map UdpSpec.toU := by
  unfold send at converted
  cases h : o.id <;> rw [h] at converted
  · cases converted
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases converted

theorem requested_identification_unsupported (o : UdpSpec.Outgoing) (id : UdpSpec.Word)
    (requested : o.id = some id) : send o = .error .identificationUnsupported := by
  simp only [send, requested]

/-- Width checking converts the representation, without padding, truncation
or choosing a host address in place of IP's specific destination. -/
def address (ipv6 : Bool) (bytes : List UInt8) : Except HandoffError UdpSpec.Address :=
  if ipv6 then
    if h : (bytes.map octet).length = 16 then .ok (.v6 (bytes.map octet) h)
    else .error .addressWidth
  else
    if h : (bytes.map octet).length = 4 then .ok (.v4 (bytes.map octet) h)
    else .error .addressWidth

/-- Retain the IP delivery beside its UDP view. The caller must keep that
context until UDP has returned Port Unreachable or released the delivery;
reconstructing a packet from payload and options would lose its identity. -/
def receive (cfg : IpSpec.Config) (d : StackBoundary.IpDelivery) :
    Except HandoffError (UdpSpec.Datagram × StackBoundary.IpDelivery) :=
  if d.protocol ≠ 17 then .error .otherProtocol else
  match address d.ipv6 d.source with
  | .error e => .error e
  | .ok source =>
    match address d.ipv6 d.destination with
    | .error e => .error e
    | .ok destination =>
      match d.specDest with
      | none => .error .noSpecificDestination
      | some bytes =>
        match address d.ipv6 bytes with
        | .error e => .error e
        | .ok specific =>
          let tos := if d.ipv6 then
            FictionetSpec.Ip.byteAt d.header 0 % 16 * 16 + FictionetSpec.Ip.byteAt d.header 1 / 16
            else FictionetSpec.Ip.byteAt d.header 1
          .ok (⟨source, destination, specific, d.payload.map octet,
            (d.header.drop (if d.ipv6 then 40 else 20)).map octet,
            ⟨tos % 256, Nat.mod_lt _ (by decide)⟩, d.reportable,
            !d.ipv6 && IpSpec.broadcastTo4 cfg d.destination⟩, d)

/-- A successful conversion keeps the exact delivery context, payload,
options, and IP's error-suppression and broadcast decisions. -/
theorem receive_preserves (cfg : IpSpec.Config) (d : StackBoundary.IpDelivery)
    (p : UdpSpec.Datagram) (context : StackBoundary.IpDelivery)
    (converted : receive cfg d = .ok (p, context)) :
    context = d ∧ p.bytes = d.payload.map octet ∧ p.replyAllowed = d.reportable ∧
      p.options = (d.header.drop (if d.ipv6 then 40 else 20)).map octet ∧
      p.directedBroadcast = (!d.ipv6 && IpSpec.broadcastTo4 cfg d.destination) := by
  unfold receive at converted
  repeat' split at converted
  all_goals cases converted
  all_goals simp_all

/-- The specific destination of an addressless input is genuinely absent.
It can only be demultiplexed to a wildcard binding. -/
abbrev AddresslessDatagram :=
  StackBoundary.Datagram UdpSpec.Address UdpSpec.Octet (Option UdpSpec.Address)

def receiveAddressless (d : StackBoundary.IpDelivery) :
    Except HandoffError AddresslessDatagram := do
  if d.protocol != 17 then throw .otherProtocol
  if d.ipv6 || !IpSpec.limited4 d.destination || d.specDest.isSome then
    throw .noSpecificDestination
  let source ← address false d.source
  let destination ← address false d.destination
  return ⟨source, destination, none, d.payload.map octet, (d.header.drop 20).map octet,
    ⟨FictionetSpec.Ip.byteAt d.header 1 % 256, Nat.mod_lt _ (by decide)⟩, false, true⟩

/-- Deliver only an IPv4 server reply to the wildcard DHCP client binding.
UDP validates its own header and checksum before returning the payload. -/
def addresslessReply (s : UdpSpec.State) (d : AddresslessDatagram) : Option (List UInt8) := do
  if d.specificDestination.isSome then none else
  let h ← (UdpSpec.validate s.requireChecksum d).toOption
  if h.srcPort != 67 || h.dstPort != 68 then none else
  let b ← s.bound.find? (fun b => b.address.isNone && b.port.val == h.dstPort)
  if s.receiveBuffer < UdpSpec.used s b + h.length then none else
    some (((d.bytes.take h.length).drop 8).map UdpSpec.toU)

/-- The initialization bit is attached by the call that selected the
zero source, alongside the ordinary UDP-to-IP metadata. -/
def sendInitialization (s : UdpSpec.State) (c : UdpSpec.Send) :
    Option StackBoundary.IpSend :=
  match UdpSpec.sendInitialization s c with
  | .error _ => none
  | .ok output =>
    match send output with
    | .error _ => none
    | .ok request => some { request with initializing := true }

theorem initializing_send_parameters (s : UdpSpec.State) (c : UdpSpec.Send)
    {request : StackBoundary.IpSend} (sent : sendInitialization s c = some request) :
    request.initializing = true ∧ request.ipv6 = false ∧ request.source = [0, 0, 0, 0] ∧
      request.destination = [255, 255, 255, 255] ∧ request.protocol = 17 := by
  unfold sendInitialization at sent
  cases selected : UdpSpec.sendInitialization s c with
  | error e =>
    rw [selected] at sent
    cases sent
  | ok output =>
    rw [selected] at sent
    dsimp only at sent
    have h := UdpSpec.sendInitialization_parameters s c output selected
    cases converted : send output with
    | error e =>
      rw [converted] at sent
      cases sent
    | ok ip =>
      rw [converted] at sent
      injection sent with mapped
      subst request
      obtain ⟨_, family, protocol, source, destination, _⟩ := send_parameters output ip converted
      refine ⟨rfl, ?_, ?_, ?_, protocol⟩
      · simpa [h.2.2.2.2.1, UdpSpec.outgoing, UdpSpec.Address.isV4] using family
      · simpa [h.2.2.2.2.1, UdpSpec.outgoing, UdpSpec.Address.octets, UdpSpec.toU] using source
      · simpa [h.2.2.2.2.1, h.2.2.2.2.2, UdpSpec.outgoing, UdpSpec.Address.octets,
          UdpSpec.toU] using destination

/-- An IP delivery enters UDP through its existing input operation. -/
def step (cfg : IpSpec.Config) (s : UdpSpec.State) (d : StackBoundary.IpDelivery) :
    Except HandoffError (UdpSpec.State × StackBoundary.IpDelivery) :=
  match receive cfg d with
  | .error e => .error e
  | .ok (p, context) => .ok (UdpSpec.ipInput s (.datagram p), context)

/-- Every successful adapter call is UDP's actual input transition and
returns the original IP context. This includes malformed UDP payloads, which
UDP itself validates and handles. -/
theorem step_transition (cfg : IpSpec.Config) (s : UdpSpec.State)
    (d : StackBoundary.IpDelivery) (after : UdpSpec.State)
    (context : StackBoundary.IpDelivery) (taken : step cfg s d = .ok (after, context)) :
    context = d ∧ ∃ p, receive cfg d = .ok (p, d) ∧
      UdpSpec.Transition s (.ipStep (some (.datagram p))) (.stepped true) after := by
  cases converted : receive cfg d with
  | error e => simp [step, converted] at taken
  | ok result =>
    rcases result with ⟨p, original⟩
    have same := (receive_preserves cfg d p original converted).1
    subst original
    simp [step, converted] at taken
    obtain ⟨rfl, rfl⟩ := taken
    exact ⟨rfl, p, rfl, .ipInput s (.datagram p)⟩

/-- No invented specific destination can hide the initialization gap: the
current UDP input type requires an address even when IP has none to supply. -/
theorem missing_specific_destination (cfg : IpSpec.Config) (d : StackBoundary.IpDelivery)
    (udp : d.protocol = 17) (missing : d.specDest = none)
    (source : UdpSpec.Address) (destination : UdpSpec.Address)
    (hs : address d.ipv6 d.source = .ok source)
    (hd : address d.ipv6 d.destination = .ok destination) :
    receive cfg d = .error .noSpecificDestination := by
  simp [receive, udp, missing, hs, hd]

#print axioms octet_roundtrip
#print axioms send_parameters
#print axioms requested_identification_unsupported
#print axioms receive_preserves
#print axioms step_transition
#print axioms missing_specific_destination

end UdpIpBoundary
