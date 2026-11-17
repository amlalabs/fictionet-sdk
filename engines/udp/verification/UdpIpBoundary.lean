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

/-- A SEND request carries the entire UDP datagram. Identification selection
stays with IP; RFC 1122 section 3.4 makes the SEND Id parameter optional. -/
def send (o : UdpSpec.Outgoing) : StackBoundary.IpSend where
  ipv6 := !o.source.isV4
  source := o.source.octets.map UdpSpec.toU
  destination := o.destination.octets.map UdpSpec.toU
  protocol := 17
  tos := (o.tos.map Fin.val).getD 0
  hopLimit := o.ttl.map Fin.val
  dontFragment := o.dontFragment
  options := o.options.map UdpSpec.toU
  payload := o.bytes.map UdpSpec.toU

/-- All SEND parameters have their IP meaning, including the optional TTL
and the complete options and datagram. No length or validity filter is
inserted between the two engine specifications. -/
theorem send_parameters (o : UdpSpec.Outgoing) :
    (send o).protocol = 17 ∧
    (send o).source = o.source.octets.map UdpSpec.toU ∧
    (send o).destination = o.destination.octets.map UdpSpec.toU ∧
    (send o).tos = (o.tos.map Fin.val).getD 0 ∧
    (send o).hopLimit = o.ttl.map Fin.val ∧
    (send o).dontFragment = o.dontFragment ∧
    (send o).options = o.options.map UdpSpec.toU ∧
    (send o).payload = o.bytes.map UdpSpec.toU := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive HandoffError where
  | otherProtocol
  | addressWidth
  | noSpecificDestination
  deriving DecidableEq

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
#print axioms receive_preserves
#print axioms step_transition
#print axioms missing_specific_destination

end UdpIpBoundary
