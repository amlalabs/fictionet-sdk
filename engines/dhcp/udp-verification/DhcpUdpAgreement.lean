import DhcpEngineSpec.AddressWithdrawal
import IpAddressView
import UdpIpBoundary

/-! DHCP over IPv4 and UDP in the limited-broadcast profile. The host supplies
the interface address on server reception and reports that direct hardware
unicast is unavailable. Relays and clients with an address use UDP SEND. -/

namespace DhcpUdpAgreement

open DhcpEngineSpec

def addressBytes (a : UInt32) : List UInt8 := FictionetSpec.Ip.natBytes 4 a.toNat

def address4 (a : UInt32) : UdpSpec.Address :=
  .v4 ((addressBytes a).map UdpIpBoundary.octet) (by simp [addressBytes, FictionetSpec.Ip.natBytes])

def send (udp : UdpSpec.State) (binding : UdpSpec.Binding) (out : Dhcp.Interface.Outgoing) :
    Option StackBoundary.IpSend := do
  if out.dest.linkDst.isSome then none else
  if out.dest.linkBroadcast != (out.dest.dstIp == 0xffffffff) then none else
  if binding.port.val != 67 && binding.port.val != 68 then none else
  let port ← if h : out.dest.dstPort < 65536 then some (⟨out.dest.dstPort, h⟩ : UdpSpec.Word)
    else none
  let c : UdpSpec.Send := {
    binding, source := out.dest.srcIp.map address4, destination := address4 out.dest.dstIp,
    destinationPort := port, payload := out.payload.map UdpIpBoundary.octet }
  if out.dest.srcIp == some 0 then UdpIpBoundary.sendInitialization udp c
  else
    let source ← (UdpSpec.sendResult udp c).toOption
    (UdpIpBoundary.send (UdpSpec.outgoing c source)).toOption

theorem server_broadcast_profile {request reply : Message} {dest : Dest}
    (allowed : ReplyRoute request reply false dest)
    (clientLocal : request.giaddr = 0) (unconfigured : request.ciaddr = 0)
    (notInform : request.msgType ≠ .inform) :
    dest.linkDst = none ∧ dest.linkBroadcast = true ∧ dest.dstIp = 0xffffffff := by
  rcases allowed with ⟨rfl, direct⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · by_cases nak : reply.msgType = .nak
    · simp [serverDestination, clientLocal, notInform, nak]
    · by_cases broadcast : request.broadcast = true
      · simp [serverDestination, clientLocal, unconfigured, notInform, nak, broadcast]
      · exact Bool.noConfusion (direct clientLocal unconfigured
          (Bool.eq_false_iff.mpr broadcast) nak notInform)
  · exact ⟨rfl, rfl, rfl⟩

def clientReceiveAddressless {Client : Type} (client : Interface.Client Client)
    (udp : UdpSpec.State) (ip : StackBoundary.IpDelivery) : Option Message := do
  let datagram ← (UdpIpBoundary.receiveAddressless ip).toOption
  let bytes ← UdpIpBoundary.addresslessReply udp datagram
  client.receive bytes

/-- The ordinary UDP socket path is used once IP can name a specific
destination. A client processes replies from the server port only. -/
def clientReceived {Client : Type} (client : Interface.Client Client)
    (datagram : UdpSpec.Received) : Option Message :=
  if datagram.source.isV4 && datagram.destination.isV4 &&
      datagram.sourcePort == 67 && datagram.destinationPort == 68 then
    client.receive (datagram.payload.map UdpSpec.toU)
  else none

/-- Server requests arrive from a client or a relay. The host supplies the
IPv4 address of the receiving interface for pool selection. -/
def serverReceived {Server : Type} (server : Interface.Server Server)
    (interfaceAddress : UInt32) (datagram : UdpSpec.Received) : Option Received :=
  if datagram.source.isV4 && datagram.destination.isV4 &&
      (datagram.sourcePort == 68 || datagram.sourcePort == 67) && datagram.destinationPort == 67 then
    server.receive ⟨datagram.payload.map UdpSpec.toU, interfaceAddress, false⟩
  else none

theorem serverReceived_profile {Server : Type} {server : Interface.Server Server} {cfg : ServerConfig}
    (correct : Interface.ServerObligations cfg server) {interfaceAddress : UInt32}
    {datagram : UdpSpec.Received} {request : Received}
    (taken : serverReceived server interfaceAddress datagram = some request) :
    request.interfaceAddress = interfaceAddress ∧ request.directUnicastPossible = false := by
  unfold serverReceived at taken
  split at taken
  · exact (correct.receiveSound _ _ taken).2
  · cases taken

/-- An addressless UDP delivery enters the very same DHCP decoder as an
addressed delivery, after validating the UDP checksum, ports and binding. -/
theorem clientReceiveAddressless_sound {Client : Type} {client : Interface.Client Client} {cfg : ClientConfig}
    (correct : Interface.ClientObligations cfg client) {udp : UdpSpec.State}
    {ip : StackBoundary.IpDelivery} {message : Message}
    (taken : clientReceiveAddressless client udp ip = some message) :
    ∃ datagram bytes wire, UdpIpBoundary.receiveAddressless ip = .ok datagram ∧
      UdpIpBoundary.addresslessReply udp datagram = some bytes ∧
      Interface.Deliverable bytes wire ∧ Interface.ofWire wire = some message := by
  unfold clientReceiveAddressless at taken
  cases delivered : UdpIpBoundary.receiveAddressless ip with
  | error e => simp [delivered, Except.toOption, Option.bind] at taken
  | ok datagram =>
    cases admitted : UdpIpBoundary.addresslessReply udp datagram with
    | none => simp [delivered, Except.toOption, Option.bind, admitted] at taken
    | some bytes =>
      simp [delivered, Except.toOption, Option.bind, admitted] at taken
      obtain ⟨wire, decoded, meaning⟩ := correct.receiveSound _ _ taken
      exact ⟨datagram, bytes, wire, rfl, admitted, decoded, meaning⟩

/-- Publish the projection of the owner state after each client call. Static
IPv6 addresses and the services supplied by this host are carried along. -/
def hostView (udp : UdpSpec.State) (services : UdpSpec.IpServices) (client : ClientState) :
    UdpSpec.HostView :=
  ⟨(udp.addresses.filter fun a => !a.isV4) ++ client.addresses.map address4, services⟩

def publish (cfg : IpSpec.Config) (ip : IpSpec.Machine) (udp : UdpSpec.State)
    (services : UdpSpec.IpServices) (client : ClientState) :
    (IpSpec.Config × IpSpec.Machine) × UdpSpec.State :=
  (IpSpec.AddressView.takeView cfg (AddressWithdrawal.view4 client) ip,
    UdpSpec.setHost udp (hostView udp services client))

theorem publish_withdrawn {cfg : IpSpec.Config} {ip : IpSpec.Machine} {udp : UdpSpec.State}
    {services : UdpSpec.IpServices} {client : ClientState} {a : UInt32}
    (gone : a ∉ client.addresses) (ordinary : a.toNat / 2 ^ 24 ≠ 0)
    (request : StackBoundary.IpSend) (fromA : request.source = addressBytes a) :
    ¬ IpSpec.Sendable4 (publish cfg ip udp services client).1.1
      (publish cfg ip udp services client).1.2 request := by
  apply IpSpec.AddressView.withdrawn_not_sendable cfg (AddressWithdrawal.view4 client)
    (publish cfg ip udp services client).1.2 (x := a.toBitVec) ?_ ordinary request fromA
  intro member
  obtain ⟨other, owned, equal⟩ := List.mem_map.mp member
  have same : other = a := UInt32.eq_of_toBitVec_eq equal
  exact gone (same ▸ owned)

namespace Bootstrap

open DhcpEngineSpec.Satisfiable
open FictionetSpec.Ip

def clientBinding : UdpSpec.Binding := ⟨none, 68⟩

def udp : UdpSpec.State :=
  let initial := UdpSpec.initial [] ⟨fun _ _ => none, fun _ _ _ => (1480, 1480)⟩
    1480 0 ⟨1024, 65535, by decide, by decide⟩ false true
  UdpSpec.bind initial none 68 (.ok clientBinding)

def outgoing : Dhcp.Interface.Outgoing := ⟨rebootRequestPayload, rebootRequest.dest.toWire⟩

def request : StackBoundary.IpSend := (send udp clientBinding outgoing).getD {
  ipv6 := false, source := [], destination := [], protocol := 0, tos := 0, options := [],
  dontFragment := false, hopLimit := none, payload := [] }

set_option maxRecDepth 4096 in
theorem request_handoff :
    DhcpEngineSpec.Interface.ClientDatagram rebootRequest.message rebootRequest.dest outgoing ∧
    send udp clientBinding outgoing = some request ∧
    request.initializing = true ∧ request.source = [0, 0, 0, 0] ∧
    request.destination = [255, 255, 255, 255] := by
  exact ⟨rebootRequest_datagram, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

def cfg : IpSpec.Config :=
  { IpSpec.RfcExamples.config with local4 := fun _ => false, upper4 := fun n => n == 17 }

def ip : IpSpec.Machine := IpSpec.Interface.start cfg 0

set_option maxRecDepth 4096 in
theorem request_sendable : IpSpec.Sendable4 cfg ip request := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by decide +kernel)⟩ <;> first
  | decide +kernel
  | simp [IpSpec.SendOptions4, IpSpec.wireOptions4, IpSpec.originOptions4, IpSpec.stampArea,
        Ipv4OptionsError, frameIpv4Options, show request.options = [] by decide +kernel]

theorem request_next_hop :
    IpSpec.NextHop cfg ip false request.source request.destination request.tos request.destination ip.routes :=
  .direct (by decide +kernel)

private def ipv4Bytes (source destination payload : List UInt8) : List UInt8 :=
  withChecksum ([0x45, 0] ++ natBytes 2 (20 + payload.length) ++
    [0, 0, 0, 0, 64, 17, 0, 0] ++ source ++ destination) 10 ++ payload

def requestWire : List UInt8 := ipv4Bytes request.source request.destination request.payload

set_option maxRecDepth 4096 in
theorem request_transmitted :
    ∃ after, IpSpec.Admitted cfg ip (.send request) after ∧
      ⟨request.destination, requestWire⟩ ∈ after.transmitted := by
  have encoded : IpSpec.Emits4 ip request requestWire := by
    unfold IpSpec.Emits4 ChecksumVerifies
    decide +kernel
  have fresh : IpSpec.FreshId ip request requestWire := .inr (by simp [ip, IpSpec.Interface.start])
  refine ⟨_, .accept (.send4 _ _ _ _ _ request_sendable encoded fresh request_next_hop) ?_, ?_⟩
  · decide +kernel
  · simp

def replyPayload : List UInt8 :=
  let send : UdpSpec.Send := {
    binding := ⟨none, 67⟩, destination := address4 0xffffffff, destinationPort := 68,
    payload := ackPayload.map UdpIpBoundary.octet }
  (UdpSpec.datagramFor send (address4 0xc0000201)).map UdpSpec.toU

def replyWire : List UInt8 :=
  ipv4Bytes [192, 0, 2, 1] [255, 255, 255, 255] replyPayload

def reply : StackBoundary.IpDelivery :=
  IpSpec.delivery4 (IpSpec.stampHeader4 ip.now none (IpSpec.header4 replyWire))
    (IpSpec.payload4 replyWire) (IpSpec.datagram4 replyWire)
    (IpSpec.mayReport4 cfg (IpSpec.datagram4 replyWire) .broadcast) none

set_option maxRecDepth 4096 in
theorem reply_delivered :
    IpSpec.Admitted cfg ip (.packet4 replyWire .broadcast) (ip.deliver reply) := by
  refine .accept (.packet4 _ _ _ _ _
    (.whole _ _ _ _ _ ?_ ?_ ?_ ?_ (.inl rfl) (.upper _ none ?_ ?_ ?_))
    (.done _ rfl rfl)) ?_
  · unfold IpSpec.WellFormed4 ChecksumVerifies
    decide +kernel
  · unfold IpSpec.Addressed4
    decide +kernel
  · unfold IpSpec.Clean4
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have destination : IpSpec.destination4 (IpSpec.header4 replyWire) = [255, 255, 255, 255] := by
      decide +kernel
    simp [IpSpec.SpecDest, cfg, destination, IpSpec.broadcastTo4, IpSpec.limited4]
  · decide +kernel

set_option maxRecDepth 4096 in
theorem reply_handoff :
    IpSpec.SpecDest cfg false reply.destination reply.specDest ∧
    clientReceiveAddressless (client exampleClient) udp reply = some ackMessage := by
  constructor
  · have destination : reply.destination = [255, 255, 255, 255] := by decide +kernel
    have spec : reply.specDest = none := rfl
    simp [IpSpec.SpecDest, cfg, destination, spec, IpSpec.broadcastTo4, IpSpec.limited4]
  · have delivered :
        (do
          let d ← (UdpIpBoundary.receiveAddressless reply).toOption
          UdpIpBoundary.addresslessReply udp d) = some ackPayload := by decide +kernel
    change ((do
      let d ← (UdpIpBoundary.receiveAddressless reply).toOption
      UdpIpBoundary.addresslessReply udp d) >>= (client exampleClient).receive) = _
    rw [delivered]
    exact client_receives_ack

end Bootstrap

#print axioms server_broadcast_profile
#print axioms serverReceived_profile
#print axioms clientReceiveAddressless_sound
#print axioms publish_withdrawn
#print axioms Bootstrap.request_handoff
#print axioms Bootstrap.request_sendable
#print axioms Bootstrap.request_transmitted
#print axioms Bootstrap.reply_delivered
#print axioms Bootstrap.reply_handoff

end DhcpUdpAgreement
