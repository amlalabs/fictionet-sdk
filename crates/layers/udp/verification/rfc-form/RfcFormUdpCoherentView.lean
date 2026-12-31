import RfcFormUdp

/-! # A named view of `Facts.Coherent`

`Facts.Coherent` (`RfcFormUdp`) is one chain: seven facts about the
configuration, the last a chain of ten facts about the send facts of every
port list, bootstrap list and send request. `CoherentView` and `SendCoherent`
name each fact, in the definition's order, and `coherent_iff` says they are
the chain, from the chains of fields `mk_iff` states for them, so no proof
reads the chain by position; `Facts.Coherent` itself is unchanged. -/

set_option autoImplicit false

namespace Udp.Host

/-- What `Facts.Coherent` says of the send facts `facts.sendFacts ports boots req`. -/
@[mk_iff sendCoherent_fields]
structure SendCoherent (facts : Facts) (ports boots : List ReceivePort) (req : SendRequest) :
    Prop where
  /-- The send facts use the host's addresses. -/
  host_addresses : (facts.sendFacts ports boots req).hostAddresses = facts.hostAddresses
  /-- They use the configured tunnel ports. -/
  tunnel_ports : (facts.sendFacts ports boots req).tunnelPorts = facts.sendTunnelPorts
  /-- They use the host-level local fragmentation. -/
  local_fragmentation :
    (facts.sendFacts ports boots req).localFragmentation = facts.localFragmentation
  /-- The buffers are the sockets' (`Run.sockets`), not theirs. -/
  send_buffer : (facts.sendFacts ports boots req).sendBuffer = none
  /-- They use the configured IP options limit. -/
  max_options : (facts.sendFacts ports boots req).maxOptions = facts.maxSendOptions
  /-- A send from port 0 or a bound port owns its source port. -/
  owns_source_port : (req.srcPort = 0 ∨ ∃ p ∈ ports, p.port = req.srcPort) →
    (facts.sendFacts ports boots req).ownsSourcePort = true
  /-- The bootstrap permission is read from the ports holding it. -/
  bootstrap : (facts.sendFacts ports boots req).bootstrap = boots.any (fun p => p.port == req.srcPort)
  /-- No active Routing header when the send has no IP options. -/
  no_route : req.options = [] →
    (facts.sendFacts ports boots req).route = [] ∨ (facts.sendFacts ports boots req).routeSegmentsLeft = 0
  /-- The chosen source is IP's `GET_SRCADDR`. -/
  chosen_source : (facts.sendFacts ports boots req).chosenSource =
    facts.host.services.getSrcAddr req.destination (req.tos.getD 0)
  /-- `MMS_S` is IP's `GET_MAXSIZES` for the resolved source. -/
  mms_s : ∀ src, sendSource (facts.sendFacts ports boots req) req = some src →
    (facts.sendFacts ports boots req).mmsS =
      (facts.host.services.getMaxSizes src req.destination (req.tos.getD 0)).2

/-- `Facts.Coherent`, by name. -/
@[mk_iff coherentView_fields]
structure CoherentView (facts : Facts) : Prop where
  /-- One set of host addresses. -/
  host_addresses : facts.host.addresses = facts.hostAddresses
  /-- Each queue holds at least the RFC minimum, or the socket has no memory; none is bound yet. -/
  sockets : ∀ s ∈ facts.sockets, HoldsLeast s.octets ∧ s.port = none
  /-- Every host address is unicast and nonzero. -/
  unicast : ∀ a ∈ facts.hostAddresses, a.groupAddress = false ∧ a.zero = false
  /-- `GET_SRCADDR` answers one of the host's addresses. -/
  source_sound : facts.host.SourceSound
  /-- The ephemeral-port configuration is permitted. -/
  ephemeral : facts.ephemeral.Permitted
  /-- Every environment draw is valid. -/
  draw_valid : ∀ k ports req, (facts.ephemeralDraw k ports req).Valid facts.ephemeral
  /-- The send facts of every send. -/
  send : ∀ ports boots req, SendCoherent facts ports boots req

theorem coherent_iff (facts : Facts) : facts.Coherent ↔ CoherentView facts := by
  simp only [coherentView_fields, sendCoherent_fields]
  exact Iff.rfl

end Udp.Host
