import RfcFormUdp

/-! # A named view of `Facts.Coherent`

`Facts.Coherent` (`RfcFormUdp`) is one chain: eight facts about the
configuration, the last a chain of ten facts about the send facts of every
port list, bootstrap list and send request. `CoherentView` and `SendCoherent`
name each fact, in the definition's order, and `coherent_iff` says they are
the chain. `coherent_iff` is the only place the chain is read by position;
`Facts.Coherent` itself is unchanged. -/

set_option autoImplicit false

namespace Udp.Host

/-- What `Facts.Coherent` says of the send facts `facts.sendFacts ports boots req`. -/
structure SendCoherent (facts : Facts) (ports boots : List ReceivePort) (req : SendRequest) :
    Prop where
  /-- The send facts use the host's addresses. -/
  host_addresses : (facts.sendFacts ports boots req).hostAddresses = facts.hostAddresses
  /-- They use the configured tunnel ports. -/
  tunnel_ports : (facts.sendFacts ports boots req).tunnelPorts = facts.sendTunnelPorts
  /-- They use the host-level local fragmentation. -/
  local_fragmentation :
    (facts.sendFacts ports boots req).localFragmentation = facts.localFragmentation
  /-- They use the configured send buffer. -/
  send_buffer : (facts.sendFacts ports boots req).sendBuffer = facts.sendBuffer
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
structure CoherentView (facts : Facts) : Prop where
  /-- One set of host addresses. -/
  host_addresses : facts.host.addresses = facts.hostAddresses
  /-- A configured receive buffer holds at least the RFC minimum. -/
  receive_buffer : ∀ cap, facts.settings.receiveBuffer = some cap → minReceiveBuffer false ≤ cap
  /-- A configured send buffer holds at least the RFC minimum. -/
  send_buffer : ∀ cap, facts.sendBuffer = some cap → minReceiveBuffer false ≤ cap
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
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ports boots req => ?_⟩
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := h8 ports boots req
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  · intro h
    refine ⟨h.host_addresses, h.receive_buffer, h.send_buffer, h.unicast, h.source_sound,
      h.ephemeral, h.draw_valid, fun ports boots req => ?_⟩
    have s := h.send ports boots req
    exact ⟨s.host_addresses, s.tunnel_ports, s.local_fragmentation, s.send_buffer, s.max_options,
      s.owns_source_port, s.bootstrap, s.no_route, s.chosen_source, s.mms_s⟩

end Udp.Host
