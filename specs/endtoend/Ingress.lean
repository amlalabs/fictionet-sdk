import EndToEndStatement

namespace EndToEnd.Ingress

open DnsEngine.Satisfiable
open Aeneas Aeneas.Std
open UdpClosed

set_option maxRecDepth 8192

inductive Sample where
  | query
  | malformed

def wire : Sample → Bytes
  | .query => queryPacket
  | .malformed => badPacket

def body : Sample → Bytes
  | .query => wwwQueryBytes
  | .malformed => badBytes

def input : Sample → DnsEngine.Input
  | .query => .message serverRoute wwwQuery 24
  | .malformed => .malformed serverRoute badFailure

def delivery (k : Sample) : StackBoundary.IpDelivery :=
  IpSpec.delivery4 (IpSpec.header4 (wire k)) (IpSpec.payload4 (wire k))
    (IpSpec.datagram4 (wire k)) (IpSpec.mayReport4 ipConfig (IpSpec.datagram4 (wire k)) .unicast)
    (some listener.addr)

theorem ip_initial : IpSpec.Initial ipConfig IpSpec.RfcExamples.start := by
  refine ⟨{ IpSpec.RfcExamples.config_valid with local4 := ?_ }, by decide⟩
  intro a ha
  have eq : a = listener.addr := by simpa [ipConfig] using ha
  subst a
  decide

theorem ip_receive (s : IpSpec.Machine) (controls : s.controls = []) (errors : s.errors = [])
    (k : Sample) : IpSpec.Transition ipConfig s (.packet4 (wire k) .unicast)
      (s.deliver (delivery k)) := by
  cases k <;>
    apply IpSpec.Transition.packet4 _ _ _ _ _ <;>
    first
    | apply IpSpec.Receive4.whole _ s _ _ _
      · unfold IpSpec.WellFormed4 FictionetSpec.Ip.ChecksumVerifies
        decide +kernel
      · unfold IpSpec.Addressed4
        decide +kernel
      · unfold IpSpec.Clean4
        decide +kernel
      · decide +kernel
      · exact Or.inl rfl
      · apply IpSpec.Dispatch4.upper _ (some listener.addr)
        · decide +kernel
        · decide +kernel
        · unfold IpSpec.SpecDest
          rfl
    | exact IpSpec.IcmpDrain.done _ controls errors

theorem ip_received (k : Sample) :
    IpSpec.Transition ipConfig IpSpec.RfcExamples.start (.packet4 (wire k) .unicast)
      (IpSpec.RfcExamples.start.deliver (delivery k)) :=
  ip_receive _ rfl rfl k

def datagram (k : Sample) : UdpSpec.Datagram :=
  ⟨agentAddress, serverAddress, serverAddress, (IpSpec.payload4 (wire k)).map UdpIpBoundary.octet,
    [], 0, true, false⟩

theorem ip_to_udp (k : Sample) :
    UdpIpBoundary.receive ipConfig (delivery k) = .ok (datagram k, delivery k) := by
  cases k <;> rfl

def receipt (k : Sample) : UdpSpec.Received :=
  ⟨agentAddress, 50000, serverAddress, serverAddress, 53, DnsLayers.octets (body k), [], 0, false⟩

theorem udp_to_dns (k : Sample) :
    DnsLayers.fromUdp modelConfig modelHost (.datagram (receipt k)) = some (input k) := by
  cases k with
  | query => exact congrArg some (deliver_query model_obligations)
  | malformed => exact congrArg some (deliver_bad model_obligations)

abbrev Runtime := fictionet_engine_udp.Udp UdpClosed.Host Buf 1#usize 65#usize

def initial := udpConfig.start [serverAddress] services
def listen : UdpSpec.Action := .userStep (some (.bind (some serverAddress) 53))
def boundAnswer : UdpSpec.Observation := .answer (some (.bound (some serverAddress) 53 (.ok socket)))
def ready := (UdpSpec.answerOutput (UdpSpec.bind initial (some serverAddress) 53 (.ok socket))).2
def incoming (k : Sample) : UdpSpec.Action := .ipStep (some (.datagram (datagram k)))

/-- UDP queues each sample for the binding and releases it: every datagram
leaves one verdict for IP (unit U1), here a release, not a refusal. -/
theorem received_released (k : Sample) :
    UdpSpec.receive ready (datagram k) =
      UdpSpec.release (UdpSpec.enqueue ready socket (.datagram (receipt k))) := by
  cases k <;> rfl

/-- The release goes to IP first; the datagram stays queued. -/
theorem release_first (k : Sample) :
    UdpSpec.ipOutput (UdpSpec.receive ready (datagram k)) =
      (some .release, UdpSpec.enqueue ready socket (.datagram (receipt k))) := by
  rw [received_released]
  rfl

/-- What UDP holds once the datagram's release has gone to IP and the
datagram has been read. -/
def readState (k : Sample) :=
  (UdpSpec.userOutput (UdpSpec.ipOutput (UdpSpec.receive ready (datagram k))).2 socket).2

/-- With one datagram received, released and read, the binding's queue is
empty again and no verdict waits. -/
theorem readState_ready (k : Sample) : readState k = ready := by
  unfold readState
  rw [release_first]
  have inbox : (UdpSpec.userOutput (UdpSpec.enqueue ready socket (.datagram (receipt k))) socket).2.inbox =
      ready.inbox := by
    funext b
    have empty (x : UdpSpec.Binding) : ready.inbox x = [] := rfl
    by_cases h : b = socket <;> simp [UdpSpec.userOutput, UdpSpec.enqueue, h, empty]
  exact congrArg (fun f => { ready with inbox := f }) inbox

/-- One nonempty call to the translated Rust API, with its returned observation. -/
theorem call_returns {s : Runtime} {a : UdpSpec.State} (g : Good s a) (act : UdpSpec.Action)
    (size : act.Carries Usize.max) (nonempty : act ≠ .ipStep none) :
    ∃ s' o a', UdpMachine.run1 bytesOf ipI asRef s (callOf act) = .ok (s', [o]) ∧
      UdpSpec.Transition a act o a' ∧ Good s' a' := by
  have lawful : (callOf act).Lawful ipI := by
    cases act with
    | setHost v => exact ip_law ⟨v.addresses, v.services⟩ size
    | _ => trivial
  obtain ⟨s', os, a', called, -, -, -, steps⟩ :=
    UdpMachine.run1_refines bytesOf ipI asRef asRef_law s a g.rel g.law (callOf act) lawful
  rw [actionsOf_callOf act size nonempty] at steps
  cases steps with
  | @cons _ _ _ _ o _ _ _ rest =>
    cases rest
    have stepped : UdpClosed.step s act = (o, s') := by simp [UdpClosed.step, called]
    obtain ⟨a'', t', good⟩ := step_good g act size
    rw [stepped] at t' good
    exact ⟨_, _, _, called, t', good⟩

theorem rust_start :
    ∃ s : Runtime, UdpClosed.start udpConfig [serverAddress] services = some s ∧ Good s initial := by
  have bound := UdpClosed.ipOctets_le
  change 65535 ≤ Usize.max at bound
  apply start_good
  · exact Nat.zero_lt_succ _
  · refine ⟨by decide, by decide, ?_⟩
    change 512 ≤ Usize.max
    omega
  · intro l r t
    change 1480 ≤ Usize.max ∧ 1480 ≤ Usize.max
    omega

private theorem listen_unique {o a} (t : UdpSpec.Transition initial listen o a) :
    o = .stepped true ∧ a = UdpSpec.bind initial (some serverAddress) 53 (.ok socket) := by
  cases t with
  | userFull _ busy => cases busy
  | userBind _ _ result _ allowed =>
    have chosen : result = .ok socket := allowed
    subst result
    exact ⟨rfl, rfl⟩

theorem rust_listen (s : Runtime) (g : Good s initial) :
    ∃ bound : Runtime, UdpMachine.run bytesOf ipI asRef s ([listen, .drainAnswer].map callOf) =
      .ok (bound, [.stepped true, boundAnswer]) ∧ Good bound ready := by
  obtain ⟨s1, o, a, c1, t1, g1⟩ := call_returns g listen trivial (by intro h; cases h)
  obtain ⟨rfl, rfl⟩ := listen_unique t1
  obtain ⟨s2, o2, a2, c2, t2, g2⟩ := call_returns g1 .drainAnswer trivial (by intro h; cases h)
  cases t2
  exact ⟨_, by simp [UdpMachine.run, c1, c2]; rfl, g2⟩


theorem rust_receive (s : Runtime) (g : Good s ready) (k : Sample) :
    ∃ after : Runtime, UdpMachine.run bytesOf ipI asRef s
      ([incoming k, .drainIp, .drainUser socket].map callOf) =
      .ok (after, [.stepped true, .ip (some .release),
        .delivery socket (some (.datagram (receipt k)))]) ∧
      Good after (readState k) := by
  have size : (incoming k).Carries Usize.max :=
    carries_mono ipOctets_le _ (by cases k <;> constructor <;> decide +kernel)
  obtain ⟨s1, o, a, c1, t1, g1⟩ := call_returns g (incoming k) size (by intro h; cases h)
  cases t1 with
  | ipFull _ busy => cases busy
  | ipInput _ room =>
    obtain ⟨s2, o2, a2, c2, t2, g2⟩ := call_returns g1 .drainIp trivial (by intro h; cases h)
    cases t2
    obtain ⟨s3, o3, a3, c3, t3, g3⟩ :=
      call_returns g2 (.drainUser socket) trivial (by intro h; cases h)
    cases t3
    have read : (UdpSpec.userOutput (UdpSpec.enqueue ready socket (.datagram (receipt k)))
        socket).1 = some (.datagram (receipt k)) := by
      cases k <;> decide +kernel
    exact ⟨_, by simp [UdpMachine.run, c1, c2, c3, UdpSpec.ipInput, release_first, read], g3⟩

open DnsEngine DnsEngine.Interface

def configured : DnsEngine.State := { zones := [zone] }

theorem dns_admits (k : Sample) : InputBelow modelConfig configured (input k) := by
  have reachable : Reachable modelConfig configured :=
    .step .start (i := .replaceZones [zone]) zone_provisioned (.replaceZones _ _ zones_valid)
  exact (DnsLayers.dns_accepts_datagram modelConfig_admitted model_obligations.deliver
    reachable (by decide) (udp_to_dns k)).1

/-- The model server receives each sample after the same zone installation. -/
def dnsInputs (k : Sample) : List Input :=
  [.replaceZones [zone], input k] ++ (match k with | .query => [.tick 0] | .malformed => []) ++ [.drain]

def dnsResults : Sample → List (Option Output)
  | .query => [none, none, none, some serverResponse]
  | .malformed => [none, none, some formErrOut]

theorem dns_run (k : Sample) :
    (modelEngine.run (modelEngine.start modelConfig) (dnsInputs k)).1 = dnsResults k := by
  cases k with
  | query => exact serverRun model_obligations
  | malformed =>
    have h := model_obligations
    have hc := modelConfig_admitted
    obtain ⟨o1, _, rfl, a1⟩ := (At.start h hc).next h hc (i := .replaceZones [zone])
      zone_provisioned (fun _ _ ht => replaceZones_inv zones_valid ht)
    have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
    obtain ⟨o2, _, rfl, a2⟩ := a1.next h hc (i := input .malformed) (dns_admits .malformed)
      (fun _ _ ht => malformed_inv (by decide) rfl rfl rfl rfl
        (fun x hx => serverRoute_udp hl hx) ht)
    obtain ⟨o3, _, _, _⟩ := a2.next h hc (i := .drain) trivial
      (fun _ _ ht => drain_inv rfl ht)
    change (modelEngine.run _ [.replaceZones [zone], input .malformed, .drain]).1 =
      [none, none, some formErrOut]
    simp only [run_cons, run_nil, o1, o2, o3]
    rfl

/-- From both initial machines, IPv4 hands its delivery to UDP, the translated
UDP listener returns the datagram and gives IP its release, and the DNS reader
consumes its payload. -/
theorem from_wire (k : Sample) :
    IpSpec.Initial ipConfig IpSpec.RfcExamples.start ∧
    IpSpec.Transition ipConfig IpSpec.RfcExamples.start (.packet4 (wire k) .unicast)
      (IpSpec.RfcExamples.start.deliver (delivery k)) ∧
    UdpIpBoundary.receive ipConfig (delivery k) = .ok (datagram k, delivery k) ∧
    ∃ s bound after : Runtime,
      UdpClosed.start udpConfig [serverAddress] services = some s ∧
      UdpMachine.run bytesOf ipI asRef s ([listen, .drainAnswer].map callOf) =
        .ok (bound, [.stepped true, boundAnswer]) ∧
      UdpMachine.run bytesOf ipI asRef bound
          ([incoming k, .drainIp, .drainUser socket].map callOf) =
        .ok (after, [.stepped true, .ip (some .release),
          .delivery socket (some (.datagram (receipt k)))]) ∧
      Good after ready ∧
      DnsLayers.fromUdp modelConfig modelHost (.datagram (receipt k)) = some (input k) ∧
      InputBelow modelConfig configured (input k) ∧
      (modelEngine.run (modelEngine.start modelConfig) (dnsInputs k)).1 = dnsResults k := by
  obtain ⟨s, hs, gs⟩ := rust_start
  obtain ⟨bound, hb, gb⟩ := rust_listen s gs
  obtain ⟨after, hr, ga⟩ := rust_receive bound gb k
  rw [readState_ready] at ga
  exact ⟨ip_initial, ip_received k, ip_to_udp k, s, bound, after, hs, hb, hr, ga,
    udp_to_dns k, dns_admits k, dns_run k⟩

#print axioms from_wire

open FictionetSpec.Ip (v4Ihl v4Protocol v4MF v4FragmentOffset v4TotalLength byteAt)

/-- Unfragmented, option-free IPv4 input to this listener. The address,
protocol and validity checks refer to the received wire bytes. -/
structure ListenerPacket (p : Bytes) : Prop where
  valid : IpSpec.WellFormed4 p
  addressed : IpSpec.Addressed4 ipConfig p .unicast
  ihl : v4Ihl p = 5
  whole : v4MF p = false ∧ v4FragmentOffset p = 0
  protocol : v4Protocol (IpSpec.header4 p) = 17
  destination : IpSpec.destination4 (IpSpec.header4 p) = listener.addr

def localDelivery (p : Bytes) :=
  IpSpec.delivery4 (IpSpec.header4 p) (IpSpec.payload4 p) (IpSpec.datagram4 p)
    (IpSpec.mayReport4 ipConfig (IpSpec.datagram4 p) .unicast) (some listener.addr)

private theorem header_length {p} (h : ListenerPacket p) : (IpSpec.header4 p).length = 20 := by
  have n := h.valid.1
  simp [IpSpec.header4, h.ihl, Nat.min_eq_left n]

theorem dispatch_listener {p} (h : ListenerPacket p) (s : IpSpec.Machine)
    (controls : s.controls = []) (errors : s.errors = []) :
    IpSpec.Transition ipConfig s (.packet4 p .unicast) (s.deliver (localDelivery p)) := by
  have len := header_length h
  have opts : (IpSpec.header4 p).drop 20 = [] := List.drop_eq_nil_of_le (by omega)
  have clean : IpSpec.Clean4 p := by
    unfold IpSpec.Clean4 IpSpec.optionsFault4 IpSpec.routeOpen4
    rw [opts, h.ihl]
    decide +kernel
  apply IpSpec.Transition.packet4 s (s.deliver (localDelivery p)) _ _ _
  · apply IpSpec.Receive4.whole _ s _ _ _ h.valid h.addressed clean h.whole (Or.inl rfl)
    have stamped : IpSpec.stampHeader4 s.now (some listener.addr) (IpSpec.header4 p) =
        IpSpec.header4 p := by
      simp [IpSpec.stampHeader4, len, IpSpec.stampArea, List.take_of_length_le (show
        (IpSpec.header4 p).length ≤ 20 by omega)]
    have dispatched := IpSpec.Dispatch4.upper (cfg := ipConfig) (h := IpSpec.header4 p)
      (payload := IpSpec.payload4 p) (fragmented := false) (invoking := IpSpec.datagram4 p)
      (reportable := IpSpec.mayReport4 ipConfig (IpSpec.datagram4 p) .unicast) s (some listener.addr)
      (by rw [h.protocol]; decide) (by rw [h.protocol]; rfl) (by rw [h.destination]; rfl)
    simpa only [stamped, localDelivery] using dispatched
  · exact IpSpec.IcmpDrain.done _ controls errors

private theorem total_fits (p : Bytes) : v4TotalLength p ≤ UdpSpec.ipOctets := by
  have oct (i : Nat) : byteAt p i < 256 := by
    unfold byteAt
    cases p[i]? with
    | none => decide
    | some b => exact b.toNat_lt
  simp only [v4TotalLength, IpSpec.Interface.be16_eq, UdpSpec.ipOctets, Nat.reduceAdd]
  have := oct 2
  have := oct 3
  omega

/-- The adapter succeeds for every such packet, including hostile UDP bytes.
The wire length supplies both slice bounds and IP supplies the specific address. -/
theorem listener_handoff {p} (h : ListenerPacket p) :
    ∃ d, UdpIpBoundary.receive ipConfig (localDelivery p) = .ok (d, localDelivery p) ∧
      UdpSpec.FromIp [serverAddress] d ∧
      (UdpSpec.Action.ipStep (some (.datagram d))).Carries UdpSpec.ipOctets := by
  have len := header_length h
  have width : ((IpSpec.source4 (IpSpec.header4 p)).map UdpIpBoundary.octet).length = 4 := by
    simp [IpSpec.source4, FictionetSpec.Ip.slice, len]
  let source : UdpSpec.Address := .v4 _ width
  have sourceOk : UdpIpBoundary.address false (IpSpec.source4 (IpSpec.header4 p)) = .ok source := by
    simp [UdpIpBoundary.address, width, source]
  have serverOk : UdpIpBoundary.address false listener.addr = .ok serverAddress := rfl
  have opts : (IpSpec.header4 p).drop 20 = [] := List.drop_eq_nil_of_le (by omega)
  let d : UdpSpec.Datagram := ⟨source, serverAddress, serverAddress,
    (IpSpec.payload4 p).map UdpIpBoundary.octet, [],
    ⟨byteAt (IpSpec.header4 p) 1 % 256, Nat.mod_lt _ (by decide)⟩,
    IpSpec.mayReport4 ipConfig (IpSpec.datagram4 p) .unicast, false⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · simp only [UdpIpBoundary.receive, localDelivery, IpSpec.delivery4, h.protocol, h.destination,
      sourceOk, serverOk, opts, List.map_nil, ne_eq, not_true_eq_false, ite_false, Bool.not_false,
      Bool.true_and, Bool.false_eq_true]
    rfl
  · exact (rfl : d.specificDestination = d.destination)
  · constructor
    · change ((IpSpec.payload4 p).map UdpIpBoundary.octet).length ≤ UdpSpec.ipOctets
      have total := total_fits p
      simp only [List.length_map, IpSpec.payload4, FictionetSpec.Ip.slice, List.length_take]
      omega
    · exact Nat.zero_le _

/-- Before polling the socket the evaluator checks DNS receive credit. -/
def readCalls (dns : State) : List (UdpMachine.Call UdpClosed.Host Buf) :=
  if ServerRoom modelConfig dns then [callOf (.drainUser socket)] else []

theorem held_when_full (s : Runtime) (dns : State) (full : ¬ ServerRoom modelConfig dns) :
    readCalls dns = [] ∧ UdpMachine.run bytesOf ipI asRef s (readCalls dns) = .ok (s, []) := by
  simp [readCalls, full, UdpMachine.run]

theorem guarded_read (s : Runtime) {a : UdpSpec.State} (g : Good s a) {dns : State}
    (reachable : Reachable modelConfig dns) (room : ServerRoom modelConfig dns) :
    ∃ after : Runtime, UdpMachine.run bytesOf ipI asRef s (readCalls dns) =
        .ok (after, [.delivery socket (UdpSpec.userOutput a socket).1]) ∧
      Good after (UdpSpec.userOutput a socket).2 ∧
      ∀ d i, (UdpSpec.userOutput a socket).1 = some d →
        DnsLayers.fromUdp modelConfig modelHost d = some i →
        InputBelow modelConfig dns i ∧ ∃ o t, Transition modelConfig dns i o t := by
  obtain ⟨t, o, a', called, step, good⟩ :=
    call_returns g (.drainUser socket) trivial (by intro h; cases h)
  cases step
  refine ⟨_, by simp [readCalls, room, UdpMachine.run, called], good, ?_⟩
  intro d i _ converted
  exact DnsLayers.dns_accepts_datagram modelConfig_admitted model_obligations.deliver
    reachable room converted

/-- The caller needs only a reachable DNS server. The driver makes the credit
decision before each socket pull, preserving the UDP state on a blocked read. -/
theorem poll_listener (s : Runtime) {a : UdpSpec.State} (g : Good s a) {dns : State}
    (reachable : Reachable modelConfig dns) :
    (readCalls dns = [] ∧ UdpMachine.run bytesOf ipI asRef s (readCalls dns) = .ok (s, [])) ∨
    (∃ after : Runtime, UdpMachine.run bytesOf ipI asRef s (readCalls dns) =
      .ok (after, [.delivery socket (UdpSpec.userOutput a socket).1]) ∧
      Good after (UdpSpec.userOutput a socket).2 ∧
      ∀ d i, (UdpSpec.userOutput a socket).1 = some d →
        DnsLayers.fromUdp modelConfig modelHost d = some i →
        InputBelow modelConfig dns i ∧ ∃ o t, Transition modelConfig dns i o t) := by
  by_cases room : ServerRoom modelConfig dns
  · exact Or.inr (guarded_read s g reachable room)
  · exact Or.inl (held_when_full s dns room)

/-- Every packet in the profile reaches the actual UDP input call with the
same IP context. UDP takes it when no verdict waits for IP (`ipRoom`, unit
U1), and then holds the state resulting from its own validation; while a
verdict waits it takes nothing and its state stays as it was. -/
theorem listener_receive {p} (h : ListenerPacket p) (s : Runtime) {a : UdpSpec.State} (g : Good s a) :
    ∃ d after, UdpIpBoundary.receive ipConfig (localDelivery p) = .ok (d, localDelivery p) ∧
      UdpSpec.FromIp [serverAddress] d ∧
      UdpMachine.run1 bytesOf ipI asRef s (callOf (.ipStep (some (.datagram d)))) =
        .ok (after, [.stepped (UdpSpec.ipRoom a)]) ∧
      Good after (if UdpSpec.ipRoom a then UdpSpec.receive a d else a) := by
  obtain ⟨d, converted, fromIp, size⟩ := listener_handoff h
  obtain ⟨after, o, a', called, step, good⟩ :=
    call_returns g (.ipStep (some (.datagram d))) (carries_mono ipOctets_le _ size)
      (by intro eq; cases eq)
  cases step with
  | ipFull _ busy =>
    rw [busy]
    exact ⟨d, after, converted, fromIp, called, good⟩
  | ipInput _ room =>
    rw [room]
    exact ⟨d, after, converted, fromIp, called, good⟩

#print axioms listener_receive
#print axioms poll_listener

end EndToEnd.Ingress
