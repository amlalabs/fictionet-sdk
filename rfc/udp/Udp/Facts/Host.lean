import Udp.Facts.Host.Satisfiable

section

namespace Udp.Host

open Udp

variable {Message : Type}

/-! ## Doing nothing does not meet the rules -/

/-- An acceptable datagram that a receive port takes is delivered, with its
options, to a receive port that takes it, or lost at a receive port that takes
it and holds data the application has not received: no other outcome is
allowed. -/
theorem arrival_outcome {st : State} {s : ReceiveSettings} {a : Arrival}
    {r : ArrivalResult} {ctx : RecvCtx} {d : Delivered} (hr : ArrivalAllowed st s a r)
    (hc : a.ctx s = some ctx) (ha : AcceptAllowed ctx a.bytes d)
    (hp : ∃ p ∈ st.ports, p.Receives d) :
    (∃ p o t, r = .deliver p d o t ∧ p ∈ st.ports ∧ p.Receives d ∧ o = a.options) ∨
      (∃ p, r = .lost p d ∧ p ∈ st.ports ∧ p.Receives d ∧
        (st.Waiting p ∨ s.ExceedsBuffer p a d)) := by
  obtain ⟨ctx', hc', hr⟩ := hr
  rw [hc] at hc'
  cases hc'
  cases r with
  | deliver p d' o t =>
    obtain ⟨hd, hm, hrc, ho, _⟩ := hr
    have := accept_unique ha hd
    subst this
    exact Or.inl ⟨p, o, t, rfl, hm, hrc, ho⟩
  | lost p d' =>
    obtain ⟨hd, hm, hrc, hw⟩ := hr
    have := accept_unique ha hd
    subst this
    exact Or.inr ⟨p, rfl, hm, hrc, hw⟩
  | reject e _ _ => exact absurd hr.1 (accept_not_reject ha e)
  | unclaimed _ =>
    obtain ⟨⟨d', hd, hn⟩, _⟩ := hr
    have := accept_unique ha hd
    subst this
    obtain ⟨p, hm, hrc⟩ := hp
    exact absurd hrc (hn p hm)

/-- With nothing held at the receive ports that take it and the datagram
fitting any configured receive buffer, an acceptable datagram that a receive
port takes is delivered: no other outcome is allowed. -/
theorem arrival_delivers {st : State} {s : ReceiveSettings} {a : Arrival}
    {r : ArrivalResult} {ctx : RecvCtx} {d : Delivered} (hr : ArrivalAllowed st s a r)
    (hc : a.ctx s = some ctx) (ha : AcceptAllowed ctx a.bytes d)
    (hp : ∃ p ∈ st.ports, p.Receives d) (hw : ∀ q ∈ st.ports, q.Receives d → ¬ st.Waiting q)
    (hfit : ∀ q ∈ st.ports, q.Receives d → ¬ s.ExceedsBuffer q a d := by simp [ReceiveSettings.ExceedsBuffer]) :
    ∃ p o t, r = .deliver p d o t ∧ p ∈ st.ports ∧ p.Receives d ∧ o = a.options := by
  rcases arrival_outcome hr hc ha hp with h | ⟨p, _, hm, hrc, hwait | hex⟩
  · exact h
  · exact absurd hwait (hw p hm hrc)
  · exact absurd hex (hfit p hm hrc)

/-- A receive operation on a port that holds a datagram returns one held for
that port: no other outcome is allowed. -/
theorem receive_returns {st st' : State} {p : ReceivePort} {r : Option Held}
    (hs : Step st (.receive p : Event Message) (.received r) st') (hw : st.Waiting p) :
    ∃ h, r = some h ∧ h ∈ st.held ∧ h.port = p := by
  obtain ⟨held', hr, _⟩ := hs
  cases r with
  | some h =>
    obtain ⟨pre, post, hl, hp, _⟩ := hr
    exact ⟨h, rfl, by rw [hl]; simp, hp⟩
  | none =>
    obtain ⟨h, hm, hp⟩ := hw
    exact absurd hp (hr.1 h hm)

/-- An ICMP error that is not Source Quench, about a datagram a receive port
sent, and that passes RFC 6936's check, goes up whole to a receive port that
sent the datagram: no other outcome is allowed. -/
theorem icmp_passes_up {ports : List ReceivePort} {h : List Address} {tp : TunnelPorts}
    {e : IcmpError Message} {r : IcmpResult Message} (hr : IcmpAllowed ports h tp e r)
    (hq : sourceQuench e.isV4 e.type = false)
    (hs : ∃ p ∈ ports, p.Sent h e) (hok : IcmpActOk ports h tp e) :
    ∃ p, r = .passedUp p e ∧ p ∈ ports ∧ p.Sent h e := by
  cases r with
  | passedUp p e' => obtain ⟨rfl, _, hm, hsent, _⟩ := hr; exact ⟨p, rfl, hm, hsent⟩
  | discarded _ =>
    rcases hr with h1 | h2 | h3
    · rw [hq] at h1; cases h1
    · obtain ⟨p, hm, hsent⟩ := hs; exact absurd hsent (h2 p hm)
    · exact absurd hok h3

/-- A send with no reason to refuse it is sent. -/
theorem send_sends {f : SendFacts} {req : SendRequest} {r : SendOutcome}
    (hr : SendAllowed f req r) (hn : ∀ x, ¬ RefusalAllowed f req x) :
    ∃ o rep, r = .sent o rep := by
  cases r with
  | sent o rep => exact ⟨o, rep, rfl⟩
  | refused x => exact absurd hr (hn x)

/-- A bind with no reason to refuse it creates the receive port asked for. -/
theorem bind_binds {h : List Address} {ports : List ReceivePort} {f : Ephemeral.Facts}
    {d : Ephemeral.Draw} {req : BindRequest} {r : BindOutcome}
    (hr : BindAllowed h ports f d req none r)
    (hn : ∀ x, ¬ BindRefusalAllowed h ports f d req none x) : r = .bound req.receivePort := by
  cases r with
  | bound p =>
    rcases hr.2.2.2 with hr' | ⟨hz, _⟩
    · rw [hr'.1]
    · exact absurd (Or.inl hz) (hn .portZero)
  | refused x => exact absurd hr (hn x)

/-- The IP/transport calls answer with IP's answer, and advice goes on as
given. -/
theorem query_answers (host : HostView) (q : Query) (r : Reply) :
    QueryAllowed host q r ↔ r = queryModel host q := by
  cases q <;> cases r <;> simp [QueryAllowed, queryModel]

/-- The host that does nothing: it delivers no datagram, returns none to a
receive operation, passes up no ICMP error, sends nothing, creates no receive
port, closes none, and answers no call with IP's answer. -/
def idle (st : State) : Event Message → Result Message × State
  | .arrival _ _ => (.arrival (.unclaimed false), st)
  | .acquiredArrival _ _ => (.arrival (.unclaimed false), st)
  | .icmp _ _ _ => (.icmp (.discarded false), st)
  | .send _ _ => (.send (.refused .doesNotFit), st)
  | .query _ _ => (.reply (.srcAddr none), st)
  | .bind _ _ _ _ _ => (.bind (.refused .inUse), st)
  | .close _ => (.closed, st)
  | .receive _ _ => (.received none, st)
  | .probeDue _ => (.probe .declined, st)
  | .sendError r => (.sendError (.passedUp r), st)
  | .permitBootstrap _ => (.bootstrap .refused, st)
  | .endBootstrap _ => (.bootstrap .ended, st)

/-! ### The worked events -/

/-- The host 192.0.2.1 and the peer 198.51.100.2. -/
def exHost : Address := .v4 [192, 0, 2, 1] rfl
def exPeer : Address := .v4 [198, 51, 100, 2] rfl
def exPeerAddrs : IpAddrs := .v4 [198, 51, 100, 2] [192, 0, 2, 1] rfl rfl

/-- The RFC 768 worked datagram, as a query to port 53 of the host: from
198.51.100.2 port 1234 with data "abc". Its checksum over these addresses is
0x4A37 (the pseudo-header's words are the same, in another order). -/
def exQuery : Datagram := ⟨1234, 53, [97, 98, 99]⟩

def exArrival : Arrival :=
  { source := [198, 51, 100, 2], destination := [192, 0, 2, 1],
    specificDestination := some [192, 0, 2, 1], bytes := layout exQuery 0x4A37, options := [],
    tos := 0, replyAllowed := true, directedBroadcast := false, interfaceAddresses := [],
    link := .unicast, sourceDirectedBroadcast := false, fromOutside := true,
    sourceAnycast := false }

/-- Its context: the addresses of its IP header. -/
def exCtx : RecvCtx := exArrival.ctxAt {} exPeerAddrs

theorem exArrival_ctx : exArrival.ctx {} = some exCtx := rfl

def exDelivered : Delivered := ⟨some 1234, 53, [97, 98, 99], exPeerAddrs, true, some [192, 0, 2, 1]⟩

theorem exArrival_valid : SpecificDestinationValid exCtx := by decide

theorem exArrival_facts : ∃ ctx, exArrival.ctx {} = some ctx ∧ SpecificDestinationValid ctx :=
  ⟨exCtx, exArrival_ctx, exArrival_valid⟩

theorem exArrival_accept : AcceptAllowed exCtx exArrival.bytes exDelivered :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, by decide,
    Or.inl ⟨by decide +kernel, by decide +kernel, rfl⟩, rfl, rfl, by decide +kernel, rfl, rfl,
    exArrival_valid⟩

/-- Port 53, on every local address. -/
def exPort : ReceivePort := ⟨none, 53, none⟩

theorem exPort_receives : exPort.Receives exDelivered := by decide

/-- The worked query as UDP holds it for port 53. -/
def exHeld : Held := ⟨exPort, exDelivered, [], some 0⟩

/-- An ICMP Destination Unreachable (type 3, Port Unreachable) from a router
about a datagram the host sent from port 1234 to 198.51.100.2 port 53, quoting
its whole UDP header and data. -/
def exIcmp : IcmpError Unit :=
  { control :=
      { ipv6 := false, source := [203, 0, 113, 1], destination := [192, 0, 2, 1],
        hopLimit := 64, fragmentHeader := false, header := [], specDest := none,
        bytes := [3, 3, 0, 0, 0, 0, 0, 0] },
    protocol := 17,
    -- The quoted IPv4 header of the datagram: 31 octets, protocol 17, from
    -- 192.0.2.1 to 198.51.100.2 (`exampleAddrs`), with its header checksum.
    originalHeader := [0x45, 0, 0, 31, 0, 0, 0, 0, 64, 17, 0x8E, 0x97, 192, 0, 2, 1,
      198, 51, 100, 2],
    quoted := layout exampleDatagram 0x4A37, message := () }

def exSender : ReceivePort := ⟨none, 1234, none⟩

theorem exIcmp_sent : exSender.Sent [exHost] exIcmp :=
  (ReceivePort.sentB_iff _ _ _).1 (by decide +kernel)

theorem exIcmp_ok : IcmpActOk [exSender] [exHost] noTunnelPorts exIcmp := by decide +kernel

/-- The send of the RFC 768 worked datagram from 192.0.2.1 port 1234. -/
def exFacts : SendFacts :=
  { hostAddresses := [exHost], ownsSourcePort := true, chosenSource := none, mmsS := 576 }

def exSend : SendRequest :=
  { srcPort := 1234, source := some exHost, destination := exPeer, dstPort := 53,
    data := [97, 98, 99] }

theorem exSend_no_refusal (x : SendRefusal) : ¬ RefusalAllowed exFacts exSend x :=
  refusal_needs_reason exFacts exSend exHost (by decide) rfl
    (Or.inl ⟨by decide, by decide, by decide⟩) (by decide) rfl
    ⟨rfl, fun _ h => by cases h⟩ (fun _ h => by cases h) x

/-- The same send over IPv6 with checksums off, from a port no tunnel enabled:
the rules allow no refusal, so it is sent, with its checksum computed (RFC
8200 8.1; RFC 6936 section 4, item 1). -/
def exHost6 : Address := .v6 (List.replicate 15 0 ++ [1]) rfl
def exPeer6 : Address := .v6 (List.replicate 15 0 ++ [2]) rfl

def exFacts6 : SendFacts :=
  { hostAddresses := [exHost6], ownsSourcePort := true, chosenSource := none, mmsS := 1280 }

def exSend6 : SendRequest :=
  { srcPort := 1234, source := some exHost6, destination := exPeer6, dstPort := 53,
    data := [97, 98, 99], checksumOff := true }

theorem exSend6_sent (r : SendOutcome) (hr : SendAllowed exFacts6 exSend6 r) :
    ∃ o rep, r = .sent o rep :=
  send_sends hr (refusal_needs_reason exFacts6 exSend6 exHost6 (by decide) rfl
    (Or.inl ⟨by decide, by decide, by decide⟩) (by decide) rfl
    ⟨rfl, fun _ h => by cases h⟩ (fun _ h => by cases h))

/-- A host's facts for selecting ephemeral ports: Algorithm 3 over the whole
range (RFC 6056 3.2, 3.3.3). -/
def exEphemeral : Ephemeral.Facts := { range := Ephemeral.Range.whole, algorithm := .hash }

theorem exBind_no_refusal (x : BindRefusal) :
    ¬ BindRefusalAllowed [exHost] [] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩ none x := by
  cases x with
  | portRange =>
    rintro (h | ⟨_, _, hr, _⟩)
    · have h' : 65536 ≤ 53 := h; omega
    · cases hr
  | portZero =>
    rintro (h | ⟨_, hr⟩)
    · cases h
    · cases hr
  | notLocal => rintro ⟨a, ha, _⟩; cases ha
  | familyMismatch => rintro ⟨_, _, _, ha, _⟩; cases ha
  | inUse => rintro ⟨q, hq, _⟩; cases hq
  | noEphemeralPort => rintro ⟨h, _⟩; cases h
  | tableFull => rintro ⟨_, h, _⟩; cases h

/-- Algorithm 3 over the range 1024-1025 (RFC 6056 3.3.3). -/
def exSmall : Ephemeral.Facts :=
  { range := ⟨1024, 1025, by decide, by decide, by decide⟩, algorithm := .hash }

/-- RFC 6056 3.5: a request that names no port (with a remote endpoint for
Algorithm 3), with port 1024 taken, gets port 1025. -/
theorem exBind_ephemeral :
    bindModel [exHost] [⟨none, 1024, none⟩] exSmall exSmall.witnessDraw ⟨none, 0, some (exPeer, 53)⟩ =
      .bound ⟨none, 1025, some (exPeer, 53)⟩ :=
  rfl

/-- With both ports taken, the selection ends in ERROR. -/
theorem exBind_no_ephemeral :
    bindModel [exHost] [⟨none, 1024, none⟩, ⟨none, 1025, none⟩] exSmall exSmall.witnessDraw
      ⟨none, 0, some (exPeer, 53)⟩ = .refused .noEphemeralPort :=
  rfl

/-! ### Each MUST-act rule makes the do-nothing host fail -/

/-- Every allowed outcome of the worked query to port 53, with nothing held
for port 53, delivers it. -/
theorem exArrival_must_deliver (r : ArrivalResult)
    (hr : ArrivalAllowed { ports := [exPort] } {} exArrival r) :
    ∃ o t, r = .deliver exPort exDelivered o t := by
  obtain ⟨p, o, t, rfl, hm, _, _⟩ := arrival_delivers hr exArrival_ctx exArrival_accept
    ⟨exPort, List.mem_singleton_self _, exPort_receives⟩ (fun _ _ _ ⟨_, hm, _⟩ => by cases hm)
  rw [List.mem_singleton.1 hm]
  exact ⟨o, t, rfl⟩

theorem idle_fails_arrival :
    ¬ Step { ports := [exPort] } (.arrival {} exArrival : Event Unit)
      (idle (Message := Unit) { ports := [exPort] } (.arrival {} exArrival)).1
      (idle (Message := Unit) { ports := [exPort] } (.arrival {} exArrival)).2 := by
  rintro ⟨hr, _⟩
  obtain ⟨o, t, h⟩ := exArrival_must_deliver _ hr
  cases h

theorem idle_fails_receive :
    ¬ Step { ports := [exPort], held := [exHeld] } (.receive exPort : Event Unit)
      (idle (Message := Unit) { ports := [exPort], held := [exHeld] } (.receive exPort)).1
      (idle (Message := Unit) { ports := [exPort], held := [exHeld] } (.receive exPort)).2 := by
  intro hs
  obtain ⟨h, hr, _⟩ := receive_returns hs ⟨exHeld, List.mem_singleton_self _, rfl⟩
  cases hr

theorem idle_fails_icmp :
    ¬ Step { ports := [exSender] } (.icmp [exHost] noTunnelPorts exIcmp)
      (idle (Message := Unit) { ports := [exSender] } (.icmp [exHost] noTunnelPorts exIcmp)).1
      (idle (Message := Unit) { ports := [exSender] } (.icmp [exHost] noTunnelPorts exIcmp)).2 := by
  rintro ⟨hr, _⟩
  obtain ⟨p, h, _⟩ := icmp_passes_up hr (by decide +kernel) ⟨exSender, List.mem_singleton_self _,
    exIcmp_sent⟩ exIcmp_ok
  cases h

theorem idle_fails_send :
    ¬ Step { ports := [] } (.send exFacts exSend : Event Unit)
      (idle (Message := Unit) { ports := [] } (.send exFacts exSend)).1
      (idle (Message := Unit) { ports := [] } (.send exFacts exSend)).2 := by
  rintro ⟨hr, _⟩
  obtain ⟨o, rep, h⟩ := send_sends hr exSend_no_refusal
  cases h

theorem idle_fails_bind :
    ¬ Step { ports := [] } (.bind [exHost] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩ : Event Unit)
      (idle (Message := Unit) { ports := [] } (.bind [exHost] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩)).1
      (idle (Message := Unit) { ports := [] } (.bind [exHost] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩)).2 := by
  rintro ⟨hr, _⟩
  have := bind_binds hr exBind_no_refusal
  cases this

/-- IP answers GET_SRCADDR with the host's address. -/
def exIp : HostView :=
  { addresses := [exHost],
    services := { getSrcAddr := fun _ _ => some exHost, getMaxSizes := fun _ _ _ => (576, 576) } }

theorem idle_fails_query :
    ¬ Step { ports := [] } (.query exIp (.srcAddr exPeer 0) : Event Unit)
      (idle (Message := Unit) { ports := [] } (.query exIp (.srcAddr exPeer 0))).1
      (idle (Message := Unit) { ports := [] } (.query exIp (.srcAddr exPeer 0))).2 := by
  rintro ⟨hr, _⟩
  have := (query_answers _ _ _).1 hr
  simp [queryModel, exIp] at this

/-- The do-nothing host does not meet the rules. -/
theorem idle_not_host :
    ¬ ∀ st (e : Event Unit), Event.IpFacts st e → Step st e (idle st e).1 (idle st e).2 :=
  fun h => idle_fails_arrival (h _ _ exArrival_facts)

/-- The loss RFC 8085 5 describes happens under the rules: with the worked
query still held for port 53, a second copy of it may be lost. -/
theorem lost_when_waiting :
    Step { ports := [exPort], held := [exHeld] } (.arrival {} exArrival : Event Unit)
      (.arrival (.lost exPort exDelivered)) { ports := [exPort], held := [exHeld] } :=
  ⟨⟨exCtx, exArrival_ctx, exArrival_accept, List.mem_singleton_self _, exPort_receives,
    Or.inl ⟨exHeld, List.mem_singleton_self _, rfl⟩⟩, rfl⟩

/-- A specific destination that contradicts the header is something IP must
not supply: with it, the worked datagram has no allowed outcome. -/
theorem stuck_without_specDest (st : State) (r : ArrivalResult) :
    ¬ ArrivalAllowed st {} { exArrival with specificDestination := some [192, 0, 2, 9] } r := by
  have nv : ¬ SpecificDestinationValid
      (Arrival.ctxAt { exArrival with specificDestination := some [192, 0, 2, 9] } {}
        exPeerAddrs) := by
    decide
  have na : ∀ d, ¬ AcceptAllowed
      (Arrival.ctxAt { exArrival with specificDestination := some [192, 0, 2, 9] } {} exPeerAddrs)
      exArrival.bytes d := fun d ⟨_, _, _, _, _, _, _, _, _, _, hv⟩ => nv hv
  have nr : ∀ e, ¬ RejectAllowed
      (Arrival.ctxAt { exArrival with specificDestination := some [192, 0, 2, 9] } {} exPeerAddrs)
      exArrival.bytes e := by
    intro e he
    have he' : RejectAllowed exCtx exArrival.bytes e := by
      cases e <;> exact he
    exact accept_not_reject exArrival_accept e he'
  rintro ⟨ctx, hc, hr⟩
  cases hc
  cases r with
  | deliver p d o t => exact na d hr.1
  | lost p d => exact na d hr.1
  | reject e l z => exact nr e hr.1
  | unclaimed _ => obtain ⟨⟨d, hd, _⟩, _⟩ := hr; exact na d hd

/-- RFC 6936's check can fail even when the quoted source is the host's own
address and the port is open: when zero-checksum sending is not enabled on port
1234 (`noTunnelPorts`), an ICMPv6 error quoting a zero-checksum packet (or a
truncated `< 8`-octet UDP header) cannot be acted upon. -/
def exIcmp6 : IcmpError Unit :=
  { control :=
      { ipv6 := true, source := List.replicate 15 0 ++ [9],
        destination := List.replicate 15 0 ++ [1], hopLimit := 64, fragmentHeader := false,
        header := [], specDest := none, bytes := [1, 4, 0, 0, 0, 0, 0, 0] },
    protocol := 17,
    -- The quoted IPv6 header: payload length 8, Next Header 17, from ::1 to ::2.
    originalHeader := [0x60, 0, 0, 0, 0, 8, 17, 64] ++ (List.replicate 15 0 ++ [1]) ++
      (List.replicate 15 0 ++ [2]),
    quoted := [0x04, 0xD2, 0, 53, 0, 8, 0, 0], message := () }

theorem icmp_check_needed :
    sourceQuench exIcmp6.isV4 exIcmp6.type = false ∧ exSender.Sent [exHost6] exIcmp6 ∧
      ¬ IcmpActOk [exSender] [exHost6] noTunnelPorts exIcmp6 ∧
      (∀ p e', ¬ IcmpAllowed [exSender] [exHost6] noTunnelPorts exIcmp6 (.passedUp p e')) ∧
      IcmpAllowed [exSender] [exHost6] noTunnelPorts exIcmp6 (.discarded false) := by
  have hs : exSender.Sent [exHost6] exIcmp6 := (ReceivePort.sentB_iff _ _ _).1 (by decide +kernel)
  have hn : ¬ IcmpActOk [exSender] [exHost6] noTunnelPorts exIcmp6 := by decide +kernel
  exact ⟨by decide +kernel, hs, hn, fun _ _ ⟨_, _, _, _, hok⟩ => hn hok, Or.inr (Or.inr hn)⟩

/-- A truncated 4-byte UDP quote in ICMPv6 on an ordinary (non-tunnel) port
passes `IcmpActOk` because the ports can be identified and the port never sends
zero-checksum IPv6 datagrams (RFC 4443 2.4 (a); RFC 1122 4.1.3.3). -/
theorem icmp_truncated_v6_ordinary_allowed :
    IcmpActOk [exSender] [exHost6] noTunnelPorts { exIcmp6 with quoted := [0x04, 0xD2, 0, 53] } := by
  decide +kernel

/-- A static-destination-port IPv6 zero-checksum tunnel (enabled on dstPort 53)
passes `IcmpActOk` for a legitimate ICMPv6 error quoting `(srcPort 1234, dstPort 53)`. -/
theorem icmp_static_dstport_tunnel_ok (mode : TunnelMode) :
    let tp : TunnelPorts := ⟨[⟨mode, 53, 53, by decide, by decide, by decide⟩],
      ⟨65535, by decide, by decide, by simp [List.find?]⟩⟩
    IcmpActOk [exSender] [exHost6] tp exIcmp6 := by
  intro tp
  unfold IcmpActOk
  have ho : exIcmp6.original = some (.v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl) := rfl
  have hp : exIcmp6.ports = some (1234, 53) := rfl
  rw [ho, hp]
  intro _ _ _
  refine ⟨by decide +kernel, ?_⟩
  exact ⟨exSender, List.mem_singleton_self _, (ReceivePort.sentB_iff _ _ _).1 (by decide +kernel),
    rfl, Or.inr (by simp [TunnelEnabled, TunnelPorts.modeAt, tp])⟩

/-- An ICMP error quoting a non-UDP IP protocol (e.g., TCP protocol 6)
never satisfies `ReceivePort.Sent`. -/
theorem icmp_wrong_protocol_rejected :
    ¬ exSender.Sent [exHost] { exIcmp with protocol := 6 } := by
  rintro ⟨h, -⟩; cases h

/-- With `dfMode = .Do`, `SendFits` enforces `mmsS` even when
`localFragmentation = true` (RFC 1191 6.2). -/
theorem sendFits_df_enforces_mmsS :
    ¬ SendFits { exFacts with localFragmentation := true, mmsS := 556 }
        { exSend with data := List.replicate 1400 0, dfMode := .Do } := by
  rintro ⟨-, -, -, h⟩
  have hle := h (Or.inr rfl)
  simp only [headerLen, List.length_replicate, effectiveOptionLen, paddedOptionLen,
    routingHeaderLen, exSend, exPeer, exFacts, Address.isV4, List.length_nil,
    List.isEmpty_nil] at hle
  omega

/-! ## Runs and liveness -/

/-- A run of the host: each step allowed, from state `start` to `final`. -/
inductive Run : State → List (Event Message × Result Message) → State → Prop
  | nil (st : State) : Run st [] st
  | cons {st : State} {e : Event Message} {r : Result Message} {mid : State}
      {rest : List (Event Message × Result Message)} {final : State} :
      Step st e r mid → Run mid rest final → Run st ((e, r) :: rest) final

theorem Run.append_inv {a c : State} :
    ∀ {xs ys : List (Event Message × Result Message)}, Run a (xs ++ ys) c →
      ∃ b, Run a xs b ∧ Run b ys c
  | [], _, h => ⟨a, .nil a, h⟩
  | _ :: _, _, .cons hs hr =>
    let ⟨b, h1, h2⟩ := Run.append_inv hr
    ⟨b, .cons hs h1, h2⟩

/-- No step closes receive port `p`. -/
def KeepsOpen (p : ReceivePort) (steps : List (Event Message × Result Message)) : Prop :=
  ∀ x ∈ steps, ∀ q, x.1 = .close q → q ≠ p

theorem afterArrival_ports (st : State) (r : ArrivalResult) : (st.afterArrival r).ports = st.ports := by
  cases r <;> rfl

theorem step_keeps {st st' : State} {e : Event Message} {r : Result Message} {p : ReceivePort}
    (hs : Step st e r st') (hp : p ∈ st.ports) (hc : ∀ q, e = .close q → q ≠ p) :
    p ∈ st'.ports := by
  cases e <;> cases r <;> simp only [Step] at hs
  · obtain ⟨_, rfl⟩ := hs; rw [afterArrival_ports]; exact hp
  · obtain ⟨_, rfl⟩ := hs; rw [afterArrival_ports]; exact hp
  · obtain ⟨_, rfl⟩ := hs; exact hp
  · obtain ⟨_, rfl⟩ := hs; rename SendOutcome => so; cases so <;> exact hp
  · obtain ⟨_, rfl⟩ := hs; exact hp
  · obtain ⟨_, rfl⟩ := hs; rename BindOutcome => b; cases b <;> simp [hp]
  · subst hs; exact (List.mem_erase_of_ne (hc _ rfl).symm).2 hp
  · obtain ⟨_, _, rfl⟩ := hs; exact hp
  · rename Option Nat => cap
    cases cap with
    | none => exact False.elim hs
    | some _ => obtain ⟨_, rfl⟩ := hs; exact hp
  · rename ProbeResult => pr; cases pr <;> (simp only at hs; obtain ⟨_, rfl⟩ := hs; exact hp)
  · obtain ⟨_, _, rfl⟩ := hs; exact hp
  · rename BootstrapResult => b
    cases b <;> simp only at hs
    · obtain ⟨_, _, rfl⟩ := hs; exact hp
    · subst hs; exact hp
  · rename BootstrapResult => b
    cases b <;> simp only at hs
    subst hs; exact hp

theorem run_keeps {p : ReceivePort} :
    ∀ {start final : State} {steps : List (Event Message × Result Message)},
      Run start steps final → p ∈ start.ports → KeepsOpen p steps → p ∈ final.ports
  | _, _, [], .nil _, hp, _ => hp
  | _, _, _ :: _, .cons hs hr, hp, hk =>
    run_keeps hr (step_keeps hs hp (hk _ List.mem_cons_self))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))

/-- After a receive port is created, and while no step closes it, every
acceptable datagram it takes that arrives while the application has received
everything held for the receive ports that take it is delivered, in the step it
arrives, to a receive port that takes it, with its options. -/
theorem delivered_after_bind {start c c' : State} {pre mid : List (Event Message × Result Message)}
    {h : List Address} {f : Ephemeral.Facts} {d0 : Ephemeral.Draw} {req : BindRequest} {p : ReceivePort}
    {s : ReceiveSettings} {a : Arrival} {r : ArrivalResult} {ctx : RecvCtx} {d : Delivered}
    (run : Run start (pre ++ (.bind h f d0 req, .bind (.bound p)) :: mid) c)
    (open_ : KeepsOpen p mid) (arrive : Step c (.arrival s a : Event Message) (.arrival r) c')
    (keepUp : ∀ q ∈ c.ports, q.Receives d → ¬ c.Waiting q)
    (hfit : ∀ q ∈ c.ports, q.Receives d → ¬ s.ExceedsBuffer q a d)
    (hc : a.ctx s = some ctx) (acc : AcceptAllowed ctx a.bytes d) (recv : p.Receives d) :
    ∃ q o t, r = .deliver q d o t ∧ q.Receives d ∧ o = a.options := by
  obtain ⟨b, _, hrest⟩ := Run.append_inv (xs := pre) run
  cases hrest with
  | cons hbind hmid =>
    obtain ⟨_, rfl⟩ := hbind
    have hp := run_keeps hmid List.mem_cons_self open_
    obtain ⟨q, o, t, hq, _, hrq, ho⟩ := arrival_delivers arrive.1 hc acc ⟨p, hp, recv⟩ keepUp hfit
    exact ⟨q, o, t, hq, hrq, ho⟩

/-- The datagrams held for receive port `p`. -/
def heldFor (p : ReceivePort) (held : List Held) : Nat := (held.filter (fun h => h.port == p)).length

theorem heldFor_split (p : ReceivePort) (pre post : List Held) (h : Held) (hp : h.port = p) :
    heldFor p (pre ++ h :: post) = heldFor p (pre ++ post) + 1 := by
  simp [heldFor, List.filter_append, hp]
  omega

/-- A datagram held for receive port `p` is returned by one of the next receive
operations on `p`, as many as are held for `p`. The RFCs fix no order among
held datagrams, so it may come at any of them. -/
theorem held_returned (p : ReceivePort) (h : Held) (hp : h.port = p) :
    ∀ (n : Nat) {st final : State} {rs : List (Option Held)},
      heldFor p st.held = n → rs.length = n → h ∈ st.held →
      Run st (rs.map (fun r => ((.receive p : Event Message), .received r))) final → some h ∈ rs
  | 0, st, _, _, hn, _, hm, _ => by
    have : 0 < heldFor p st.held := by
      unfold heldFor
      exact List.length_pos_of_mem (List.mem_filter.2 ⟨hm, by simp [hp]⟩)
    omega
  | n + 1, st, final, rs, hn, hl, hm, run => by
    match rs, hl, run with
    | r :: rs', hl, .cons hs hrest =>
      obtain ⟨held', hr, rfl⟩ := hs
      cases r with
      | none => exact absurd hp (hr.1 h hm)
      | some h' =>
        by_cases he : h' = h
        · subst he; exact List.mem_cons_self
        · obtain ⟨pre, post, hlist, hp', rfl⟩ := hr
          have hm' : h ∈ pre ++ post := by
            rw [hlist] at hm
            rcases List.mem_append.1 hm with h1 | h1
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.1 h1 with h2 | h2
              · exact absurd h2.symm he
              · exact List.mem_append_right _ h2
          have hn' : heldFor p (pre ++ post) = n := by
            rw [hlist, heldFor_split p pre post h' hp'] at hn
            omega
          exact List.mem_cons_of_mem _
            (held_returned p h hp n (st := { st with held := pre ++ post }) hn'
              (by simpa using hl) hm' hrest)

/-- The premises of `delivered_after_bind` and `held_returned` hold on a run:
the host binds port 53, receives the worked query with nothing held, and the
next receive operation on port 53 returns it. -/
theorem delivered_and_returned_premise :
    ∃ c c' final r rr,
      Run { ports := [] } ([] ++ ((.bind [exHost] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩ : Event Unit),
        .bind (.bound exPort)) :: []) c ∧
      KeepsOpen exPort ([] : List (Event Unit × Result Unit)) ∧
      Step c (.arrival {} exArrival : Event Unit) (.arrival r) c' ∧
      (∀ q ∈ c.ports, q.Receives exDelivered → ¬ c.Waiting q) ∧
      exArrival.ctx {} = some exCtx ∧ AcceptAllowed exCtx exArrival.bytes exDelivered ∧
      exPort.Receives exDelivered ∧
      (∃ o t, r = .deliver exPort exDelivered o t ∧ ⟨exPort, exDelivered, o, t⟩ ∈ c'.held) ∧
      heldFor exPort c'.held = 1 ∧
      Run c' [((.receive exPort : Event Unit), .received rr)] final ∧ rr.isSome := by
  have hb : bindModel [exHost] [] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩ = .bound exPort := rfl
  have h1 := model_step (Message := Unit) { ports := [] }
    (.bind [exHost] exEphemeral exEphemeral.witnessDraw ⟨none, 53, none⟩) trivial
  simp only [model, hb, afterBind] at h1
  have h2 := model_step (Message := Unit) { ports := [exPort] } (.arrival {} exArrival) exArrival_facts
  simp only [model] at h2
  obtain ⟨o, t, hd⟩ := exArrival_must_deliver _ h2.1
  have h3 := model_step (Message := Unit)
    (State.afterArrival { ports := [exPort] } (arrivalModel { ports := [exPort] } {} exArrival))
    (.receive exPort) trivial
  rw [hd] at h2 h3
  have hr : (model (Message := Unit)
      (State.afterArrival { ports := [exPort] } (.deliver exPort exDelivered o t))
      (.receive exPort)).1 = .received (some ⟨exPort, exDelivered, o, t⟩) := by
    simp [model, receiveModel, State.afterArrival, takeHeld]
  rw [hr] at h3
  refine ⟨{ ports := [exPort] },
    State.afterArrival { ports := [exPort] } (.deliver exPort exDelivered o t),
    _, .deliver exPort exDelivered o t, some ⟨exPort, exDelivered, o, t⟩,
    .cons h1 (.nil _), by simp [KeepsOpen], h2,
    (fun _ _ _ hw => by obtain ⟨_, hm, _⟩ := hw; cases hm), exArrival_ctx, exArrival_accept,
    exPort_receives,
    ⟨o, t, rfl, by simp [State.afterArrival]⟩, by simp [heldFor, State.afterArrival],
    .cons h3 (.nil _), rfl⟩

end Udp.Host

end
