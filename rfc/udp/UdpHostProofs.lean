import UdpHostSpec
import UdpWireProofs
import UdpEphemeralProofs

/-!
# The UDP host rules, proved about themselves

Properties of the rules in `UdpHostSpec` and `UdpProtoSpec`, from the rules
alone.

* Satisfiable. `model` is a host that meets every rule at every step
  (`model_step`): it delivers each acceptable datagram to a receive port that
  takes it and never loses one, returns held datagrams to receive operations,
  asks for Port Unreachable where the RFCs allow it, passes ICMP errors up,
  sends datagrams with their checksum computed, hands on IP's answers, and
  creates and closes receive ports; for a request that names no port it
  selects an ephemeral port by the host's algorithm, or ends in ERROR
  (`model_bind_selects`, RFC 6056). It also meets the SHOULDs for arrivals,
  ICMP errors and binds (`model_arrival_recommended`, `model_icmp_recommended`,
  `model_bind_recommended`). Worked runs show it doing so (`exRun`).
* Doing nothing does not meet the rules. An acceptable datagram that a
  receive port takes is delivered or, only when that port's receive buffer
  holds data the application has not received, lost (`arrival_outcome`); with
  those buffers empty it is delivered (`arrival_delivers`). Likewise for
  receive operations (`receive_returns`), ICMP errors (`icmp_passes_up`), sends
  with no refusal reason (`send_sends`), binds with no refusal reason
  (`bind_binds`) and the IP/transport calls (`query_answers`). The host `idle`,
  which does none of these, fails the rules at each kind of event
  (`idle_fails_arrival`, `idle_fails_receive`, `idle_fails_icmp`,
  `idle_fails_send`, `idle_fails_bind`, `idle_fails_query`). The loss RFC 8085
  5 allows does happen under the rules (`lost_when_waiting`).
* Never stuck. In every state, given what IP must supply (`Event.IpFacts`),
  every event has an allowed outcome (`step_total`). With a specific
  destination that contradicts the header, none is (`stuck_without_specDest`).
* Liveness. UDP has no timers and promises no retransmission; it answers each
  event in the step of that event. After a receive port is created and while
  it stays open, every acceptable datagram it takes while the application's
  receive calls keep up (nothing held for the ports that take it) is
  delivered in the step it arrives (`delivered_after_bind`), and a held
  datagram is returned by one of the next receive operations on its port, as
  many as are held for it (`held_returned`). The premises hold on a run
  (`delivered_and_returned_premise`).
-/

namespace Udp.Host

open Udp

/-! ## Decidability of the host rules -/

instance (p : ReceivePort) (d : Delivered) : Decidable (p.FromRemote d) := by
  unfold ReceivePort.FromRemote; split <;> infer_instance

instance (p : ReceivePort) (d : Delivered) : Decidable (p.Receives d) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (f : SourceFacts) (a : Address) : Decidable (NotSingleHost f a) := by
  unfold NotSingleHost; split <;> infer_instance

instance (a : Arrival) (addrs : IpAddrs) : Decidable (IcmpErrorForbidden a addrs) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance {Message : Type} (h : List Address) (p : ReceivePort) (e : IcmpError Message) :
    Decidable (p.Sent h e) := by
  unfold ReceivePort.Sent
  cases ho : e.original with
  | none =>
    exact isFalse (by rintro ⟨_, _, _, _, _, _, h', _⟩; cases h')
  | some q =>
    cases hp : e.ports with
    | none =>
      exact isFalse (by rintro ⟨_, _, _, _, h', _⟩; cases h')
    | some spdp =>
      have hiff : (e.protocol = protocolNumber.toNat ∧ p.port = spdp.1 ∧ q.src ∈ h.map Address.octets ∧
          (p.address = none ∨ p.address.map Address.octets = some q.src) ∧
          (match p.remote with
           | none => True
           | some (ra, rp) => ra.octets = q.dst ∧ rp = spdp.2)) ↔
          (e.protocol = protocolNumber.toNat ∧
            ∃ sp dp q', some spdp = some (sp, dp) ∧ p.port = sp ∧ some q = some q' ∧
            q'.src ∈ h.map Address.octets ∧
            (p.address = none ∨ p.address.map Address.octets = some q'.src) ∧
            (match p.remote with
             | none => True
             | some (ra, rp) => ra.octets = q'.dst ∧ rp = dp)) := by
        constructor
        · rintro ⟨hpr, h1, h2, h3, h4⟩
          exact ⟨hpr, spdp.1, spdp.2, q, rfl, h1, rfl, h2, h3, h4⟩
        · rintro ⟨hpr, sp, dp, q', hp', h1, ho', h2, h3, h4⟩
          cases hp'; cases ho'
          exact ⟨hpr, h1, h2, h3, h4⟩
      haveI : Decidable (match p.remote with
          | none => True
          | some (ra, rp) => ra.octets = q.dst ∧ rp = spdp.2) := by
        cases p.remote <;> infer_instance
      exact decidable_of_iff _ hiff

instance {Message : Type} (ports : List ReceivePort) (h : List Address) (tp : TunnelPorts)
    (e : IcmpError Message) : Decidable (IcmpActOk ports h tp e) := by
  unfold IcmpActOk
  split
  · unfold IcmpActAllowed IcmpQuote.Originated; infer_instance
  · infer_instance

instance (f : SendFacts) (a dst : Address) : Decidable (SourceOk f a dst) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (f : SendFacts) (req : SendRequest) : Decidable (SendFits f req) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (p q : ReceivePort) : Decidable (p.Overlaps q) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ports : List ReceivePort) (q : ReceivePort) : Decidable (ReceivePort.Unique ports q) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

variable {Message : Type}

/-- Whether the receive port sent the reported datagram (`ReceivePort.Sent`). -/
def ReceivePort.sentB (hostAddresses : List Address) (p : ReceivePort) (e : IcmpError Message) :
    Bool :=
  decide (p.Sent hostAddresses e)

theorem ReceivePort.sentB_iff (hostAddresses : List Address) (p : ReceivePort)
    (e : IcmpError Message) : p.sentB hostAddresses e = true ↔ p.Sent hostAddresses e :=
  decide_eq_true_iff

theorem ipAddrs_none_iff (a b : Address) : ipAddrs a b = none ↔ a.sameFamily b = false := by
  cases a <;> cases b <;> simp [ipAddrs, Address.sameFamily, Address.isV4]

/-! ## A host that meets every rule -/

/-- Arrivals: the wire rules' decision; an acceptable datagram goes to the
first receive port that takes it, with its options and TOS; with no such port,
Port Unreachable is asked for wherever the RFCs allow an ICMP error. It never
loses a datagram. -/
def arrivalModel (st : State) (s : ReceiveSettings) (a : Arrival) : ArrivalResult :=
  match a.ctx s with
  | none => .unclaimed false
  | some ctx =>
    match receiveOutcome ctx a.bytes with
    | .reject e l z => .reject e l z
    | .accept d =>
      match st.ports.find? (fun p => decide (p.Receives d)) with
      | some p => .deliver p d a.options (some a.tos)
      | none => .unclaimed (!decide (IcmpErrorForbidden a ctx.addrs))

/-- A unicast taken for the host's address acquisition: the arrival rules'
outcome with the receive ports that hold the bootstrap permission as the only
ones, never asking for Port Unreachable. -/
def acquiredModel (st : State) (s : ReceiveSettings) (a : Arrival) : ArrivalResult :=
  match arrivalModel { st with ports := st.bootstrap } s a with
  | .unclaimed _ => .unclaimed false
  | r => r

/-- ICMP errors: Source Quench is discarded and logged; any other error that
passes RFC 6936's check goes up whole to the first receive port that sent the
reported datagram. -/
def icmpModel (ports : List ReceivePort) (h : List Address) (tp : TunnelPorts)
    (e : IcmpError Message) : IcmpResult Message :=
  if sourceQuench e.isV4 e.type = true then .discarded true
  else if IcmpActOk ports h tp e then
    match ports.find? (fun p => p.sentB h e) with
    | some p => .passedUp p e
    | none => .discarded false
  else .discarded false

/-- The datagram of a send. -/
def SendRequest.datagram (req : SendRequest) : Datagram := ⟨req.srcPort, req.dstPort, req.data⟩

/-- Send from source `a`: the datagram with its checksum computed, to IP as
protocol 17 with the application's options, TTL, TOS, and DF flag. -/
def sendVia (f : SendFacts) (req : SendRequest) (a : Address) : SendOutcome :=
  match ipAddrs a req.destination with
  | none => .refused .familyMismatch
  | some addrs =>
    .sent
      { ipv6 := !req.destination.isV4, source := a.octets,
        destination := req.destination.octets, protocol := protocolNumber.toNat,
        tos := sendTos req.tos, hopLimit := req.ttl.map UInt8.toNat,
        dontFragment := req.dontFragment, options := req.options,
        payload := layout req.datagram (transmittedChecksum
          (computedChecksum (sendCtx f req addrs).checksumAddrs (layout req.datagram 0))),
        initializing := InitializationSend f a req.destination,
        receiverLimit := req.receiverLimit }
      (some a)

/-- Sends: refused only for a reason the RFCs give, sent otherwise. -/
def sendModel (f : SendFacts) (req : SendRequest) : SendOutcome :=
  if ¬ SendFits f req then .refused .doesNotFit
  else if f.ownsSourcePort = false then .refused .portNotSenders
  else match req.source with
    | some a => if SourceOk f a req.destination then sendVia f req a else .refused .sourceNotLocal
    | none =>
      match f.chosenSource with
      | none => .refused .noSourceAddress
      | some a => sendVia f req a

/-- The IP/transport calls: IP's answers, and the advice as given. -/
def queryModel (host : HostView) : Query → Reply
  | .srcAddr r t => .srcAddr (host.services.getSrcAddr r t)
  | .maxSizes l r t =>
    let (r0, s0) := host.services.getMaxSizes l r t
    .maxSizes r0 s0
  | .advise p l r t => .advise p l r t

/-- The request names an address that is not the host's. -/
def notLocalB (h : List Address) (req : BindRequest) : Bool :=
  match req.address with
  | some a => decide (a ∉ h)
  | none => false

theorem notLocalB_iff (h : List Address) (req : BindRequest) :
    notLocalB h req = true ↔ ∃ a, req.address = some a ∧ a ∉ h := by
  unfold notLocalB
  split <;> simp_all

/-- check_suitable_port for a request that names no port: the receive port it
would make on `port` gives unique five-tuples, and `port` is not on the host's
list (RFC 6056 2.2, 3.2). -/
def ephemeralCheck (ports : List ReceivePort) (f : Ephemeral.Facts) (req : BindRequest)
    (port : Nat) : Bool :=
  decide (ReceivePort.Unique ports (req.withPort port)) && !decide (port ∈ f.unavailable)

theorem ephemeralCheck_suitable (ports : List ReceivePort) (f : Ephemeral.Facts) (req : BindRequest) :
    Ephemeral.SuitableCheck (fun port => ReceivePort.Unique ports (req.withPort port))
      (ReceivePort.InUse ports) f.unavailable (ephemeralCheck ports f req) where
  accepts_unique port h := by
    simp only [ephemeralCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  refuses_for_reason port h := by
    simp only [ephemeralCheck, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- The request names a remote port outside 16 bits. -/
def remotePortRangeB (req : BindRequest) : Bool :=
  match req.remote with
  | some (_, rp) => decide (65536 ≤ rp)
  | none => false

/-- The request names a remote port of zero. -/
def remotePortZeroB (req : BindRequest) : Bool :=
  match req.remote with
  | some (_, rp) => decide (rp = 0)
  | none => false

/-- The request names a local address and a remote address of different IP
families. -/
def familyMismatchB (req : BindRequest) : Bool :=
  match req.address, req.remote with
  | some la, some (ra, _) => !la.sameFamily ra
  | _, _ => false

/-- A request that names no port: the port selected from the environment draw
`d` (`Udp.Ephemeral.selectFor`), ERROR, or, when the system may not use its
algorithm (or `d` is invalid or Algorithm 3/4 lacks a remote endpoint), the
refusal RFC 8085 5.1 gives. -/
def ephemeralModel (ports : List ReceivePort) (f : Ephemeral.Facts) (d : Ephemeral.Draw)
    (req : BindRequest) : BindOutcome :=
  if req.remote = none ∧ (f.algorithm = .hash ∨ f.algorithm = .doubleHash) then .refused .portZero
  else match Ephemeral.selectFor f d (ephemeralCheck ports f req) with
    | some (some port) => .bound (req.withPort port)
    | some none => .refused .noEphemeralPort
    | none => .refused .portZero

/-- Binds: the receive port asked for, or for a request that names no port an
ephemeral one, unless a reason to refuse applies. -/
def bindModel (h : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) : BindOutcome :=
  if 65536 ≤ req.port || remotePortRangeB req then .refused .portRange
  else if remotePortZeroB req then .refused .portZero
  else if notLocalB h req = true then .refused .notLocal
  else if familyMismatchB req = true then .refused .familyMismatch
  else if req.port = 0 then ephemeralModel ports f d req
  else if ports.any (fun q => decide (q.Overlaps req.receivePort)) then .refused .inUse
  else .bound req.receivePort

/-- The receive ports after a bind outcome. -/
def afterBind (ports : List ReceivePort) : BindOutcome → List ReceivePort
  | .bound p => p :: ports
  | .refused _ => ports

/-- The oldest datagram held for receive port `p`, and what stays held. -/
def takeHeld (p : ReceivePort) : List Held → Option (Held × List Held)
  | [] => none
  | h :: t => if h.port = p then some (h, t) else (takeHeld p t).map (fun x => (x.1, h :: x.2))

theorem takeHeld_some (p : ReceivePort) :
    ∀ {l : List Held} {h : Held} {l' : List Held}, takeHeld p l = some (h, l') →
      ∃ pre post, l = pre ++ h :: post ∧ h.port = p ∧ l' = pre ++ post
  | [], _, _, hx => by simp [takeHeld] at hx
  | x :: t, h, l', hx => by
    unfold takeHeld at hx
    split at hx
    · rename_i hp
      cases hx
      exact ⟨[], t, rfl, hp, rfl⟩
    · cases ht : takeHeld p t with
      | none => rw [ht] at hx; cases hx
      | some y =>
        rw [ht] at hx
        cases hx
        obtain ⟨pre, post, rfl, hp, hl⟩ := takeHeld_some p ht
        exact ⟨x :: pre, post, rfl, hp, by rw [hl]; rfl⟩

theorem takeHeld_none (p : ReceivePort) :
    ∀ {l : List Held}, takeHeld p l = none → ∀ h ∈ l, h.port ≠ p
  | [], _, _, hm => by cases hm
  | x :: t, hx, h, hm => by
    unfold takeHeld at hx
    split at hx
    · cases hx
    · rename_i hp
      cases ht : takeHeld p t with
      | some y => rw [ht] at hx; cases hx
      | none =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hp
        · exact takeHeld_none p ht h hm

/-- Receive operations: the oldest datagram held for the port. -/
def receiveModel (st : State) (p : ReceivePort) : Result Message × State :=
  match takeHeld p st.held with
  | some (h, rest) => (.received (some h), { st with held := rest })
  | none => (.received none, st)

/-- The host. -/
def model (st : State) : Event Message → Result Message × State
  | .arrival s a => (.arrival (arrivalModel st s a), st.afterArrival (arrivalModel st s a))
  | .acquiredArrival s a =>
    (.arrival (acquiredModel st s a), st.afterArrival (acquiredModel st s a))
  | .icmp h tp e => (.icmp (icmpModel st.ports h tp e), st)
  | .send f req =>
    let r := sendModel f req
    (.send r, match r with | .sent _ _ => { st with sent := st.sent + 1 } | .refused _ => st)
  | .query ip q => (.reply (queryModel ip q), st)
  | .bind h f d req _ =>
    (.bind (bindModel h st.ports f d req),
      { st with ports := afterBind st.ports (bindModel h st.ports f d req) })
  | .close p =>
    (.closed, { st with ports := st.ports.erase p, held := st.held.filter (fun h => h.port != p),
                        bootstrap := st.bootstrap.filter (fun q => q != p) })
  | .receive p _ => receiveModel st p
  | .probeDue _ => (.probe .declined, st)
  | .sendError reason => (.sendError (.passedUp reason), { st with sent := st.sent - 1 })
  | .permitBootstrap _ => (.bootstrap .refused, st)
  | .endBootstrap p => (.bootstrap .ended, { st with bootstrap := st.bootstrap.filter (fun q => q != p) })

/-- What IP must supply with an event for UDP to have an allowed outcome: the
addresses of one IP header (RFC 791 3.1; RFC 8200 3), with a specific
destination that agrees with the arrival interface (RFC 1122 3.2.1.3,
4.1.3.5), a GET_SRCADDR answer that is a valid source (RFC 1122 3.3.4.3,
4.1.3.6), and a prior send for any SEND error indication (RFC 1122 3.4). -/
def Event.IpFacts (st : State) : Event Message → Prop
  | .arrival s a => ∃ ctx, a.ctx s = some ctx ∧ SpecificDestinationValid ctx
  | .acquiredArrival s a => ∃ ctx, a.ctx s = some ctx ∧ SpecificDestinationValid ctx
  | .send f req => ∀ a, f.chosenSource = some a → SourceOk f a req.destination
  | .sendError _ => 0 < st.sent
  | _ => True

theorem model_arrival_recommended (st : State) (s : ReceiveSettings) (a : Arrival)
    (hi : ∃ ctx, a.ctx s = some ctx ∧ SpecificDestinationValid ctx) :
    ArrivalRecommended st s a (arrivalModel st s a) := by
  obtain ⟨ctx, hc, hi⟩ := hi
  have hr := receiveOutcome_recommended ctx a.bytes hi
  unfold arrivalModel
  refine ⟨ctx, hc, ?_⟩
  rw [hc]
  dsimp only
  generalize receiveOutcome ctx a.bytes = o at hr
  cases o with
  | reject e l z => exact ⟨hr.1, hr⟩
  | accept d =>
    dsimp only
    split
    · rename_i p hp
      have hm := List.mem_of_find?_eq_some hp
      have hd := List.find?_some hp
      exact ⟨⟨hr.1, hm, of_decide_eq_true hd, rfl, Or.inr rfl⟩, trivial⟩
    · rename_i hn
      have hn := List.find?_eq_none.1 hn
      refine ⟨⟨⟨d, hr.1, fun p hp hrc => hn p hp (decide_eq_true hrc)⟩, ?_⟩, ?_⟩
      · intro h; simpa using h
      · intro h; simpa using h

/-- The acquired arrival's model outcome is allowed. -/
theorem model_acquired_allowed (st : State) (s : ReceiveSettings) (a : Arrival)
    (hi : ∃ ctx, a.ctx s = some ctx ∧ SpecificDestinationValid ctx) :
    AcquiredArrivalAllowed st s a (acquiredModel st s a) := by
  obtain ⟨ctx, hc, h, _⟩ := model_arrival_recommended { st with ports := st.bootstrap } s a hi
  unfold acquiredModel
  generalize arrivalModel { st with ports := st.bootstrap } s a = o at h
  cases o with
  | unclaimed pu =>
    exact ⟨⟨ctx, hc, h.1, fun hf => by cases hf⟩, by simp⟩
  | deliver p d o t => exact ⟨⟨ctx, hc, h⟩, by simp⟩
  | lost p d => exact ⟨⟨ctx, hc, h⟩, by simp⟩
  | reject e l z => exact ⟨⟨ctx, hc, h⟩, by simp⟩

/-- Every arrival with what IP must supply has an allowed outcome. -/
theorem arrival_total (st : State) (s : ReceiveSettings) (a : Arrival)
    (hi : ∃ ctx, a.ctx s = some ctx ∧ SpecificDestinationValid ctx) :
    ∃ r, ArrivalAllowed st s a r :=
  let ⟨ctx, hc, h, _⟩ := model_arrival_recommended st s a hi
  ⟨_, ctx, hc, h⟩

theorem model_icmp_recommended (ports : List ReceivePort) (h : List Address) (tp : TunnelPorts)
    (e : IcmpError Message) : IcmpRecommended ports h tp e (icmpModel ports h tp e) := by
  unfold icmpModel
  split
  · rename_i hq
    exact ⟨Or.inl hq, fun _ _ _ => by simp_all⟩
  · rename_i hq
    have hq : sourceQuench e.isV4 e.type = false := by simpa using hq
    split
    · rename_i hok
      split
      · rename_i p hp
        exact ⟨⟨rfl, hq, List.mem_of_find?_eq_some hp,
          (ReceivePort.sentB_iff h p e).1 (List.find?_some (p := fun q : ReceivePort => q.sentB h e) hp), hok⟩,
          fun _ h _ => by cases h⟩
      · rename_i hn
        have hn := List.find?_eq_none.1 hn
        refine ⟨Or.inr (Or.inl fun p hp hs => hn p hp ((ReceivePort.sentB_iff h p e).2 hs)), ?_⟩
        intro _ _ h; rw [hq] at h; cases h
    · rename_i hok
      exact ⟨Or.inr (Or.inr hok), fun _ _ h => by rw [hq] at h; cases h⟩

theorem sendVia_allowed (f : SendFacts) (req : SendRequest) (a : Address)
    (hfit : SendFits f req) (howns : f.ownsSourcePort = true) (hok : SourceOk f a req.destination)
    (hsend : sendSource f req = some a) :
    SendAllowed f req (sendVia f req a) := by
  unfold sendVia
  split
  · rename_i hn
    exact ⟨a, hsend, (ipAddrs_none_iff a req.destination).1 hn⟩
  · rename_i addrs hs
    exact ⟨a, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsend,
      (fun b hb => (Option.some.inj hb).symm), hok, howns, hfit, addrs, hs,
      hfit.1.1, hfit.1.2.1, hfit.1.2.2, _, rfl, Or.inl rfl⟩

theorem model_send_allowed (f : SendFacts) (req : SendRequest)
    (hchosen : ∀ a, f.chosenSource = some a → SourceOk f a req.destination) :
    SendAllowed f req (sendModel f req) := by
  unfold sendModel
  split
  · rename_i hn; exact hn
  · rename_i hfit
    have hfit : SendFits f req := Classical.not_not.1 hfit
    split
    · rename_i ho; exact ho
    · rename_i ho
      have howns : f.ownsSourcePort = true := by simpa using ho
      split
      · rename_i a hsrc
        split
        · rename_i hok
          exact sendVia_allowed f req a hfit howns hok (by simp [sendSource, hsrc])
        · rename_i hok
          exact ⟨a, hsrc, hok⟩
      · rename_i hsrc
        split
        · rename_i hc; exact ⟨hsrc, hc⟩
        · rename_i a hc
          exact sendVia_allowed f req a hfit howns (hchosen a hc) (by simp [sendSource, hsrc, hc])

theorem model_query_allowed (st : State) (host : HostView) (q : Query) :
    Step st (.query host q : Event Message) (.reply (queryModel host q)) st := by
  cases q <;> simp [Step, queryModel, QueryAllowed]

theorem ReceivePort.overlaps_refl (p : ReceivePort) : p.Overlaps p :=
  ⟨rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

theorem ephemeralModel_allowed (h : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) (mp : Option Nat) (hz : req.port = 0)
    (hloc : ∀ a, req.address = some a → a ∈ h)
    (hrem : ∀ ra rp, req.remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, req.address = some la → la.sameFamily ra = true) :
    BindAllowed h ports f d req mp (ephemeralModel ports f d req) := by
  unfold ephemeralModel
  split
  · exact Or.inl hz
  · rename_i halg
    have halg' : req.remote = none → f.algorithm ≠ .hash ∧ f.algorithm ≠ .doubleHash := by
      intro hr
      constructor
      · intro hh; exact halg ⟨hr, Or.inl hh⟩
      · intro hd; exact halg ⟨hr, Or.inr hd⟩
    split
    · rename_i port hs
      have hsel := Ephemeral.selectFor_selects (ephemeralCheck_suitable ports f req) hs
      have huniq := (Ephemeral.selectsFor_some hsel).2
      have hnotmem : req.withPort port ∉ ports :=
        fun hm => huniq (req.withPort port) hm (ReceivePort.overlaps_refl _)
      exact ⟨hloc, hrem, hnotmem, Or.inr ⟨hz, port, rfl, halg', hsel⟩⟩
    · rename_i hs
      exact ⟨hz, halg', Ephemeral.selectFor_selects (ephemeralCheck_suitable ports f req) hs⟩
    · exact Or.inl hz

theorem model_bind_allowed (h : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) (mp : Option Nat := none) :
    BindAllowed h ports f d req mp (bindModel h ports f d req) := by
  unfold bindModel
  split
  · rename_i hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | hr
    · exact Or.inl hr
    · unfold remotePortRangeB at hr
      cases hrem : req.remote with
      | none => simp [hrem] at hr
      | some rp =>
        simp only [hrem, decide_eq_true_eq] at hr
        exact Or.inr ⟨rp.1, rp.2, hrem, hr⟩
  · rename_i hr
    have hpr : req.port < 65536 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hr; omega
    have hrrem : ∀ ra rp, req.remote = some (ra, rp) → rp < 65536 := by
      intro ra rp hrem
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
      have := hr.2
      simp only [remotePortRangeB, hrem, decide_eq_true_eq] at this
      omega
    split
    · rename_i hrz
      unfold remotePortZeroB at hrz
      cases hrem : req.remote with
      | none => simp [hrem] at hrz
      | some rp =>
        rcases rp with ⟨ra, rp⟩
        simp only [hrem, decide_eq_true_eq] at hrz
        exact Or.inr ⟨ra, by rw [hrem, hrz]⟩
    · rename_i hrz
      have hnzrem : ∀ ra rp, req.remote = some (ra, rp) → 1 ≤ rp := by
        intro ra rp hrem
        have hne : rp ≠ 0 := by
          intro h0; apply hrz; simp [remotePortZeroB, hrem, h0]
        omega
      split
      · rename_i hl
        exact (notLocalB_iff h req).1 hl
      · rename_i hl
        have hloc : ∀ a, req.address = some a → a ∈ h := by
          intro a ha
          by_contra hna
          exact hl ((notLocalB_iff h req).2 ⟨a, ha, hna⟩)
        split
        · rename_i hfm
          unfold familyMismatchB at hfm
          cases ha : req.address with
          | none => simp [ha] at hfm
          | some la =>
            cases hrem : req.remote with
            | none => simp [ha, hrem] at hfm
            | some rp =>
              simp only [ha, hrem, Bool.not_eq_true'] at hfm
              exact ⟨la, rp.1, rp.2, ha, hrem, hfm⟩
        · rename_i hfm
          have hfam : ∀ ra rp, req.remote = some (ra, rp) →
              1 ≤ rp ∧ rp < 65536 ∧ ∀ la, req.address = some la → la.sameFamily ra = true := by
            intro ra rp hrem
            refine ⟨hnzrem ra rp hrem, hrrem ra rp hrem, fun la ha => ?_⟩
            cases hsf : la.sameFamily ra
            · exfalso; apply hfm; simp [familyMismatchB, ha, hrem, hsf]
            · rfl
          split
          · rename_i hz; exact ephemeralModel_allowed h ports f d req mp hz hloc hfam
          · split
            · rename_i hu
              obtain ⟨q, hq, hov⟩ := List.any_eq_true.1 hu
              exact ⟨q, hq, of_decide_eq_true hov⟩
            · rename_i hu
              have hnotmem : req.receivePort ∉ ports := by
                intro hm
                apply hu
                exact List.any_eq_true.2 ⟨req.receivePort, hm,
                  decide_eq_true (ReceivePort.overlaps_refl _)⟩
              exact ⟨hloc, hfam, hnotmem, Or.inl ⟨rfl, hpr⟩⟩

theorem model_bind_recommended (h : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) : BindRecommended (bindModel h ports f d req) := by
  unfold bindModel
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · split
          · unfold ephemeralModel
            split
            · trivial
            · split
              · rename_i port hs
                have hc := (Ephemeral.selectsFor_some
                  (Ephemeral.selectFor_selects (ephemeralCheck_suitable ports f req) hs)).1
                show port ≠ 0
                have := hc.1
                have := f.range.nonzero
                omega
              · trivial
              · trivial
          · rename_i hz
            split
            · trivial
            · exact hz

/-- For every algorithm the system may use and every valid environment draw `d`
(and Algorithm 3/4 when a remote is named), the model selects a port or ends in
ERROR: RFC 6056's selection is what it does for a request that names no port. -/
theorem model_bind_selects (h : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) (hz : req.port = 0)
    (hrem : remotePortRangeB req = false) (hrz : remotePortZeroB req = false)
    (hl : notLocalB h req = false) (hfm : familyMismatchB req = false)
    (halg : req.remote = none → f.algorithm ≠ .hash ∧ f.algorithm ≠ .doubleHash)
    (hp : f.Permitted) (hd : d.Valid f) :
    (∃ port, bindModel h ports f d req = .bound (req.withPort port) ∧
      EphemeralSelects f d ports req (some port)) ∨
      (bindModel h ports f d req = .refused .noEphemeralPort ∧ EphemeralSelects f d ports req none) := by
  have hs : Ephemeral.selectFor f d (ephemeralCheck ports f req) =
      some ((Ephemeral.candidatesFor f d).find? (ephemeralCheck ports f req)) := by
    unfold Ephemeral.selectFor; simp [hp, hd]
  have hsel := Ephemeral.selectFor_selects (ephemeralCheck_suitable ports f req) hs
  have hb : bindModel h ports f d req = ephemeralModel ports f d req := by
    unfold bindModel
    simp [hz, hrem, hrz, hl, hfm]
  rw [hb]
  unfold ephemeralModel
  have hna : ¬ (req.remote = none ∧ (f.algorithm = .hash ∨ f.algorithm = .doubleHash)) := by
    rintro ⟨hr, ha | ha⟩
    · exact (halg hr).1 ha
    · exact (halg hr).2 ha
  simp only [hna, ↓reduceIte, hs]
  cases hres : (Ephemeral.candidatesFor f d).find? (ephemeralCheck ports f req) with
  | some port => exact Or.inl ⟨port, rfl, halg, by rwa [hres] at hsel⟩
  | none => exact Or.inr ⟨rfl, halg, by rwa [hres] at hsel⟩

theorem model_receive_allowed (st : State) (p : ReceivePort) (cap : Option Nat := none) :
    Step st (.receive p cap : Event Message) (receiveModel (Message := Message) st p).1
      (receiveModel (Message := Message) st p).2 := by
  unfold receiveModel
  split
  · rename_i h rest hx
    exact ⟨rest, takeHeld_some p hx, rfl⟩
  · rename_i hx
    exact ⟨st.held, ⟨takeHeld_none p hx, rfl⟩, rfl⟩

/-- The host meets every rule at every step, given what IP must supply. -/
theorem model_step (st : State) (e : Event Message) (hf : e.IpFacts st) :
    Step st e (model st e).1 (model st e).2 := by
  cases e with
  | arrival s a =>
    obtain ⟨ctx, hc, h, _⟩ := model_arrival_recommended st s a hf
    exact ⟨⟨ctx, hc, h⟩, rfl⟩
  | acquiredArrival s a => exact ⟨model_acquired_allowed st s a hf, rfl⟩
  | icmp h tp e => exact ⟨(model_icmp_recommended st.ports h tp e).1, rfl⟩
  | send f req =>
    exact ⟨model_send_allowed f req hf, rfl⟩
  | query ip q => exact model_query_allowed st ip q
  | bind h f d req mp =>
    refine ⟨model_bind_allowed h st.ports f d req mp, ?_⟩
    show { st with ports := afterBind st.ports (bindModel h st.ports f d req) } = _
    cases bindModel h st.ports f d req <;> rfl
  | close p => rfl
  | receive p cap => exact model_receive_allowed st p cap
  | probeDue _ => rfl
  | sendError _ => exact ⟨hf, rfl, rfl⟩
  | permitBootstrap _ => rfl
  | endBootstrap _ => rfl

/-! ## Never stuck -/

/-- In every state, every event has an allowed outcome, given what IP must
supply. -/
theorem step_total (st : State) (e : Event Message) (hf : e.IpFacts st) :
    ∃ r st', Step st e r st' :=
  ⟨_, _, model_step st e hf⟩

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
        (st.Waiting p ∨ s.ExceedsBuffer a d)) := by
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
    (hfit : ¬ s.ExceedsBuffer a d := by simp [ReceiveSettings.ExceedsBuffer]) :
    ∃ p o t, r = .deliver p d o t ∧ p ∈ st.ports ∧ p.Receives d ∧ o = a.options := by
  rcases arrival_outcome hr hc ha hp with h | ⟨p, _, hm, hrc, hwait | hex⟩
  · exact h
  · exact absurd hwait (hw p hm hrc)
  · exact absurd hex hfit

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

/-- R2-C1: A static-destination-port IPv6 zero-checksum tunnel (enabled on dstPort 53)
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

/-- R2-M4: An ICMP error quoting a non-UDP IP protocol (e.g., TCP protocol 6)
never satisfies `ReceivePort.Sent`. -/
theorem icmp_wrong_protocol_rejected :
    ¬ exSender.Sent [exHost] { exIcmp with protocol := 6 } := by
  rintro ⟨h, -⟩; cases h

/-- R2-C2: With `dontFragment = true`, `SendFits` enforces `mmsS` even when
`localFragmentation = true` (RFC 1191 6.2). -/
theorem sendFits_df_enforces_mmsS :
    ¬ SendFits { exFacts with localFragmentation := true, mmsS := 556 }
        { exSend with data := List.replicate 1400 0, dontFragment := true } := by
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
    (hfit : ¬ s.ExceedsBuffer a d)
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

#print axioms model_step
#print axioms step_total
#print axioms arrival_outcome
#print axioms arrival_delivers
#print axioms receive_returns
#print axioms icmp_passes_up
#print axioms send_sends
#print axioms bind_binds
#print axioms model_bind_selects
#print axioms query_answers
#print axioms idle_not_host
#print axioms idle_fails_receive
#print axioms idle_fails_icmp
#print axioms idle_fails_send
#print axioms idle_fails_bind
#print axioms idle_fails_query
#print axioms lost_when_waiting
#print axioms exSend6_sent
#print axioms stuck_without_specDest
#print axioms icmp_check_needed
#print axioms delivered_after_bind
#print axioms held_returned
#print axioms delivered_and_returned_premise

end Udp.Host
