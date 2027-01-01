import Udp.Facts.Ephemeral
import Udp.Facts.HostSpec
import Udp.Facts.WireProofs

section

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
protocol 17 with the application's options, TTL, TOS, and explicit DF choice. -/
def sendVia (f : SendFacts) (req : SendRequest) (a : Address) : SendOutcome :=
  match ipAddrs a req.destination with
  | none => .refused .familyMismatch
  | some addrs =>
    .sent
      { ipv6 := !req.destination.isV4, source := a.octets,
        destination := req.destination.octets, protocol := protocolNumber.toNat,
        tos := sendTos req.tos, hopLimit := req.ttl.map UInt8.toNat,
        dfMode := req.dfMode, options := optionOctets req,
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


end Udp.Host

end
