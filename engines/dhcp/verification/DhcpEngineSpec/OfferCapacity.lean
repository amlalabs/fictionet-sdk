module
public import DhcpEngineSpec
import all Batteries.Data.Except
@[expose] public section

/-! RFC 2131 sections 3.1, 4.1 and 4.3.1: provisional records are bounded
even when addresses are not held. A full table consumes a new client's
DISCOVER without an offer, and a client with an offer replaces its own.
These specification checks preserve the old receive branch and its drains. -/

namespace DhcpEngineSpec.OfferCapacity

def config : ServerConfig := {
  addresses := [0xc0000201]
  pools := [{
    network := 0xc0000200
    mask := 0xffffff00
    addresses := [0xc000020a]
    defaultLease := .infinity
    maximumLease := .infinity }]
  interfacePools := [(0xc0000201, 0)]
  relayPools := []
  reachableIdentifiers := [(0, [0xc0000201])]
  registeredClients := none
  addressOverrides := []
  probesDisabled := [0]
  renewalAuthority := []
  offerMilliseconds := 60000
  holdOffers := false
  explicitDefaults := []
  recognizesHostParameter := fun _ => false
  clientParameters := []
  classParameters := []
  subnetParameters := []
  outputCapacity := 2
  offerCapacity := 1 }

def packet (id : UInt8) : Received := {
  message := {
    msgType := .discover
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, id]
    xid := 1 }
  interfaceAddress := 0xc0000201 }

def reply (id : UInt8) : Message := {
  replyBase config (packet id).message .offer 0xc0000201 with
    yiaddr := 0xc000020a, leaseTime := some .infinity, diagnostic := none }

def destination (id : UInt8) : Dest := serverDestination (packet id).message (reply id)

theorem config_sound : config.Sound := by
  simp [ServerConfig.Sound, config, Dhcp.durLe, onSubnet]

theorem reply_fits (id : UInt8) : Fits (reply id) 576 := by
  refine ⟨⟨[(53, 1), (54, 4), (51, 4)], [], []⟩, ?_⟩
  dsimp only [reply, replyBase, packet, config, optionLengths]
  decide

theorem reply_allowed (s : ServerState) (id : UInt8) (word : UInt32)
    (empty : s.bindings = []) :
    LeaseReply config s (packet id) 0 0xc000020a .offer .infinity word (reply id) := by
  refine ⟨0xc0000201, by simp [serverIdentifiers, config, packet], ?_, ?_⟩
  · simp only [bindingFor, empty]
    change Packed [] (packet id).message
      { replyBase config (packet id).message .offer 0xc0000201 with
        yiaddr := 0xc000020a, leaseTime := some .infinity } (reply id)
    refine ⟨rfl, Or.inl rfl, Or.inl rfl, Subselection.nil _, Or.inr rfl, reply_fits id, ?_⟩
    intro other _ _ _ sub _ _
    have empty : other.parameters = [] := sub.of_nil
    simp [empty]
  · simp [leaseFrom, reply, replyBase, config, packet, relativeTimer, deadline, Dhcp.ltT]
    decide

/-- The former admission predicate reserved output space only. -/
def FormerRoom (s : ServerState) : Prop :=
  s.outputs.length + s.afterStored.length + 2 ≤ config.outputCapacity

/-- The exact former DISCOVER branch and unchanged drain, restricted to
these requests. Pool, availability, lease, reply and route premises remain.
No time elapses between the two received packets. -/
inductive FormerStep (entropy : Entropy) : ServerState → ServerState → Prop where
  | receive (s : ServerState) (id : UInt8) :
      s.storage = .ready → FormerRoom s →
      (packet id).message.msgType = .discover →
      registered config (packet id).message = true →
      receivePool config (packet id) = some 0 →
      0xc000020a ∈ offerAddresses config (serverTick s 0) (packet id).message 0 →
      0 ∈ config.probesDisabled →
      LeaseReply config (serverTick s 0) (packet id) 0 0xc000020a .offer
        (offerDuration config (serverTick s 0) (packet id).message 0)
        (entropy s.entropyIndex) (reply id) →
      ReplyRoute (packet id).message (reply id) (packet id).directUnicastPossible
        (destination id) →
      FormerStep entropy s
        (recordOffer config (serverTick s 0) (packet id).message (reply id) 0 (destination id))
  | drain (s t : ServerState) (o : ServerObservation) :
      ServerTransition config entropy s .drain o t → FormerStep entropy s t

def first : ServerState := recordOffer config {} (packet 1).message (reply 1) 0 (destination 1)
def drained : ServerState := { first with outputs := [] }
def formerSecond : ServerState := recordOffer config (serverTick drained 0)
  (packet 2).message (reply 2) 0 (destination 2)

/-- Distinct clients retain two offers for one address despite draining
the first send. This exceeds the configured single-record allowance. -/
theorem former_two (entropy : Entropy) :
    config.Sound ∧ Relation.ReflTransGen (FormerStep entropy) {} formerSecond ∧
      formerSecond.offers.length = 2 := by
  refine ⟨config_sound, ?_, by decide⟩
  have firstStep : FormerStep entropy {} first :=
    .receive {} 1 rfl (by unfold FormerRoom; decide) rfl rfl rfl (by decide) (by decide)
      (reply_allowed _ _ _ rfl) (Or.inl ⟨rfl, by simp [packet]⟩)
  have drain : FormerStep entropy first drained :=
    .drain _ _ _ (.drain _ _ [] rfl (by intro bs unavailable h; cases h))
  have secondStep : FormerStep entropy drained formerSecond :=
    .receive drained 2 rfl (by unfold FormerRoom; decide) rfl rfl rfl (by decide) (by decide)
      (reply_allowed _ _ _ rfl) (Or.inl ⟨rfl, by simp [packet]⟩)
  exact .tail (.tail (.tail .refl firstStep) drain) secondStep

def payload (id : UInt8) : Dhcp.Bytes :=
  [1, 1, 6, 0, 0, 0, 0, 1] ++ List.replicate 20 0 ++
    [2, 0, 0, 0, 0, id] ++ List.replicate 202 0 ++ Dhcp.cookie ++ [53, 1, 1, 255]

private theorem conforming_of {id : UInt8}
    (accepted : (Dhcp.decode (payload id)).map
      (fun rd => (rd.deviations, Interface.ofWire rd.msg)) =
        .ok ([], some (packet id).message)) :
    ∃ w, Dhcp.Conforms (payload id) w ∧ Interface.ofWire w = some (packet id).message := by
  cases h : Dhcp.decode (payload id) with
  | error e => simp [h, Except.map] at accepted
  | ok rd =>
    have pair : rd.deviations = [] ∧ Interface.ofWire rd.msg = some (packet id).message := by
      simpa [h, Except.map] using accepted
    exact ⟨rd.msg, ⟨rd, h, rfl, pair.1⟩, pair.2⟩

/-- Both counterexample requests are conforming Ethernet DHCP payloads,
with distinct six-octet addresses. No impossible semantic input is used. -/
theorem packets_conform : ∀ id ∈ ([1, 2] : List UInt8),
    ∃ w, Dhcp.Conforms (payload id) w ∧ Interface.ofWire w = some (packet id).message := by
  intro id member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact conforming_of (by decide +kernel)

private theorem filter_shorter {α : Type} {xs : List α} {p : α → Bool}
    (h : ∃ x ∈ xs, p x = false) : (xs.filter p).length < xs.length := by
  have le := List.length_filter_le p xs
  have ne : (xs.filter p).length ≠ xs.length := by
    intro eq
    obtain ⟨x, hx, hp⟩ := h
    have := List.length_filter_eq_length_iff.mp eq x hx
    simp [hp] at this
  omega

/-- An offer replaces the client's own record or uses a spare one. -/
theorem record_bound {c : ServerConfig} {s : ServerState} {m reply : Message}
    {pool : Nat} {dest : Dest}
    (room : OfferRoom c s m) (bound : s.offers.length ≤ c.offerCapacity) :
    (recordOffer c s m reply pool dest).offers.length ≤ c.offerCapacity := by
  simp only [recordOffer, List.length_cons]
  rcases room with ⟨o, ho, hk⟩ | spare
  · have lt := filter_shorter (xs := s.offers) (p := fun old => old.key != clientKey m)
      ⟨o, ho, by simp [hk]⟩
    omega
  · have le := List.length_filter_le (fun old : Offer => old.key != clientKey m) s.offers
    omega

theorem receive_bound {c : ServerConfig} {entropy : Entropy} {s t : ServerState}
    {r : Received} (step : ServerReceive c entropy s r t)
    (bound : s.offers.length ≤ c.offerCapacity) :
    t.offers.length ≤ c.offerCapacity := by
  cases step <;> first
    | exact bound
    | exact (List.length_filter_le _ _).trans bound
    | exact record_bound (by assumption) bound

theorem probe_bound {c : ServerConfig} {entropy : Entropy} {s t : ServerState}
    {a : Dhcp.IPv4} {result : ProbeResult} (step : ServerProbe c entropy s a result t)
    (bound : s.offers.length ≤ c.offerCapacity) :
    t.offers.length ≤ c.offerCapacity := by
  cases step <;> first
    | exact bound
    | exact (List.length_filter_le _ _).trans bound
    | exact record_bound (by assumption) bound

theorem tick_bound (s : ServerState) (ms : Nat) :
    (serverTick s ms).offers.length ≤ s.offers.length := List.length_filter_le _ _

theorem transition_bound {c : ServerConfig} {entropy : Entropy} {s t : ServerState}
    {a : ServerAction} {o : ServerObservation}
    (step : ServerTransition c entropy s a o t) (h : s.offers.length ≤ c.offerCapacity) :
    t.offers.length ≤ c.offerCapacity := by
  cases step with
  | tick => exact (tick_bound _ _).trans h
  | receive received _ _ => exact receive_bound received ((tick_bound s 0).trans h)
  | probe _ _ probed => exact probe_bound probed ((tick_bound s 0).trans h)
  | _ => exact h

/-- Every finite schedule bounds provisional records, whether held or
unheld, independently of the trusted restart database and output drains. -/
theorem offers_bounded {c : ServerConfig} {entropy : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c entropy now committed unavailable actions observations s) :
    s.offers.length ≤ c.offerCapacity := by
  induction run with
  | nil => simp [serverInitial, serverTick]
  | append _ step ih => exact transition_bound step ih

/-- A client without room gets no offer record from any consumed message.
RFC 2131 section 3.1 lets the server stay silent; the client retransmits. -/
theorem full_refused {c : ServerConfig} {entropy : Entropy} {s t : ServerState}
    {r : Received} (full : ¬ OfferRoom c s r.message)
    (step : ServerReceive c entropy s r t) : ∀ o ∈ t.offers, o ∈ s.offers := by
  cases step <;> first
    | exact fun _ h => h
    | exact fun _ h => List.mem_of_mem_filter h
    | exact absurd (by assumption) full

/-- A full offer table never holds input below the engine. REQUEST and
RELEASE behind a refused DISCOVER still arrive and free their records. -/
theorem full_admits : ServerRoom config drained := by decide

/-- A full table refuses the second client, yet the first client's
retransmission replaces its own offer (RFC 2131 section 4.1). -/
theorem full_replaces :
    ¬ OfferRoom config (serverTick drained 0) (packet 2).message ∧
      OfferRoom config (serverTick drained 0) (packet 1).message := by
  unfold OfferRoom
  decide

def refused : ServerState := serverTick drained 0
def expired : ServerState := serverTick refused 60000
def resumed : ServerState := recordOffer config (serverTick expired 0)
  (packet 2).message (reply 2) 0 (destination 2)

/-- A full table consumes the second DISCOVER without an offer. The
independent timeout retires the first offer, and that exact second packet,
retransmitted by its client, then gets its reply. -/
theorem timeout_resume (entropy : Entropy) :
    ServerRun config entropy 0 [] []
      [.receive (packet 1), .drain, .receive (packet 2), .tick 60000, .receive (packet 2)]
      [.consumed, .output (some (.send ⟨reply 1, destination 1⟩)), .consumed,
        .consumed, .consumed] resumed ∧
      refused.offers.length = 1 ∧ refused.outputs = [] ∧
      resumed.offers.length = 1 ∧ resumed.outputs = [.send ⟨reply 2, destination 2⟩] := by
  have initial : ServerRun config entropy 0 [] [] [] [] {} :=
    .nil config_sound (by simp [DatabaseSound])
  have receiveFirst : ServerTransition config entropy {} (.receive (packet 1)) .consumed first :=
    .receive (.discoverOffer _ _ 0 0xc000020a _ _ _ rfl rfl rfl rfl (by decide)
      (Or.inl (by decide)) (reply_allowed _ _ _ rfl)
      (Or.inl ⟨rfl, by simp [packet]⟩) (.inr (by decide))) rfl (by decide)
  have drain : ServerTransition config entropy first .drain
      (.output (some (.send ⟨reply 1, destination 1⟩))) drained :=
    .drain _ _ [] rfl (by intro bs unavailable h; cases h)
  have refuse : ServerTransition config entropy drained (.receive (packet 2)) .consumed refused :=
    .receive (.allocationFull _ _ rfl full_replaces.1) rfl (by decide)
  have tick : ServerTransition config entropy refused (.tick 60000) .consumed expired := .tick _ _
  have receiveSecond : ServerTransition config entropy expired
      (.receive (packet 2)) .consumed resumed :=
    .receive (.discoverOffer _ _ 0 0xc000020a _ _ _ rfl rfl rfl rfl (by decide)
      (Or.inl (by decide)) (reply_allowed _ _ _ rfl)
      (Or.inl ⟨rfl, by simp [packet]⟩) (.inr (by decide))) rfl (by decide)
  exact ⟨.append (.append (.append (.append (.append initial receiveFirst) drain) refuse)
    tick) receiveSecond, by decide, rfl, by decide, rfl⟩

theorem old_outcome_rejected (entropy : Entropy) (actions : List ServerAction)
    (observations : List ServerObservation) :
    ¬ ServerRun config entropy 0 [] [] actions observations formerSecond := by
  intro run
  have bound := offers_bounded run
  change 2 ≤ 1 at bound
  omega

#print axioms former_two
#print axioms packets_conform
#print axioms offers_bounded
#print axioms full_refused
#print axioms full_admits
#print axioms full_replaces
#print axioms timeout_resume
#print axioms old_outcome_rejected

end DhcpEngineSpec.OfferCapacity
