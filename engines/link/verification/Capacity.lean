import LinkEngineSpec
import WorkCapacity
import TimerCapacity
import QueueCapacity
import WireCapacity
import ReceiveCapacity

/-! Admission reserves every mandatory effect. These are specification
checks, independent of any Rust representation. -/

namespace LinkCapacity

open LinkEngineSpec

def incoming : ArpPacket :=
  { hrd := 1, pro := 0x0800, op := 1,
    sha := Link.Examples.yMac.toList, spa := Link.Examples.yIp,
    tha := Link.Examples.xMac.toList, tpa := Link.Examples.xIp }

theorem incoming_valid : Link.Arp.WellFormed incoming ∧
    Link.Arp.isEthernetIPv4 incoming = true ∧ incoming.op = 1 ∧
    Examples.config.ipv4.contains incoming.tpa = true := by
  simp [Link.Arp.WellFormed, Link.Arp.isEthernetIPv4, Link.Arp.hrdEthernet,
    Link.Eth.etherTypeIPv4, incoming, Examples.config,
    Link.Examples.xMac, Link.Examples.yMac, Link.Examples.xIp, Link.Examples.yIp]

def response : Output :=
  .arp incoming.sha
    { incoming with
      op := 2
      sha := Examples.config.mac.toList
      spa := incoming.tpa
      tha := incoming.sha
      tpa := incoming.spa }

theorem receive_response (s : State) (hc : s.config = Examples.config)
    (hp : s.arpPending = []) :
    (receiveArp s incoming).config = Examples.config ∧
    (receiveArp s incoming).arpPending = [] ∧
    (receiveArp s incoming).out = s.out ++ [response] := by
  simp [receiveArp, incoming, hc, hp, Examples.config,
    Link.Examples.xMac, Link.Examples.yMac, Link.Examples.xIp,
    Link.Examples.yIp, emit, response]

def requests : Nat → State
  | 0 => Examples.start
  | n + 1 => receiveArp (requests n) incoming

theorem requests_shape (n : Nat) :
    (requests n).config = Examples.config ∧
    (requests n).arpPending = [] ∧
    (requests n).out.length = Examples.start.out.length + n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [requests]⟩
  | succ n ih =>
    obtain ⟨hc, hp, ho⟩ := receive_response (requests n) ih.1 ih.2.1
    exact ⟨hc, hp, by simp [requests, ho, ih.2.2, Nat.add_assoc]⟩

theorem run_append {s t u : State} {xs ys : List Action} {os ps : List (Option Output)}
    (first : Run s xs os t) (second : Run t ys ps u) :
    Run s (xs ++ ys) (os ++ ps) u :=
  Admission.Run.append first second

/-- Pending output stays within the configured bound on every attempt;
busy and backpressure do not enqueue their own indications. -/
theorem step_output_bound (s : State) (a : Action) (c : Choices)
    (before : s.out.length ≤ s.config.outputCapacity) :
    (step s a c).2.out.length ≤ (step s a c).2.config.outputCapacity := by
  cases a <;> simp only [step]
  all_goals first
  | (split_ifs with fit <;> first | exact fit.2 | exact before)
  | (simp only [effects, rawEffects]
     cases h : s.out with
     | nil => simp [h]
     | cons head tail => simp only [h, List.length_cons] at before ⊢; omega)

theorem run_output_bound {s t : State} {actions : List Action} {observations : List (Option Output)}
    (run : Run s actions observations t) (before : s.out.length ≤ s.config.outputCapacity) :
    t.out.length ≤ t.config.outputCapacity :=
  Admission.Run.invariant (fun s : State => s.out.length ≤ s.config.outputCapacity)
    (fun s a _ _ bounded ⟨c, h⟩ => by
      have next := step_output_bound s a c bounded
      rw [h] at next
      exact next) run before

theorem step_work_bound (s : State) (a : Action) (c : Choices)
    (before : workReserve s ≤ s.config.workCapacity) :
    workReserve (step s a c).2 ≤ (step s a c).2.config.workCapacity := by
  cases a <;> simp only [step]
  all_goals first
  | (split_ifs with fit <;> first | exact fit.1 | exact before)
  | (simp only [effects, rawEffects]
     cases h : s.out with
     | nil => exact before
     | cons head tail => exact before)

theorem run_work_bound {s t : State} {actions : List Action} {observations : List (Option Output)}
    (run : Run s actions observations t) (before : workReserve s ≤ s.config.workCapacity) :
    workReserve t ≤ t.config.workCapacity :=
  Admission.Run.invariant (fun s : State => workReserve s ≤ s.config.workCapacity)
    (fun s a _ _ bounded ⟨c, h⟩ => by
      have next := step_work_bound s a c bounded
      rw [h] at next
      exact next) run before

/-- The arbitrary trusted configuration does not consume runtime work;
initialization reserves only its single link-local address and cooldown keys. -/
theorem initial_work (config : Config) (c : Choices) : workReserve (initial config c) ≤ 11 := by
  unfold initial installAddress
  dsimp only
  split
  · simp [workReserve, arpReservations, nsReservations, naReservations]
  · split_ifs <;> simp_all [workReserve, arpReservations, nsReservations, naReservations,
      emit, reportAssigned, List.eraseDups_cons, alive]

theorem initial_output (config : Config) (c : Choices) : (initial config c).out.length ≤ 5 := by
  unfold initial installAddress
  dsimp only
  split
  · simp
  · split_ifs <;> simp_all [emit, reportAssigned, alive]
    all_goals
      change 4 < 5
      decide

theorem initial_config (config : Config) (c : Choices) : (initial config c).config = config := by
  unfold initial installAddress
  dsimp only
  split
  · rfl
  · split_ifs <;> simp [emit, reportAssigned]

theorem initial_bounds (config : Config) (c : Choices) (valid : config.Valid) :
    workReserve (initial config c) ≤ (initial config c).config.workCapacity ∧
      (initial config c).out.length ≤ (initial config c).config.outputCapacity := by
  rcases valid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, work, output, _⟩
  rw [initial_config]
  have hw := initial_work config c
  have ho := initial_output config c
  omega

/-- Draining visits the whole finite output prefix in order and always
finishes. The busy and blocked admission results never consume queue space. -/
theorem drain_all (s : State) (outputs : List Output) (c : Choices) :
    Run { s with out := outputs } (List.replicate outputs.length .drain)
      (outputs.map some) { s with out := [] } :=
  Admission.Run.drain (step := Transition) (fun out => { s with out }) Action.drain some
    (fun _ _ => ⟨c, rfl⟩) outputs

/-- A drained admitted state can run every due timer completely. The
premises describe current storage and queues, not the tick's future result. -/
theorem tick_after_drain (s : State) (c : Choices)
    (work : workReserve s ≤ s.config.workCapacity)
    (output : s.config.workCapacity ≤ s.config.outputCapacity)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    step { s with out := [] } .tick c = (none, tick { s with out := [] } c) := by
  let drained := { s with out := [] }
  obtain ⟨config, reserve⟩ := LinkWorkCapacity.tick_storage drained c
  have count := LinkTimerCapacity.tick_out drained c queues positive
  have fit : workReserve (tick drained c) ≤ (tick drained c).config.workCapacity ∧
      (tick drained c).out.length ≤ (tick drained c).config.outputCapacity := by
    rw [config]
    constructor
    · exact reserve.trans work
    · change (tick drained c).out.length ≤ s.config.outputCapacity
      change (tick drained c).out.length ≤ 0 + workReserve s at count
      omega
  change step drained .tick c = (none, tick drained c)
  simp only [step, effects, rawEffects]
  exact ite_eq_left fit

theorem drain_then_tick (s : State) (c : Choices)
    (work : workReserve s ≤ s.config.workCapacity)
    (output : s.config.workCapacity ≤ s.config.outputCapacity)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    Run s (List.replicate s.out.length .drain ++ [.tick])
      (s.out.map some ++ [none]) (tick { s with out := [] } c) := by
  exact run_append (drain_all s s.out c)
    (.cons ⟨c, tick_after_drain s c work output queues positive⟩ (.nil _))

#print axioms drain_then_tick

theorem reachable_resources {s t : State} {actions : List Action}
    {observations : List (Option Output)} (start : Initial s) (run : Run s actions observations t) :
    workReserve t ≤ t.config.workCapacity ∧ t.out.length ≤ t.config.outputCapacity ∧
      t.config.workCapacity + 4 * 8191 + t.config.queueCapacity + 5 ≤ t.config.outputCapacity ∧
      LinkQueueCapacity.Queues t ∧ 0 < t.config.queueCapacity := by
  obtain ⟨config, choices, valid, initialState⟩ := start
  have configEq : s.config = config := by rw [initialState, initial_config]
  have bounds : workReserve s ≤ s.config.workCapacity ∧ s.out.length ≤ s.config.outputCapacity := by
    rw [initialState]
    exact initial_bounds config choices valid
  have safe := LinkQueueCapacity.run_safe run
  have work := run_work_bound run bounds.1
  rcases valid with ⟨_, _, _, _, _, _, positive, _, _, _, _, _, _, enough, _⟩
  have initialPositive : 0 < s.config.queueCapacity := by simpa only [configEq] using positive
  have initialQueues : LinkQueueCapacity.Queues s := by
    rw [initialState]
    exact LinkQueueCapacity.initial_queues config choices
  have queues := safe.queues initialPositive initialQueues
  have currentPositive : 0 < t.config.queueCapacity := by
    rw [safe.queueCapacity, configEq]
    exact positive
  have output : t.config.workCapacity + 4 * 8191 + t.config.queueCapacity + 5 ≤ t.config.outputCapacity := by
    rw [safe.workCapacity, safe.outputCapacity, safe.queueCapacity, configEq]
    exact enough
  exact ⟨work, run_output_bound run bounds.2, output, queues, currentPositive⟩

/-- Every reachable state can drain and then perform the complete next
tick. No hypothesis assumes that the future timer effects fit. -/
theorem reachable_drain_then_tick {s t : State} {actions : List Action}
    {observations : List (Option Output)} (start : Initial s)
    (run : Run s actions observations t) (c : Choices) :
    Run t (List.replicate t.out.length .drain ++ [.tick])
      (t.out.map some ++ [none]) (tick { t with out := [] } c) := by
  obtain ⟨work, _, output, queues, positive⟩ := reachable_resources start run
  exact drain_then_tick t c work (by omega) queues positive

#print axioms reachable_drain_then_tick

/-- Once the complete incoming ND work fits, output draining always
admits the packet's full mandatory effects. The wire witness supplies the
option-count bound; arbitrary semantic messages are not narrowed. -/
theorem nd_after_drain (s : State) (c : Choices)
    {layer : Link.Nd.Ipv6Layer} {wire : Bytes} {ip : IpFields} {message : NdMessage} {authenticated : Bool}
    (delivered : Interface.NdDelivers (Interface.receiverOf s) layer wire ip message authenticated)
    (work : workReserve s ≤ s.config.workCapacity)
    (budget : s.config.workCapacity + 4 * 8191 + s.config.queueCapacity + 5 ≤ s.config.outputCapacity)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity)
    (admission : workReserve (receiveNd { s with out := [] } ip message authenticated c) ≤ s.config.workCapacity) :
    step { s with out := [] } (.nd ip message authenticated) c =
      (none, receiveNd { s with out := [] } ip message authenticated c) := by
  let drained := { s with out := [] }
  have options := LinkWireCapacity.delivered_options delivered
  have count := LinkReceiveCapacity.receiveNd_out drained ip message authenticated c queues positive
  have frame := LinkQueueCapacity.receiveNd_safe drained ip message authenticated c
  have fit : workReserve (receiveNd drained ip message authenticated c) ≤
      (receiveNd drained ip message authenticated c).config.workCapacity ∧
      (receiveNd drained ip message authenticated c).out.length ≤
        (receiveNd drained ip message authenticated c).config.outputCapacity := by
    constructor
    · rw [frame.workCapacity]
      exact admission
    · rw [frame.outputCapacity]
      change (receiveNd drained ip message authenticated c).out.length ≤ s.config.outputCapacity
      change (receiveNd drained ip message authenticated c).out.length ≤
        0 + workReserve s + 4 * message.options.length + s.config.queueCapacity + 5 at count
      omega
  change step drained (.nd ip message authenticated) c = (none, receiveNd drained ip message authenticated c)
  simp only [step]
  rw [effects_eq_raw _ _ _ (show workReserve (rawEffects drained
    (.nd ip message authenticated) c).2 ≤
    (rawEffects drained (.nd ip message authenticated) c).2.config.workCapacity from fit.1)]
  simp only [rawEffects]
  exact ite_eq_left fit

theorem arp_after_drain (s : State) (p : ArpPacket) (c : Choices)
    (work : workReserve s ≤ s.config.workCapacity)
    (budget : s.config.workCapacity + 1 ≤ s.config.outputCapacity)
    (admission : workReserve (receiveArp { s with out := [] } p) ≤ s.config.workCapacity) :
    step { s with out := [] } (.arp p) c = (none, receiveArp { s with out := [] } p) := by
  let drained := { s with out := [] }
  have count := LinkReceiveCapacity.receiveArp_out drained p
  have frame := LinkQueueCapacity.receiveArp_safe drained p
  have pending : s.arpPending.length ≤ workReserve s := by unfold workReserve; omega
  have fit : workReserve (receiveArp drained p) ≤ (receiveArp drained p).config.workCapacity ∧
      (receiveArp drained p).out.length ≤ (receiveArp drained p).config.outputCapacity := by
    constructor
    · rw [frame.workCapacity]
      exact admission
    · rw [frame.outputCapacity]
      change (receiveArp drained p).out.length ≤ s.config.outputCapacity
      change (receiveArp drained p).out.length ≤ 0 + s.arpPending.length + 1 at count
      omega
  change step drained (.arp p) c = (none, receiveArp drained p)
  simp only [step]
  rw [effects_eq_raw _ _ _ (show workReserve (rawEffects drained (.arp p) c).2 ≤
    (rawEffects drained (.arp p) c).2.config.workCapacity from fit.1)]
  simp only [rawEffects]
  exact ite_eq_left fit

/-- Reachable wire ND needs only enough work storage at admission;
the configured output reserve guarantees progress after finite drains. -/
theorem reachable_nd_drain_then_receive {s t : State} {actions : List Action}
    {observations : List (Option Output)} (start : Initial s) (run : Run s actions observations t)
    (c : Choices) {layer : Link.Nd.Ipv6Layer} {wire : Bytes} {ip : IpFields}
    {message : NdMessage} {authenticated : Bool}
    (delivered : Interface.NdDelivers (Interface.receiverOf t) layer wire ip message authenticated)
    (admission : workReserve (receiveNd { t with out := [] } ip message authenticated c) ≤ t.config.workCapacity) :
    Run t (List.replicate t.out.length .drain ++ [.nd ip message authenticated])
      (t.out.map some ++ [none]) (receiveNd { t with out := [] } ip message authenticated c) := by
  obtain ⟨work, _, budget, queues, positive⟩ := reachable_resources start run
  exact run_append (drain_all t t.out c)
    (.cons ⟨c, nd_after_drain t c delivered work budget queues positive admission⟩ (.nil _))

theorem reachable_arp_drain_then_receive {s t : State} {actions : List Action}
    {observations : List (Option Output)} (start : Initial s) (run : Run s actions observations t)
    (p : ArpPacket) (c : Choices)
    (admission : workReserve (receiveArp { t with out := [] } p) ≤ t.config.workCapacity) :
    Run t (List.replicate t.out.length .drain ++ [.arp p])
      (t.out.map some ++ [none]) (receiveArp { t with out := [] } p) := by
  obtain ⟨work, _, budget, _, _⟩ := reachable_resources start run
  exact run_append (drain_all t t.out c)
    (.cons ⟨c, arp_after_drain t p c work (by omega) admission⟩ (.nil _))

#print axioms reachable_nd_drain_then_receive
#print axioms reachable_arp_drain_then_receive

#print axioms run_output_bound

/-- The old no-drain flood can no longer consume every request and finish
with the former unbounded output list. -/
theorem old_flood_rejected :
    ¬ Run Examples.start
      (List.replicate (Examples.config.outputCapacity + 1) (.arp incoming))
      (List.replicate (Examples.config.outputCapacity + 1) none)
      (requests (Examples.config.outputCapacity + 1)) := by
  intro run
  have bounded := run_output_bound run (by decide)
  obtain ⟨config, _, length⟩ := requests_shape (Examples.config.outputCapacity + 1)
  rw [config] at bounded
  omega

def drainedStart : State := { Examples.start with out := [] }

def queueState (n : Nat) : State :=
  { receiveArp drainedStart incoming with out := List.replicate n response }

theorem queue_effects (n : Nat) (c : Choices) :
    effects (queueState n) (.arp incoming) c = (none, queueState (n + 1)) := by
  rw [effects_eq_raw _ _ _ (show workReserve (rawEffects (queueState n) (.arp incoming) c).2 ≤
    (rawEffects (queueState n) (.arp incoming) c).2.config.workCapacity by
      change workReserve (queueState 0) ≤ (queueState 0).config.workCapacity
      decide)]
  change (none, { queueState 0 with out := List.replicate n response ++ [response] }) =
    (none, { queueState 0 with out := List.replicate (n + 1) response })
  rw [List.replicate_succ']

theorem queue_room (n : Nat) : workReserve (queueState n) ≤ (queueState n).config.workCapacity := by
  change workReserve (queueState 0) ≤ (queueState 0).config.workCapacity
  decide

theorem queue_admitted (n : Nat) (room : n < Examples.config.outputCapacity) (c : Choices) :
    step (queueState n) (.arp incoming) c = (none, queueState (n + 1)) := by
  have fit : workReserve (queueState (n + 1)) ≤ (queueState (n + 1)).config.workCapacity ∧
      (queueState (n + 1)).out.length ≤ (queueState (n + 1)).config.outputCapacity := by
    refine ⟨queue_room _, ?_⟩
    have cfg : (receiveArp drainedStart incoming).config = Examples.config :=
      (receive_response drainedStart rfl rfl).1
    simpa only [queueState, List.length_replicate, cfg, Nat.succ_eq_add_one] using Nat.succ_le_of_lt room
  simp [step, queue_effects, fit]

theorem queue_blocked (c : Choices) :
    step (queueState Examples.config.outputCapacity) (.arp incoming) c =
      (some .blocked, queueState Examples.config.outputCapacity) := by
  have full : ¬ (workReserve (queueState (Examples.config.outputCapacity + 1)) ≤
      (queueState (Examples.config.outputCapacity + 1)).config.workCapacity ∧
      (queueState (Examples.config.outputCapacity + 1)).out.length ≤
        (queueState (Examples.config.outputCapacity + 1)).config.outputCapacity) := by
    intro h
    have length := h.2
    simp only [queueState, List.length_replicate] at length
    change Examples.config.outputCapacity + 1 ≤ Examples.config.outputCapacity at length
    omega
  simp [step, queue_effects, full, Action.trusted]
  simp only [queueState, List.length_replicate]
  change Examples.config.outputCapacity < Examples.config.outputCapacity + 1
  omega

theorem queue_drain (n : Nat) (c : Choices) :
    step (queueState (n + 1)) .drain c = (some response, queueState n) := by
  simp only [step, effects, rawEffects, queueState, List.replicate_succ]

/-- Start by draining the initial membership notifications. The targeted
request is accepted, answered, and its reply drained in order. -/
example : Run Examples.start
    [.drain, .drain, .drain, .arp incoming, .drain]
    [some (.listen Link.Nd.allNodes), some (.join Link.Nd.allNodes),
     some (.listen (Link.Nd.solicitedNode Examples.localAddress)), none, some response]
    (queueState 0) := by
  apply Admission.Run.cons (s' := { Examples.start with out := Examples.start.out.drop 1 })
  · exact ⟨Examples.choices, by decide⟩
  apply Admission.Run.cons (s' := { Examples.start with out := Examples.start.out.drop 2 })
  · exact ⟨Examples.choices, by decide⟩
  apply Admission.Run.cons (s' := drainedStart)
  · exact ⟨Examples.choices, by decide⟩
  apply Admission.Run.cons (s' := queueState 1)
  · exact ⟨Examples.choices, by decide⟩
  exact .cons ⟨Examples.choices, by decide⟩ (.nil _)

theorem queue_prefix (n : Nat) (room : n ≤ Examples.config.outputCapacity) :
    Run (queueState 0) (List.replicate n (.arp incoming)) (List.replicate n none) (queueState n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ', List.replicate_succ']
    exact run_append (ih (by omega))
      (.cons ⟨Examples.choices, queue_admitted n (by omega) _⟩ (.nil _))

/-- Backpressure consumes no request. Draining one reply makes room for
the retained request's complete mandatory reply. -/
example : Run (queueState Examples.config.outputCapacity) [.arp incoming, .drain, .arp incoming]
    [some .blocked, some response, none] (queueState Examples.config.outputCapacity) := by
  apply Admission.Run.cons (s' := queueState Examples.config.outputCapacity)
  · exact ⟨Examples.choices, queue_blocked _⟩
  apply Admission.Run.cons (s' := queueState (Examples.config.outputCapacity - 1))
  · exact ⟨Examples.choices, queue_drain (Examples.config.outputCapacity - 1) _⟩
  exact .cons ⟨Examples.choices, queue_admitted (Examples.config.outputCapacity - 1) (by decide) _⟩ (.nil _)

#print axioms old_flood_rejected
#print axioms queue_prefix

/-- An admission refusal returns immediately without storing a refusal in
the full queue or consuming the attempted action. -/
theorem step_overflow (s : State) (a : Action) (c : Choices) (notDrain : a ≠ .drain)
    (full : (effects s a c).2.config.outputCapacity < (effects s a c).2.out.length) :
    step s a c = (some (if a.trusted then .busy else .blocked), s) := by
  have unavailable : ¬ (workReserve (effects s a c).2 ≤ (effects s a c).2.config.workCapacity ∧
      (effects s a c).2.out.length ≤ (effects s a c).2.config.outputCapacity) := by
    intro fit
    omega
  have outputUnavailable : ¬ (effects s a c).2.out.length ≤
      (effects s a c).2.config.outputCapacity := by omega
  cases a <;> first
  | exact False.elim (notDrain rfl)
  | simp only [step, ite_eq_right unavailable, ite_eq_right outputUnavailable]

theorem trusted_full_busy (c : Choices) :
    step (queueState Examples.config.outputCapacity) (.send6 Examples.data6) c =
      (some .busy, queueState Examples.config.outputCapacity) := by
  have full : (effects (queueState Examples.config.outputCapacity) (.send6 Examples.data6) c).2.config.outputCapacity <
      (effects (queueState Examples.config.outputCapacity) (.send6 Examples.data6) c).2.out.length := by
    change Examples.config.outputCapacity <
      (List.replicate Examples.config.outputCapacity response ++ [Output.invalidSource Examples.data6]).length
    simp
  exact step_overflow _ _ c (by decide) full

example : Run (queueState Examples.config.outputCapacity) [.send6 Examples.data6]
    [some .busy] (queueState Examples.config.outputCapacity) :=
  .cons ⟨Examples.choices, trusted_full_busy _⟩ (.nil _)

def dadOutput : Output := .ipv6
  (Link.Nd.multicastMac (Link.Nd.solicitedNode Examples.localAddress))
  (dadPacket Examples.localAddress)

def routerSolicitationOutput : Output := .ipv6 (Link.Nd.multicastMac Link.Nd.allRouters)
  { source := unspecified, destination := Link.Nd.allRouters,
    content := .nd { body := .rs, options := [] } }

def timerState (n : Nat) : State := {
  config := Examples.config, reachableTime := 15000,
  arp := [{ spa := incoming.spa, sha := incoming.sha, expires := 60000 }],
  addresses := [{
    address := Examples.localAddress, autoconfigured := true,
    hardwareDerived := true, prefixLength := 64 }],
  out := List.replicate n response }

theorem queue_timer_state (n : Nat) : queueState n = timerState n := by rfl

/-- This tick needs three outputs, so a single free slot is insufficient:
membership reporting, DAD solicitation, and router solicitation all remain. -/
theorem queue_tick_outputs (n : Nat) :
    (tick (queueState n) Examples.choices).out = List.replicate n response ++
      [.join (Link.Nd.solicitedNode Examples.localAddress), dadOutput, routerSolicitationOutput] := by
  rw [queue_timer_state]
  let first := { timerState n with now := 1 }
  have cached : expireCaches (expireHistory { timerState n with now := (timerState n).now + 1 }) = first := by rfl
  have expired : expireAddress first Examples.localAddress = first := by rfl
  let afterDad := { first with
    addresses := [{
      address := Examples.localAddress, autoconfigured := true, hardwareDerived := true,
      prefixLength := 64, dadSent := 1, dadDue := 1001, joined := true }],
    lastNs := [(Examples.localAddress, 1)],
    out := (List.replicate n response ++ [Output.join (Link.Nd.solicitedNode Examples.localAddress)]) ++ [dadOutput] }
  have dad : serviceDad first Examples.localAddress = afterDad := by rfl
  let afterRs := { afterDad with
    rsSent := 1, rsDue := 4001, out := afterDad.out ++ [routerSolicitationOutput] }
  have rs : serviceRs afterDad = afterRs := by rfl
  have arpEmpty : first.arpPending = [] := rfl
  have enabled : first.ipv6Enabled = true := rfl
  have randomized : ¬ first.randomizeAt ≤ first.now := by change ¬ 7200000 ≤ 1; decide
  have addresses : first.addresses = [{
    address := Examples.localAddress, autoconfigured := true, hardwareDerived := true, prefixLength := 64 }] := rfl
  have neighbors : afterDad.neighbors = [] := rfl
  have delayed : afterRs.delayed = [] := rfl
  have announcements : afterRs.announcements = [] := rfl
  simp only [tick, cached, arpEmpty, enabled, randomized, addresses, neighbors, delayed, announcements,
    List.foldl_nil, List.foldl_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true,
    ite_false, expired, dad, rs]
  simp only [afterRs, afterDad, List.append_assoc, List.cons_append, List.nil_append]

theorem queue_tick_blocked : step (queueState Examples.config.outputCapacity) .tick Examples.choices =
    (some .blocked, queueState Examples.config.outputCapacity) := by
  apply step_overflow _ _ _ (by decide)
  simp only [effects, rawEffects, (LinkWorkCapacity.tick_storage _ _).1, queue_tick_outputs,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  change Examples.config.outputCapacity < Examples.config.outputCapacity + 3
  omega

example : Run (queueState Examples.config.outputCapacity) [.tick] [some .blocked]
    (queueState Examples.config.outputCapacity) :=
  .cons ⟨Examples.choices, queue_tick_blocked⟩ (.nil _)

example : ¬ Run (queueState Examples.config.outputCapacity) [.tick] [none]
    (tick (queueState Examples.config.outputCapacity) Examples.choices) := by
  intro run
  have bounded := run_output_bound run (by simp [queueState, List.length_replicate]; decide)
  rw [(LinkWorkCapacity.tick_storage _ _).1, queue_tick_outputs] at bounded
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at bounded
  change Examples.config.outputCapacity + 3 ≤ Examples.config.outputCapacity at bounded
  omega

/-- Draining the whole queue admits all three mandatory timer effects,
and preserves the resulting clock, address and solicitation state. -/
example : Run (queueState Examples.config.outputCapacity)
    (List.replicate Examples.config.outputCapacity .drain ++ [.tick])
    ((List.replicate Examples.config.outputCapacity response).map some ++ [none])
    (tick (queueState 0) Examples.choices) := by
  have schedule := drain_then_tick (queueState Examples.config.outputCapacity) Examples.choices
    (queue_room _) (by decide) (by intro n member; cases member) (by decide)
  simpa only [queueState, List.length_replicate, List.replicate_zero] using schedule

/-- A shorter current timer does not erase history needed by a later RA
with a longer legal RetransTimer (RFC 4861 sections 4.2 and 7.3.3). -/
example : (expireHistory { Examples.start with
    now := 1000, lastNs := [(Examples.peer, 0)] }).lastNs = [(Examples.peer, 0)] ∧
    nsAllowed { expireHistory { Examples.start with
      now := 1000,
      lastNs := [(Examples.peer, 0)] } with retransTimer := 100001 } Examples.peer = false := by decide

example : (expireHistory { Examples.start with
    now := 4294967295, lastArp := [(Link.Examples.yIp, 0)], lastNs := [(Examples.peer, 0)] }).lastArp = [] ∧
    (expireHistory { Examples.start with
      now := 4294967295,
      lastNs := [(Examples.peer, 0)] }).lastNs = [] := by decide

theorem find_filter_kept {α : Type} (xs : List α) (select keep : α → Bool) (entry : α)
    (found : xs.find? select = some entry) (retained : keep entry = true) :
    (xs.filter keep).find? select = some entry := by
  induction xs with
  | nil => cases found
  | cons head tail ih =>
    by_cases selected : select head = true
    · have same : head = entry := by simpa [selected] using found
      subst head
      simp [retained, selected]
    · have rest : tail.find? select = some entry := by simpa [selected] using found
      have after := ih rest
      cases kept : keep head <;> simp [kept, selected, after]

/-- RFC 4861 sections 4.2 and 7.3.3: pruning history cannot permit an NS
which a future wire-valid RetransTimer still forbids. -/
theorem ns_cooldown_preserved (s : State) (address : Ip6) (timer : Nat)
    (wire : timer ≤ 4294967295)
    (blocked : nsAllowed { s with retransTimer := timer } address = false) :
    nsAllowed { expireHistory s with retransTimer := timer } address = false := by
  cases found : s.lastNs.find? (fun old => old.1 == address) with
  | none => simp [nsAllowed, found] at blocked
  | some entry =>
    obtain ⟨key, time⟩ := entry
    have waiting : s.now < time + timer := by
      have notReady : ¬ time + timer ≤ s.now := by simpa [nsAllowed, found] using blocked
      omega
    have horizon : timer ≤ max 4294967295 s.retransTimer :=
      wire.trans (Nat.le_max_left _ _)
    have kept : (expireHistory s).lastNs.find? (fun old => old.1 == address) = some (key, time) := by
      apply find_filter_kept _ _ _ _ found
      change decide (s.now < time + max 4294967295 s.retransTimer) = true
      simp only [decide_eq_true_eq]
      omega
    have sameNow : (expireHistory s).now = s.now := rfl
    simpa only [nsAllowed, kept, found, sameNow] using blocked

/-- RFC 4861 section 7.2.6: a still-live unsolicited-NA cooldown keeps
the same first matching timestamp after history collection. -/
theorem na_cooldown_preserved (s : State) (address key : Ip6) (time timer : Nat)
    (wire : timer ≤ 4294967295)
    (found : s.lastNa.find? (fun old => old.1 == address) = some (key, time))
    (waiting : s.now < time + 1000 * timer) :
    (expireHistory s).lastNa.find? (fun old => old.1 == address) = some (key, time) := by
  apply find_filter_kept _ _ _ _ found
  change decide (s.now < time + 1000 * max 4294967295 s.retransTimer) = true
  simp only [decide_eq_true_eq]
  have horizon := wire.trans (Nat.le_max_left 4294967295 s.retransTimer)
  omega

/-- RFC 1122 section 2.3.2.1: expiration preserves the one-second ARP
flood limit independently of cache deletion. -/
theorem arp_cooldown_preserved (s : State) (address : Bytes)
    (blocked : arpAllowed s address = false) : arpAllowed (expireHistory s) address = false := by
  cases found : s.lastArp.find? (fun old => old.1 == address) with
  | none => simp [arpAllowed, found] at blocked
  | some entry =>
    obtain ⟨key, time⟩ := entry
    have waiting : s.now < time + s.config.arpRequestInterval := by
      have notReady : ¬ time + s.config.arpRequestInterval ≤ s.now := by simpa [arpAllowed, found] using blocked
      omega
    have kept : (expireHistory s).lastArp.find? (fun old => old.1 == address) = some (key, time) := by
      apply find_filter_kept _ _ _ _ found
      simpa only [decide_eq_true_eq] using waiting
    have sameNow : (expireHistory s).now = s.now := rfl
    have sameConfig : (expireHistory s).config = s.config := rfl
    simpa only [arpAllowed, kept, found, sameNow, sameConfig] using blocked

#print axioms ns_cooldown_preserved
#print axioms na_cooldown_preserved
#print axioms arp_cooldown_preserved

/-- Removed addresses leave no pending announcement rows, while cooldown
history remains until it can safely expire (RFC 4861 section 7.2.6). -/
example : (removeAddress { Examples.start with
      announcements := [{ target := Examples.localAddress, override := true }],
      lastNa := [(Examples.localAddress, 0)] } Examples.localAddress).announcements = [] ∧
    (removeAddress { Examples.start with
      announcements := [{ target := Examples.localAddress, override := true }],
      lastNa := [(Examples.localAddress, 0)] } Examples.localAddress).lastNa = [(Examples.localAddress, 0)] := by decide

/-! RFC-permitted table limits preserve existing information and mandatory
updates while refusing only new global SLAAC creation at its own limit. -/

namespace Tables

def config : Config := { Examples.config with
  routerCapacity := 2, prefixCapacity := 1, slaacCapacity := 1 }

def start : State := initial config Examples.choices

example : Initial start := ⟨config, Examples.choices, by
  simp [Config.Valid, config, Examples.config, Link.Examples.xMac, Link.Examples.xIp], rfl⟩

def first : PrefixInfo := { Examples.prefixInfo with autonomous := true }

def second : PrefixInfo := { first with
  prefixAddr := #v[0x20, 1, 0x0D, 0xB8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }

def prefixFull : State := onLinkPrefix start first

/-- RFC 4861 section 5.3 permits prefix collection under storage pressure.
The new prefix is retained; no unbounded append or address deletion occurs. -/
example : prefixFull.prefixes.length = 1 ∧
    (onLinkPrefix prefixFull second).prefixes =
      [{ address := second.prefixAddr, length := 64, expires := some 60000 }] ∧
    (onLinkPrefix prefixFull second).addresses = start.addresses := by decide

example : (onLinkPrefix prefixFull { first with onLink := false }).prefixes =
    prefixFull.prefixes := by decide

/-- Refreshing an existing prefix at capacity is accepted without discarding
it; the zero lifetime still withdraws it (RFC 4861 section 6.3.4). -/
example : (onLinkPrefix prefixFull { first with validLifetime := .seconds 120 }).prefixes =
      [{ address := first.prefixAddr, length := 64, expires := some 120000 }] ∧
    (onLinkPrefix prefixFull { first with validLifetime := .seconds 0 }).prefixes = [] := by decide

theorem prefix_bound (s : State) (p : PrefixInfo)
    (before : s.prefixes.length ≤ s.config.prefixCapacity) :
    (onLinkPrefix s p).prefixes.length ≤ s.config.prefixCapacity := by
  unfold onLinkPrefix
  split
  · exact before
  · dsimp only
    split
    · simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil]
      omega
    · exact (List.length_filter_le _ _).trans before

def globalFull : State := autonomousPrefix start first false false Examples.choices

/-- RFC 8981 section 4's creation limit admits the first global address and
rejects further creation while preserving link-local and existing addresses. -/
example : globalFull.addresses.length = 2 ∧
    autonomousPrefix globalFull second false false Examples.choices = globalFull := by decide

/-- RFC 4862 section 5.5.3 updates remain mandatory when creation is full. -/
example : (autonomousPrefix globalFull { first with validLifetime := .seconds 120 }
    false false Examples.choices).addresses.any
      (fun a => a.address == makeAddress start first.prefixAddr && a.validUntil == some 120000)
      = true := by decide

def withManual : State := { start with addresses := start.addresses ++
  [{ address := makeAddress start second.prefixAddr, status := .preferred }] }

example : (autonomousPrefix withManual first false false Examples.choices).addresses.length = 3 ∧
    (autonomousPrefix withManual first false false Examples.choices).addresses.any
      (fun a => a.address == makeAddress start second.prefixAddr && !a.autoconfigured) = true := by decide

def routerTwo : Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
def routerThree : Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
def routersFull : State := { start with routers :=
  [{ address := Examples.peer, expires := 60000 }, { address := routerTwo, expires := 60000 }] }
def advertisement : NdMessage := ⟨.ra none false false 120 none none, []⟩
def routerIp (source : Ip6) : IpFields := ⟨source, Link.Nd.allNodes, 255, [], 0, none⟩

example : (receiveRa start (routerIp routerThree) advertisement none false false 120
    none none false Examples.choices).routers =
    [{ address := routerThree, expires := 120000 }] := by decide

/-- At least two default routers are retained. A full list may refuse a new
router but still refreshes a retained router (RFC 4861 sections 5.3 and 6.3.4). -/
example : (receiveRa routersFull (routerIp routerThree) advertisement none false false 120
    none none false Examples.choices).routers = routersFull.routers ∧
    (receiveRa routersFull (routerIp Examples.peer) advertisement none false false 120
      none none false Examples.choices).routers =
      [{ address := Examples.peer, expires := 120000 }, { address := routerTwo, expires := 60000 }] := by decide

def addressed : NdMessage :=
  { advertisement with options := [.sourceLinkAddr Link.Examples.yMac.toList] }

/-- RFC 4861 sections 5.3 and 6.3.4: the Default Router List and the
Neighbor Cache are separate. A router the full list refuses still gets a
STALE neighbor entry with IsRouter set that this host has not used, when
the cache has room, as an admitted router does. -/
example : (receiveRa routersFull (routerIp routerThree) addressed none false false 120
    none none false Examples.choices).neighbors.map
      (fun n => (n.address, n.nud, n.isRouter, n.lastUsed)) =
      routersFull.neighbors.map (fun n => (n.address, n.nud, n.isRouter, n.lastUsed)) ++
        [(routerThree, Nud.stale, true, (none : Option Nat))] := by decide

example : (receiveRa start (routerIp routerThree) addressed none false false 120
      none none false Examples.choices).neighbors.map
        (fun n => (n.address, n.nud, n.isRouter, n.lastUsed)) =
      start.neighbors.map (fun n => (n.address, n.nud, n.isRouter, n.lastUsed)) ++
        [(routerThree, Nud.stale, true, (none : Option Nat))] := by decide

def retiring : NdMessage :=
  { addressed with body := .ra none false false 0 none none }

/-- A source advertising Router Lifetime zero stays out of the Default
Router List but still gets the same neighbor entry. -/
example : (receiveRa start (routerIp routerThree) retiring none false false 0
      none none false Examples.choices).neighbors.map
        (fun n => (n.address, n.nud, n.isRouter, n.lastUsed)) =
      start.neighbors.map (fun n => (n.address, n.nud, n.isRouter, n.lastUsed)) ++
        [(routerThree, Nud.stale, true, (none : Option Nat))] := by decide

example : (receiveRa start (routerIp routerThree) retiring none false false 0
      none none false Examples.choices).routers.isEmpty = true := by decide

/-- The same zero-lifetime advertisement is admitted by the whole step:
the new row fits the example host's work budget. -/
example : (step start (.nd (routerIp routerThree) retiring false) Examples.choices).2.neighbors.map
    (fun n => (n.address, n.nud, n.isRouter)) =
    start.neighbors.map (fun n => (n.address, n.nud, n.isRouter)) ++
      [(routerThree, .stale, true)] := by decide

def firstRa : NdMessage := { advertisement with options := [.prefixInfo first] }
def secondRa : NdMessage := { advertisement with options := [.prefixInfo second] }
def afterFirst : State := receiveNd start (routerIp Examples.peer) firstRa false Examples.choices
def afterSecond : State := receiveNd afterFirst (routerIp routerTwo) secondRa false Examples.choices
def afterThird : State := receiveNd afterSecond (routerIp routerThree) advertisement false Examples.choices

/-- A finite input schedule fills the global-address and prefix budgets,
then the router budget. Further advertisements preserve admitted addresses
while the permitted prefix replacement and router refusal take effect. -/
example : Run start
    [.nd (routerIp Examples.peer) firstRa false, .nd (routerIp routerTwo) secondRa false,
     .nd (routerIp routerThree) advertisement false]
    [none, none, none] afterThird := by
  apply Admission.Run.cons (s' := afterFirst)
  · exact ⟨Examples.choices, by decide⟩
  apply Admission.Run.cons (s' := afterSecond)
  · exact ⟨Examples.choices, by decide⟩
  exact .cons ⟨Examples.choices, by decide⟩ (.nil _)

example : afterThird.routers.length = 2 ∧ afterThird.prefixes.length = 1 ∧
    afterThird.addresses.length = 2 ∧
    afterThird.addresses.any (fun a => a.address == makeAddress start first.prefixAddr) = true := by decide

/-- The former unbounded append outcomes are rejected in this execution. -/
example : (step afterFirst (.nd (routerIp routerTwo) secondRa false) Examples.choices).2.addresses.length ≠ 3 ∧
    (step afterSecond (.nd (routerIp routerThree) advertisement false) Examples.choices).2.routers.length ≠ 3 := by decide

def formerAddressAppend : State := { afterSecond with addresses := afterSecond.addresses ++
  [{ address := makeAddress start second.prefixAddr, autoconfigured := true, prefixLength := 64 }] }

example : ¬ Run afterFirst [.nd (routerIp routerTwo) secondRa false] [none] formerAddressAppend := by
  intro run
  cases run with
  | cons head tail =>
    cases tail
    obtain ⟨c, h⟩ := head
    have raw : rawEffects afterFirst (.nd (routerIp routerTwo) secondRa false) c =
        (none, afterSecond) := by
      have room : ¬ afterFirst.routers.length ≥ afterFirst.config.routerCapacity := by decide
      have available : afterFirst.routers.length < afterFirst.config.routerCapacity := by decide
      have fresh : afterFirst.routers.any (fun r => r.address == routerTwo) = false := by decide
      have empty : afterFirst.neighbors = [] := by decide
      have full : (afterFirst.addresses.filter fun a => a.autoconfigured &&
          !Link.Nd.isLinkLocal a.address).length ≥ afterFirst.config.slaacCapacity := by decide
      have addresses (s : State) (p : PrefixInfo) : (onLinkPrefix s p).addresses = s.addresses := by
        unfold onLinkPrefix
        split <;> rfl
      have configuration (s : State) (p : PrefixInfo) : (onLinkPrefix s p).config = s.config := by
        unfold onLinkPrefix
        split <;> rfl
      simp [afterSecond, rawEffects, receiveNd, receiveRa, sourceMac, secondRa, advertisement,
        routerIp, room, available, fresh, neighbor, empty, raOption, autonomousPrefix, addresses,
        configuration, full]
    have fit : workReserve afterSecond ≤ afterSecond.config.workCapacity ∧
        afterSecond.out.length ≤ afterSecond.config.outputCapacity := by decide
    have actual : effects afterFirst (.nd (routerIp routerTwo) secondRa false) c =
        (none, afterSecond) := by
      rw [effects_eq_raw _ _ _ (by rw [raw]; exact fit.1)]
      exact raw
    have fixed : step afterFirst (.nd (routerIp routerTwo) secondRa false) c =
        (none, afterSecond) := by simp [step, actual, fit]
    have length := congrArg (fun result => result.2.addresses.length) (fixed.symm.trans h)
    have good : afterSecond.addresses.length = 2 := by decide
    simp only [formerAddressAppend, List.length_append, List.length_cons, List.length_nil, good] at length
    omega

end Tables

#print axioms Tables.prefix_bound

namespace Learned

/-- The parts of the state Router Advertisement options never touch. -/
def Kept (t s : State) : Prop := t.neighbors = s.neighbors ∧ t.routers = s.routers

theorem Kept.trans {u t s : State} (left : Kept u t) (right : Kept t s) : Kept u s :=
  ⟨left.1.trans right.1, left.2.trans right.2⟩

theorem installAddress_kept (s : State) (a : LocalAddress) (c : Choices) (multicastRa : Bool) :
    Kept (installAddress s a c multicastRa) s := by
  unfold installAddress Kept
  dsimp only
  split_ifs <;> simp [emit, reportAssigned]

theorem onLinkPrefix_kept (s : State) (p : PrefixInfo) : Kept (onLinkPrefix s p) s := by
  unfold onLinkPrefix
  split <;> exact ⟨rfl, rfl⟩

theorem autonomousPrefix_kept (s : State) (p : PrefixInfo) (authenticated multicastRa : Bool)
    (c : Choices) : Kept (autonomousPrefix s p authenticated multicastRa c) s := by
  unfold autonomousPrefix
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl⟩
      · exact installAddress_kept _ _ _ _
    · split_ifs <;> exact ⟨rfl, rfl⟩

theorem raOption_kept (s : State) (o : NdOption) (authenticated multicastRa : Bool) (c : Choices) :
    Kept (raOption s o authenticated multicastRa c) s := by
  cases o <;> simp only [raOption]
  all_goals first
  | exact ⟨rfl, rfl⟩
  | (split <;> exact ⟨rfl, rfl⟩)
  | exact (autonomousPrefix_kept _ _ _ _ _).trans (onLinkPrefix_kept _ _)

theorem options_kept (s : State) (options : List NdOption) (authenticated multicastRa : Bool)
    (c : Choices) :
    Kept (options.foldl (fun acc o => raOption acc o authenticated multicastRa c) s) s := by
  induction options generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons o rest ih => exact (ih _).trans (raOption_kept _ _ _ _ _)

theorem released_kept (mac : Mac) (packets : List Packet6) (s : State) :
    Kept (packets.foldl (fun acc p => if assigned acc p.source then emit acc (.ipv6 mac p) else acc)
      s) s := by
  induction packets generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    split <;> exact ⟨rfl, rfl⟩

theorem learn_routers (s : State) (address : Ip6) (mac : Mac) (router : Option Bool) :
    (learn s address mac router).routers = s.routers := by
  unfold learn
  dsimp only
  exact (released_kept _ _ _).2

/-- `learn` adds at most the entry for the address it learns. -/
theorem learn_adds (s : State) (address : Ip6) (mac : Mac) (router : Option Bool) :
    ∀ n ∈ (learn s address mac router).neighbors,
      (∃ old ∈ s.neighbors, old.address = n.address) ∨ n.address = address := by
  intro n member
  unfold learn at member
  dsimp only at member
  rw [(released_kept _ _ _).1] at member
  simp only [putNeighbor, List.mem_append, List.mem_filter, List.mem_singleton] at member
  rcases member with ⟨old, _⟩ | rfl
  · exact Or.inl ⟨n, old, rfl⟩
  · cases found : neighbor s address with
    | none => exact Or.inr (by simp)
    | some prior =>
      refine Or.inl ⟨prior, List.mem_of_find?_eq_some found, by simp⟩

/-- RFC 4861 section 5.3: a neighbor entry made by `learn` has not been used
by this host's traffic. "Never used" is its own state, apart from "used at
time 0". -/
theorem learn_unused (s : State) (address : Ip6) (mac : Mac) (router : Option Bool)
    (absent : neighbor s address = none) :
    ∀ n ∈ (learn s address mac router).neighbors, n.address = address → n.lastUsed = none := by
  intro n member same
  unfold learn at member
  dsimp only at member
  rw [(released_kept _ _ _).1] at member
  simp only [putNeighbor, List.mem_append, List.mem_filter, List.mem_singleton] at member
  rcases member with ⟨_, other⟩ | rfl
  · simp [absent, same] at other
  · simp [absent]

/-- `learn` leaves a row for the address it learns, with that MAC and the
given IsRouter, and STALE when no row existed before (RFC 4861 sections
6.3.4 and 7.2.3). -/
theorem learn_records (s : State) (address : Ip6) (mac : Mac) (router : Bool) :
    ∃ n ∈ (learn s address mac (some router)).neighbors, n.address = address
      ∧ n.mac = some mac ∧ n.isRouter = router
      ∧ (neighbor s address = none → n.nud = .stale) := by
  unfold learn
  dsimp only
  rw [(released_kept _ _ _).1]
  cases found : neighbor s address with
  | none =>
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp, by simp, by simp,
      fun _ => by simp⟩
  | some prior =>
    have same : prior.address = address := by
      simpa using List.find?_some found
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [same], by simp,
      by simp, fun h => by simp at h⟩

/-- How a Router Advertisement changes the neighbor cache: the steps before
the source link-layer address only touch other tables, and the options
after it leave the cache alone. -/
theorem receiveRa_neighbors (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) :
    ∃ t : State, t.neighbors = s.neighbors ∧
      (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c).neighbors =
        (match sourceMac m c with
          | some mac => learn t ip.src mac (some true)
          | none => match neighbor t ip.src with
            | some n => putNeighbor t { n with isRouter := true }
            | none => t).neighbors := by
  let existing := s.routers.any (fun r => r.address == ip.src)
  let capacity := s.config.routerCapacity
  let victim := (c.sample 9 s.routers.length).val
  let first := if lifetime > 0 && !existing && s.routers.length ≥ capacity && victim > 0 then
    match s.routers[victim - 1]? with
    | some r => removeRouter s r.address
    | none => s
    else s
  have firstNeighbors : first.neighbors = s.neighbors := by
    dsimp only [first]
    split
    · split <;> rfl
    · rfl
  let admit := existing || first.routers.length < capacity
  let second := if lifetime = 0 then removeRouter first ip.src else if existing then
    { first with routers := first.routers.map (fun r => if r.address == ip.src then
      { r with expires := first.now + 1000 * lifetime } else r) }
    else if admit then
    { first with routers := first.routers ++ [{ address := ip.src, expires := first.now + 1000 * lifetime }] }
    else first
  have secondNeighbors : second.neighbors = first.neighbors := by
    dsimp only [second]
    split_ifs <;> rfl
  let base := match reachable with
    | some n => if n = 0 then second.baseReachableTime else n
    | none => second.baseReachableTime
  let changed := base != second.baseReachableTime
  let parameters := { second with
    curHopLimit := match hop with
      | some n => if n = 0 then second.curHopLimit else n
      | none => second.curHopLimit,
    baseReachableTime := base,
    reachableTime := if changed then reachableSample c base else second.reachableTime,
    randomizeAt := if changed then second.now + 7200000 else second.randomizeAt,
    retransTimer := match retrans with
      | some n => if n = 0 then second.retransTimer else n
      | none => second.retransTimer,
    sawRa := true,
    rsStopped := second.rsStopped || (second.rsSent > 0 && lifetime > 0) }
  have parametersNeighbors : parameters.neighbors = s.neighbors := by
    change second.neighbors = s.neighbors
    rw [secondNeighbors, firstNeighbors]
  let learned := match sourceMac m c with
    | some mac => learn parameters ip.src mac (some true)
    | none => match neighbor parameters ip.src with
      | some n => putNeighbor parameters { n with isRouter := true }
      | none => parameters
  let options := m.options.foldl
    (fun acc o => raOption acc o authenticated (Link.Nd.isMulticast ip.dst) c) learned
  have kept : Kept options learned := options_kept learned m.options authenticated _ c
  have shape : receiveRa s ip m hop managed other lifetime reachable retrans authenticated c =
      emit (emit options (.configurationFlags managed other))
        (.parameters options.curHopLimit options.linkMtu options.reachableTime options.retransTimer) := by
    simp only [receiveRa, raOptions_eq_fold]
    rfl
  refine ⟨parameters, parametersNeighbors, ?_⟩
  rw [shape]
  exact kept.1

/-- RFC 4861 sections 5.3 and 6.3.4: a Router Advertisement adds a neighbor
entry only for its own source. Whether that row fits is the neighbor
cache's own admission (`roomRows`), as for any learned neighbor, whatever
the Router Lifetime. -/
theorem receiveRa_creates (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) :
    ∀ n ∈ (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c).neighbors,
      (∃ old ∈ s.neighbors, old.address = n.address) ∨ n.address = ip.src := by
  obtain ⟨t, same, eq⟩ :=
    receiveRa_neighbors s ip m hop managed other lifetime reachable retrans authenticated c
  rw [eq]
  split
  · intro n member
    rcases learn_adds _ _ _ _ n member with old | source
    · rw [same] at old
      exact Or.inl old
    · exact Or.inr source
  · split
    · rename_i prior found
      intro n member
      have priorMember : prior ∈ t.neighbors := List.mem_of_find?_eq_some found
      rw [same] at priorMember
      simp only [putNeighbor, List.mem_append, List.mem_filter, List.mem_singleton] at member
      rcases member with ⟨old, _⟩ | rfl
      · rw [same] at old
        exact Or.inl ⟨n, old, rfl⟩
      · exact Or.inl ⟨prior, priorMember, rfl⟩
    · intro n member
      rw [same] at member
      exact Or.inl ⟨n, member, rfl⟩

/-- RFC 4861 section 6.3.4: a Router Advertisement with a usable Source
Link-Layer Address option records it for its source with IsRouter TRUE,
and a row it creates is STALE. This holds for every Router Lifetime,
zero included: lifetime zero only keeps the source out of the Default
Router List. -/
theorem receiveRa_records (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) (mac : Mac) (supplied : sourceMac m c = some mac) :
    ∃ n ∈ (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c).neighbors,
      n.address = ip.src ∧ n.mac = some mac ∧ n.isRouter = true
      ∧ (neighbor s ip.src = none → n.nud = .stale) := by
  obtain ⟨t, same, eq⟩ :=
    receiveRa_neighbors s ip m hop managed other lifetime reachable retrans authenticated c
  rw [eq, supplied]
  have lookup : neighbor t ip.src = neighbor s ip.src := by
    simp only [neighbor, same]
  obtain ⟨n, member, address, mac', router, stale⟩ := learn_records t ip.src mac true
  exact ⟨n, member, address, mac', router, fun none' => stale (lookup.trans none')⟩

end Learned

#print axioms Learned.learn_unused
#print axioms Learned.receiveRa_creates
#print axioms Learned.receiveRa_records

end LinkCapacity
