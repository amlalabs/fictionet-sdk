import DhcpEngineSpec.Satisfiable
import DhcpEngineSpec.ClientSemantic

namespace DhcpEngineSpec.ClientUniversal

set_option maxRecDepth 4096

/-- One invocation of the existing engine API. This is an external trace
record, not additional runtime storage owned by the client. -/
structure Invocation where
  before : ClientState
  action : ClientAction
  observed : ClientObservation
  after : ClientState

noncomputable def invocation (c : ClientConfig) (r : Entropy) (s : ClientState)
    (action : ClientAction) : Invocation :=
  let result := Satisfiable.clientStep c r s action
  ⟨s, action, result.1, result.2⟩

/-- Generated prefixes use the actual example step function and exactly
the enabled-action domain of the existing engine interface. They cannot
select arbitrary legal protocol histories or suppress an enabled call. -/
inductive Generated (c : ClientConfig) (r : Entropy) :
    List Invocation → ClientState → Prop where
  | nil : c.Sound → Generated c r [] {}
  | next {history : List Invocation} {s : ClientState} :
      Generated c r history s → (action : ClientAction) →
      (∃ observation nextState, ClientTransition c r s action observation nextState) →
      Generated c r (history ++ [invocation c r s action])
        (Satisfiable.clientStep c r s action).2

/-- Every generated prefix is an accepted engine run over its actual
actions and observations. No protocol correctness is assumed here. -/
theorem generated_raw_run {c : ClientConfig} {r : Entropy}
    {history : List Invocation} {s : ClientState} (run : Generated c r history s) :
    ClientRun c r (history.map (·.action)) (history.map (·.observed)) s := by
  induction run with
  | nil sound => exact .nil sound
  | next _ action enabled ih =>
    simpa only [List.map_append, List.map_cons, List.map_nil, invocation] using
      ClientRun.append ih (Satisfiable.clientStep_spec enabled)

theorem generated_reachable {c : ClientConfig} {r : Entropy}
    {history : List Invocation} {s : ClientState} (run : Generated c r history s) :
    (Satisfiable.client c).Reachable c r s := by
  induction run with
  | nil => exact .start
  | next _ _ enabled ih => exact .step ih enabled

/-- Every enabled actual invocation extends every generated prefix.
Admission therefore cannot be replaced by a chosen all-false predicate. -/
theorem generated_accepts_enabled {c : ClientConfig} {r : Entropy}
    {history : List Invocation} {s : ClientState} (run : Generated c r history s)
    (action : ClientAction)
    (enabled : ∃ observation nextState, ClientTransition c r s action observation nextState) :
    Generated c r (history ++ [invocation c r s action])
      (Satisfiable.clientStep c r s action).2 :=
  .next run action enabled

theorem generated_invocations_exact {c : ClientConfig} {r : Entropy}
    {history : List Invocation} {s : ClientState} (run : Generated c r history s) :
    ∀ call ∈ history,
      Satisfiable.clientStep c r call.before call.action = (call.observed, call.after) := by
  induction run with
  | nil => intro call member; cases member
  | next _ action _ ih =>
    intro call member
    rcases List.mem_append.mp member with old | fresh
    · exact ih call old
    · rw [List.mem_singleton] at fresh
      subst call
      rfl

#print axioms generated_raw_run
#print axioms generated_reachable
#print axioms generated_accepts_enabled
#print axioms generated_invocations_exact

/-- A provider input that the raw interface leaves pending is not a
protocol receive event. At a quiet full collection the actual engine
step reports blocked and changes no state. -/
theorem full_receive_blocked {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {m : Message} {observation : ClientObservation}
    (quiet : timerKind c s = none) (full : ¬ ClientRoom c s)
    (step : ClientTransition c r s (.receive m) observation t) :
    observation = .blocked ∧ t = s := by
  cases step with
  | step operation pump =>
    cases operation with
    | receive before room _ =>
      have same := ClientCapacity.quiet_pump before quiet
      subst same
      exact False.elim (full room)
    | fullReceive before _ =>
      have same := ClientCapacity.quiet_pump before quiet
      subst same
      exact ⟨rfl, ClientCapacity.quiet_pump pump quiet⟩

/-- Provider admission is not an arbitrary predicate: every allowed raw
receive with room, after due work is finished, consumes the input. -/
theorem room_receive_consumed {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {m : Message} {observation : ClientObservation}
    (quiet : timerKind c s = none) (room : ClientRoom c s)
    (step : ClientTransition c r s (.receive m) observation t) :
    observation = .consumed := by
  cases step with
  | step operation _ =>
    cases operation with
    | receive => rfl
    | fullReceive before full =>
      have same := ClientCapacity.quiet_pump before quiet
      subst same
      exact False.elim (full room)

/-- The actual example model has exactly the raw admission boundary.
The engine's enabled-action premise is its existing interface premise;
no free acceptance function is supplied by the adapter. -/
theorem model_receive_admission {c : ClientConfig} {r : Entropy} {s : ClientState}
    {m : Message} (quiet : timerKind c s = none)
    (enabled : ∃ observation next, ClientTransition c r s (.receive m) observation next) :
    ((Satisfiable.client c).step r s (.receive m)).1 = .consumed ↔ ClientRoom c s := by
  classical
  have actual := Satisfiable.clientStep_spec enabled
  constructor
  · intro consumed
    change (Satisfiable.clientStep c r s (.receive m)).1 = .consumed at consumed
    by_contra full
    have blocked := (full_receive_blocked quiet full actual).1
    rw [consumed] at blocked
    cases blocked
  · intro room
    exact room_receive_consumed quiet room actual

/-- An admitted matching offer is appended by the protocol contract;
it cannot be represented by the blocked raw step's unchanged state. -/
theorem accepted_offer_changes_state (s t : Dhcp.ClientState) (m : Dhcp.Message)
    (now : Nat) (phase : s.phase = .selecting) (matching : s.matches m)
    (offer : m.msgType = some .offer)
    (step : Dhcp.ClientStep s (.recv m false now) t []) : t ≠ s := by
  cases step with
  | collect =>
    intro same
    have lengths := congrArg (fun st : Dhcp.ClientState => st.offers.length) same
    simp only [List.length_append, List.length_singleton] at lengths
    omega
  | _ => simp_all

/-- The conflicting boundary is independent of encoding: universally
treating blocked provider input as an accepted protocol receive demands
both an unchanged and an enlarged offer collection. -/
theorem blocked_receive_not_accepted_offer {c : ClientConfig} {r : Entropy}
    {s t : ClientState} {input : Message} {observation : ClientObservation}
    (quiet : timerKind c s = none) (full : ¬ ClientRoom c s)
    (raw : ClientTransition c r s (.receive input) observation t)
    (view : ClientState → Dhcp.ClientState) (m : Dhcp.Message) (now : Nat)
    (phase : (view s).phase = .selecting) (matching : (view s).matches m)
    (offer : m.msgType = some .offer) :
    ¬ Dhcp.ClientStep (view s) (.recv m false now) (view t) [] := by
  obtain ⟨_, same⟩ := full_receive_blocked quiet full raw
  intro protocol
  exact accepted_offer_changes_state (view s) (view t) m now phase matching offer protocol
    (congrArg view same)

#print axioms full_receive_blocked
#print axioms room_receive_consumed
#print axioms model_receive_admission
#print axioms accepted_offer_changes_state
#print axioms blocked_receive_not_accepted_offer

def oneSecondPayload : Dhcp.Bytes :=
  Satisfiable.ethernetPayload 2 false [192, 0, 2, 10]
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 0, 1, 255]

def oneSecondReading : Dhcp.Reading :=
  (Dhcp.decode oneSecondPayload).toOption.getD
    ⟨Dhcp.Examples.discoverMessage, [], []⟩

def oneSecondWire : Dhcp.Message := oneSecondReading.msg

def oneSecondMessage : Message :=
  { Satisfiable.ackMessage with leaseTime := some (.seconds 1) }

def oneSecondLease : Lease :=
  { Satisfiable.savedLease with t1 := some 500, t2 := some 875, expires := some 1000 }

/-- A one-second lease with omitted T1 and T2 is a conforming DHCPACK.
RFC 2132 section 9.2 permits that duration. -/
theorem one_second_ack_conforms :
    Dhcp.Conforms oneSecondPayload oneSecondWire ∧
    Interface.ofWire oneSecondWire = some oneSecondMessage ∧
    leaseFrom 0 oneSecondMessage = some oneSecondLease := by
  refine ⟨⟨oneSecondReading, ?_, rfl, ?_⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The former lease rule used integral seconds for client moments as
well as wire durations. Retain its exact constraints for the counterexample. -/
def FormerLeaseFrom (sentAt : Nat) (serverFallback : Dhcp.IPv4)
    (ack : Dhcp.Message) (l : Dhcp.Lease) : Prop :=
  l.addr = ack.yiaddr ∧
  l.server = (ack.serverId.getD serverFallback) ∧
  (match ack.durationOpt 51 with
   | some (.seconds n) => l.expiry = some (sentAt + n)
   | some .infinity => l.expiry = none
   | none => False) ∧
  (∀ d, ack.durationOpt 58 = some d →
    l.t1 = (match d with | .seconds n => some (sentAt + n) | .infinity => none)) ∧
  (∀ d, ack.durationOpt 59 = some d →
    l.t2 = (match d with | .seconds n => some (sentAt + n) | .infinity => none)) ∧
  Dhcp.LeaseTimesOk l.t1 l.t2 l.expiry

/-- The old clock cannot fit two strictly ordered timers before its
one-second expiry. This theorem remains after the precision correction. -/
theorem former_one_second_lease_impossible (fallback : Dhcp.IPv4) (l : Dhcp.Lease) :
    ¬ FormerLeaseFrom 0 fallback oneSecondWire l := by
  have duration : oneSecondWire.durationOpt 51 = some (.seconds 1) := by decide +kernel
  intro valid
  rcases valid with ⟨_, _, expires, _, _, ordered⟩
  rw [duration] at expires
  have expiry : l.expiry = some 1 := expires
  cases first : l.t1 <;> cases second : l.t2 <;>
    simp [Dhcp.LeaseTimesOk, Dhcp.ltT, first, second, expiry] at ordered
  omega

def oneSecondProtocolLease : Dhcp.Lease := {
  addr := oneSecondLease.configuration.address
  server := oneSecondLease.server
  t1 := oneSecondLease.t1
  t2 := oneSecondLease.t2
  expiry := oneSecondLease.expires }

/-- The corrected contract records the same 500 ms and 875 ms defaults
as the engine, with unchanged one-second wire duration. -/
theorem one_second_protocol_lease (fallback : Dhcp.IPv4) :
    Dhcp.LeaseFrom 0 fallback oneSecondWire oneSecondProtocolLease := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · have server : oneSecondWire.serverId = some 0xc0000201 := by decide +kernel
    rw [server]
    rfl
  · have duration : oneSecondWire.durationOpt 51 = some (.seconds 1) := by decide +kernel
    rw [duration]
    rfl
  · intro d supplied
    have absent : oneSecondWire.durationOpt 58 = none := by decide +kernel
    rw [absent] at supplied
    cases supplied
  · intro d supplied
    have absent : oneSecondWire.durationOpt 59 = none := by decide +kernel
    rw [absent] at supplied
    cases supplied
  · exact Or.inl ⟨by decide, by decide⟩

/-- Interpreting a one-second duration as one millisecond is rejected;
the correction changes clock precision, not any wire lease value. -/
theorem former_expiry_rejected (fallback : Dhcp.IPv4) (l : Dhcp.Lease)
    (oldExpiry : l.expiry = some 1) :
    ¬ Dhcp.LeaseFrom 0 fallback oneSecondWire l := by
  have duration : oneSecondWire.durationOpt 51 = some (.seconds 1) := by decide +kernel
  intro valid
  have expiry := valid.2.2.1
  rw [duration] at expiry
  rw [oldExpiry] at expiry
  contradiction

theorem one_second_protocol_defaults :
    Dhcp.LeaseTimesShould 0 0 oneSecondWire oneSecondProtocolLease := by
  have duration : oneSecondWire.durationOpt 51 = some (.seconds 1) := by decide +kernel
  have first : oneSecondWire.durationOpt 58 = none := by decide +kernel
  have second : oneSecondWire.durationOpt 59 = none := by decide +kernel
  unfold Dhcp.LeaseTimesShould
  rw [duration, first, second]
  exact ⟨⟨500, rfl, by decide, by decide⟩, ⟨875, rfl, by decide, by decide⟩⟩

def oneSecondRebooting : Dhcp.ClientState := {
  phase := .rebooting
  xid := 0x12345678
  sentAt := 0
  processStartedAt := 0
  discoverSecs := 0
  discoverDst := 0xffffffff
  offers := []
  chosen := none
  lease := none
  remembered := some {
    addr := 0xc000020a
    server := 0xc0000201
    t1 := some 1800000
    t2 := some 3150000
    expiry := some 3600000 }
  informAddr := none
  unicastLeft := 0
  lastDst := 0xffffffff
  broadcastTried := true
  clientId := none
  noReuse := [] }

def oneSecondBound : Dhcp.ClientState :=
  { oneSecondRebooting with
    phase := .bound
    lease := some oneSecondProtocolLease
    remembered := some oneSecondProtocolLease }

/-- The formerly impossible ACK now has a complete accepted client
protocol step, with the lease's timers strictly ordered below expiry. -/
theorem one_second_protocol_receive :
    Dhcp.ClientStepOk 1 [2, 0, 0, 0, 0, 1] none oneSecondRebooting
      (.recv oneSecondWire false 0) oneSecondBound [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Dhcp.ClientStep.ackBound oneSecondRebooting oneSecondWire 0
      oneSecondProtocolLease (.inr rfl) ?_ (by decide +kernel)
      (one_second_protocol_lease 0) (by decide) ?_
    · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro id present
      have absent : oneSecondWire.opts 61 = none := by decide +kernel
      rw [absent] at present
      cases present
    · intro _
      exact List.not_mem_nil
  · intro l x usingAddress
    cases usingAddress
  · constructor <;> intro l t phase <;> cases phase
  · intro x member
    cases member

#print axioms one_second_ack_conforms
#print axioms former_one_second_lease_impossible
#print axioms one_second_protocol_lease
#print axioms former_expiry_rejected
#print axioms one_second_protocol_defaults
#print axioms one_second_protocol_receive

end DhcpEngineSpec.ClientUniversal
