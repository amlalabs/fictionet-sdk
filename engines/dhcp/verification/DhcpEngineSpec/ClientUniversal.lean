import DhcpEngineSpec.Satisfiable
import DhcpEngineSpec.ClientSemantic

namespace DhcpEngineSpec.ClientUniversal

set_option maxRecDepth 4096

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

/-- The protocol's integral-second clock cannot fit two strictly ordered
lease timers before a one-second expiry at time zero. -/
theorem one_second_protocol_lease_impossible (fallback : Dhcp.IPv4) (l : Dhcp.Lease) :
    ¬ Dhcp.LeaseFrom 0 fallback oneSecondWire l := by
  have duration : oneSecondWire.durationOpt 51 = some (.seconds 1) := by decide +kernel
  intro valid
  rcases valid with ⟨_, _, expires, _, _, ordered⟩
  rw [duration] at expires
  have expiry : l.expiry = some 1 := expires
  cases first : l.t1 <;> cases second : l.t2 <;>
    simp [Dhcp.LeaseTimesOk, Dhcp.ltT, first, second, expiry] at ordered
  omega

/-- The valid wire ACK has no accepted protocol receive step, although
the engine above has a coherent fractional-second lease for it. -/
theorem one_second_ack_no_protocol_step (s t : Dhcp.ClientState)
    (out : List (Dhcp.ClientSend × Dhcp.Message))
    (phase : s.phase = .rebooting) (matching : s.matches oneSecondWire)
    (origin : s.sentAt = 0) :
    ¬ Dhcp.ClientStep s (.recv oneSecondWire false 0) t out := by
  have kind : oneSecondWire.msgType = some .ack := by decide +kernel
  intro step
  cases step <;> simp_all [one_second_protocol_lease_impossible]

#print axioms one_second_ack_conforms
#print axioms one_second_protocol_lease_impossible
#print axioms one_second_ack_no_protocol_step

end DhcpEngineSpec.ClientUniversal
