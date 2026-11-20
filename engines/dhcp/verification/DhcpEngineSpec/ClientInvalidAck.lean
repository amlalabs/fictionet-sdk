import DhcpEngineSpec.ClientUniversal

/-! RFC 2131 sections 3.7, 4.4.1 and 4.4.5: matching identification does
not authorize use of an impossible lease. The former protocol receive
cases could neither install nor discard this ACK, while the raw engine
already consumes and discards it. -/

namespace DhcpEngineSpec.ClientInvalidAck

open Satisfiable ClientUniversal

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def payload : Dhcp.Bytes :=
  ethernetPayload 2 false [192, 0, 2, 10]
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16,
      58, 4, 0, 0, 11, 184, 59, 4, 0, 0, 7, 208, 255]

def wire : Dhcp.Message :=
  { oneSecondWire with
    opts := Dhcp.collect
      [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16]),
        (58, [0, 0, 11, 184]), (59, [0, 0, 7, 208])] }

def message : Message :=
  { ackMessage with renewalTime := some (.seconds 3000), rebindingTime := some (.seconds 2000) }

theorem wire_conforms : Dhcp.Conforms payload wire := by
  refine ⟨⟨wire, [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16]),
    (58, [0, 0, 11, 184]), (59, [0, 0, 7, 208])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

theorem wire_projected : Interface.ofWire wire = some message := by decide +kernel

theorem impossible_lease (origin : Nat) :
    ¬ ∃ lease, Dhcp.LeaseFrom origin wire lease := by
  rintro ⟨lease, _, _, _, _, first, second, coherent⟩
  have t1 := first (.seconds 3000) (by decide +kernel)
  have t2 := second (.seconds 2000) (by decide +kernel)
  simp only [Dhcp.LeaseTimesOk, t1, t2, Dhcp.ltT, decide_eq_true_eq,
    reduceCtorEq, and_false, or_false] at coherent
  omega

/-- Freeze the former ordinary discard guard, which excluded every
matching ACK in REBOOTING even when no coherent lease could be read. -/
def FormerDiscardAllowed (s : Dhcp.ClientState) (m : Dhcp.Message) : Prop :=
  s.phase = .bound ∨ s.phase = .informed ∨ s.phase = .init ∨ s.phase = .initReboot ∨
    ((s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨ s.phase = .rebinding) ∧
      ¬ (s.matches m ∧ (m.msgType = some .ack ∨ m.msgType = some .nak))) ∨
    (s.phase = .informing ∧ ¬ (s.matches m ∧ m.msgType = some .ack))

theorem former_reaction_impossible :
    ¬ ((∃ lease, Dhcp.LeaseFrom oneSecondRebooting.sentAt wire lease) ∨
      FormerDiscardAllowed oneSecondRebooting wire) := by
  rintro (accepted | discarded)
  · exact impossible_lease _ accepted
  · have matching : oneSecondRebooting.matches wire := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      have absent : wire.opts 61 = none := by decide +kernel
      rw [absent]
      exact ⟨by decide +kernel, by decide +kernel⟩
    have phase : oneSecondRebooting.phase = .rebooting := rfl
    have kind : wire.msgType = some .ack := by decide +kernel
    simp [FormerDiscardAllowed, phase, matching, kind] at discarded

theorem fixed_protocol_receive :
    Dhcp.ClientStepOk 1 [2, 0, 0, 0, 0, 1] none oneSecondRebooting
      (.recv wire false 0) oneSecondRebooting [] := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · apply Dhcp.ClientStep.unusableAck
    · exact .inr (.inl rfl)
    · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      have absent : wire.opts 61 = none := by decide +kernel
      rw [absent]
      exact ⟨by decide +kernel, by decide +kernel⟩
    · decide +kernel
    · rintro ⟨lease, accepted, _⟩
      exact impossible_lease _ ⟨lease, accepted⟩
  · intro lease expiry usingAddress
    cases usingAddress
  · constructor <;> intro lease time phase <;> cases phase
  · intro output member
    cases member

private theorem raw_actionable : actionable exampleClient cDrained message = false := by decide

private theorem raw_transition :
    ClientTransition exampleClient exampleEntropy cDrained (.receive message) .consumed cDrained :=
  .step (.receive (.done _ cDrained_quiet) (by decide) (.discard _ _ raw_actionable))
    (.done _ cDrained_quiet)

theorem actual_engine_discards :
    (client exampleClient).step exampleEntropy cDrained (.receive message) = (some .consumed, cDrained) := by
  apply clientReport_of_step raw_transition
  apply clientStep_eq raw_transition
  intro observation next transition
  cases transition with
  | step operation after =>
    cases operation with
    | receive before _ input =>
      rw [pump_none cDrained_quiet] at before
      subst before
      cases input with
      | discard => exact ⟨rfl, (pump_none cDrained_quiet).1 after⟩
      | _ => all_goals simp_all [raw_actionable]
    | fullReceive before full =>
      rw [pump_none cDrained_quiet] at before
      subst before
      exact (full (by decide)).elim

theorem actual_adapter_receives : (client exampleClient).receive payload = some message := by
  decide +kernel

#print axioms wire_conforms
#print axioms wire_projected
#print axioms impossible_lease
#print axioms former_reaction_impossible
#print axioms fixed_protocol_receive
#print axioms actual_engine_discards
#print axioms actual_adapter_receives

end DhcpEngineSpec.ClientInvalidAck
