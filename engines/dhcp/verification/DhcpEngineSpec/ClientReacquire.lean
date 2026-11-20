import DhcpEngineSpec.ClientUniversal

/-! RFC 2131 sections 3.1, 3.2 and 4.4.1: a reboot NAK invalidates the
remembered lease, not every future allocation of that address. A fresh
discovery/request/ACK may legitimately allocate the same address again.

The engine records the reboot NAK as `rebootRejected` (the reconciled
DHCP spec), which a fresh checked lease clears. -/

namespace DhcpEngineSpec.ClientReacquire

open Satisfiable ClientUniversal

/-- The binding before the fix: it never retires the reboot rejection. -/
def FormerBindClient (c : ClientConfig) (s : ClientState) (l : Lease) : ClientState :=
  let changed := match s.previousAddress with
    | some old => if old != l.configuration.address then
        [ClientOutput.notice (.addressChanged old l.configuration.address)] else []
    | none => []
  { s with
    phase := .bound, lease := some l, remembered := none, candidate := none,
    nextAt := none, chosen := none, offers := [], chooseAt := none,
    outputs := s.outputs ++ [.notice (.initialized l.configuration),
      .announceAddress l.configuration.address c.hwAddr] ++ changed }

theorem fresh_allocation_clears_invalidation (c : ClientConfig) (s : ClientState) (l : Lease) :
    (bindClient c s l).rebootRejected = false := by
  simp only [bindClient]

/-- The DHCPOFFER of 192.0.2.10 from 192.0.2.1 that the client selected. -/
def offerPayload : Dhcp.Bytes :=
  Satisfiable.ethernetPayload 2 false [192, 0, 2, 10]
    [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 0, 1, 255]

def offerWire : Dhcp.Message :=
  ((Dhcp.decode offerPayload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

/-- REQUESTING the selected offer's address, which an earlier reboot NAK
put on the no-reuse list. -/
def protocolRequesting : Dhcp.ClientState :=
  { oneSecondRebooting with
    phase := .requesting
    chosen := some offerWire
    noReuse := [oneSecondProtocolLease.addr] }

def protocolBound : Dhcp.ClientState :=
  { protocolRequesting with
    phase := .bound
    lease := some oneSecondProtocolLease
    remembered := some oneSecondProtocolLease
    noReuse := [] }

theorem protocol_accepts_reallocation :
    Dhcp.ClientStepOk 1 [2, 0, 0, 0, 0, 1] none protocolRequesting
      (.recv oneSecondWire false 0) protocolBound [] := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine Dhcp.ClientStep.ackBound protocolRequesting oneSecondWire 0
      oneSecondProtocolLease (.inl rfl) ?_ (by decide +kernel)
      ⟨one_second_protocol_lease, by decide +kernel⟩ (by decide) ?_
    · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      have absent : oneSecondWire.opts 61 = none := by decide +kernel
      rw [absent]
      exact ⟨by decide +kernel, by decide +kernel⟩
    · intro impossible
      cases impossible
  · intro lease time usingAddress
    cases usingAddress
  · constructor <;> intro lease time phase <;> cases phase
  · intro output member
    cases member

def pending : ClientState := {
  phase := .requesting
  candidate := some ⟨oneSecondLease⟩
  rebootRejected := true }

def bound : ClientState := bindClient exampleClient pending oneSecondLease

/-- The corrected raw binding agrees with the accepted protocol ACK, which
retains no invalidation for the freshly allocated address. The frozen
former binding still carries the reboot rejection. -/
theorem former_history_rejected :
    (FormerBindClient exampleClient pending oneSecondLease).rebootRejected = true ∧
    protocolBound.noReuse = [] ∧
    bound.rebootRejected = false := by
  decide

private theorem probe_transition : ClientTransition exampleClient exampleEntropy pending
    (.probe oneSecondLease.configuration.address .clear) .consumed bound :=
  .step (.clear (.done _ (by decide)) rfl rfl (by decide)) (.done _ (by decide))

/-- The actual example step, after the successful final address check,
clears the stale invalidation rather than only permitting such a choice. -/
theorem actual_probe_reallocation :
    (client exampleClient).step exampleEntropy pending
      (.probe oneSecondLease.configuration.address .clear) = (some .consumed, bound) := by
  apply clientReport_of_step probe_transition
  apply clientStep_eq probe_transition
  intro observation next transition
  cases transition with
  | step operation pump =>
    cases operation with
    | clear before candidate _ _ =>
      rw [pump_none (by decide : timerKind exampleClient pending = none)] at before
      subst before
      change some (⟨oneSecondLease⟩ : Candidate) = some _ at candidate
      have same := Option.some.inj candidate
      cases same
      exact ⟨rfl, (pump_none (by decide : timerKind exampleClient bound = none)).1 pump⟩
    | fullProbe before _ _ full =>
      rw [pump_none (by decide : timerKind exampleClient pending = none)] at before
      subst before
      exact (full (by decide)).elim
    | staleProbe before stale =>
      rw [pump_none (by decide : timerKind exampleClient pending = none)] at before
      subst before
      exact (stale ⟨oneSecondLease⟩ rfl rfl).elim

/-- A later restart can verify the fresh saved lease. Under the former
rule the stale NAK instead forced discovery and ignored that valid lease. -/
theorem fresh_lease_can_be_verified :
    (bootClient exampleEntropy bound (some oneSecondLease)).phase = .initReboot ∧
    (bootClient exampleEntropy bound (some oneSecondLease)).remembered = some oneSecondLease ∧
    (bootClient exampleEntropy (FormerBindClient exampleClient pending oneSecondLease)
      (some oneSecondLease)).phase = .init := by
  decide

#print axioms fresh_allocation_clears_invalidation
#print axioms protocol_accepts_reallocation
#print axioms former_history_rejected
#print axioms actual_probe_reallocation
#print axioms fresh_lease_can_be_verified

end DhcpEngineSpec.ClientReacquire
