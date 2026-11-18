import DhcpEngineSpec.Satisfiable

namespace DhcpEngineSpec.ClientLifecycle

open Satisfiable

def rebinding : ClientState :=
  beginRenewal exampleClient exampleEntropy
    { cRenewing with now := cRenewing.now + 1350000 } candidateLease true

def expired : ClientState :=
  expireClient exampleEntropy { rebinding with now := rebinding.now + 450000 } candidateLease

private theorem rebind_due :
    timerKind exampleClient { cRenewing with now := cRenewing.now + 1350000 } =
      some .rebind := by decide

private theorem rebind_quiet : timerKind exampleClient rebinding = none := by decide

private theorem expired_quiet : timerKind exampleClient expired = none := by decide

private theorem rebind_allowed : ClientTransition exampleClient exampleEntropy cRenewing
    (.tick 1350000) .consumed rebinding := by
  exact .step (.tick (.current (.step (.rebind _ candidateLease rebind_due (by decide))
    (.done _ rebind_quiet)))) (.done _ rebind_quiet)

private theorem expiry_allowed : ClientTransition exampleClient exampleEntropy rebinding
    (.tick 450000) .consumed expired := by
  exact .step (.tick (.current (.step (.expire _ candidateLease (by decide) (by decide))
    (.done _ expired_quiet)))) (.done _ expired_quiet)

private theorem timer_rebind {c : ClientConfig} {r : Entropy} {s t : ClientState} {l : Lease}
    (kind : timerKind c s = some .rebind) (lease : s.lease = some l)
    (timer : ClientTimer c r s t) : t = beginRenewal c r s l true := by
  cases timer <;> simp_all

private theorem rebind_pump {t : ClientState}
    (pump : ClientPump exampleClient exampleEntropy
      { cRenewing with now := cRenewing.now + 1350000 } t) : t = rebinding := by
  cases pump with
  | done _ quiet => simp [rebind_due] at quiet
  | full _ _ _ _ _ no => exact (no rebind_due).elim
  | step timer rest =>
    have same := timer_rebind (l := candidateLease) rebind_due (by decide) timer
    subst same
    exact ClientCapacity.quiet_pump rest rebind_quiet

/-- The same model that renewed at T1 broadcasts at T2, retaining its
renewal clock. This is an equality for its actual step function. -/
theorem model_rebind :
    (client exampleClient).step exampleEntropy cRenewing (.tick 1350000) =
      (some .consumed, rebinding) := by
  apply clientReport_of_step rebind_allowed
  apply clientStep_eq rebind_allowed
  intro o t transition
  cases transition with
  | step operation rest =>
    cases operation with
    | tick advance =>
      cases advance with
      | current pump =>
        have same := rebind_pump pump
        subst same
        exact ⟨rfl, ClientCapacity.quiet_pump rest rebind_quiet⟩

/-- Expiry stops the address and restarts acquisition in the actual
model, without waiting for any queued output to be drained. -/
theorem model_expiry :
    (client exampleClient).step exampleEntropy rebinding (.tick 450000) =
      (some .consumed, expired) := by
  apply clientReport_of_step expiry_allowed
  apply clientStep_eq expiry_allowed
  intro o t transition
  cases transition with
  | step operation rest =>
    cases operation with
    | tick advance =>
      cases advance with
      | current pump =>
        have same := ClientOutputBound.due_expiry (l := candidateLease) (by decide) (by decide) pump
        change _ = expired at same
        subst same
        exact ⟨rfl, ClientCapacity.quiet_pump rest expired_quiet⟩

/-- The accepted run starts empty, acquires and renews the lease, then
rebinds and expires it. The final three deadline steps need no drains. -/
theorem client_lifecycle :
    ClientRun exampleClient exampleEntropy
      [.command (.boot (some savedLease)), .drain, .receive ackMessage,
        .probe 0xc000020a .clear, .tick 1800000, .tick 1350000, .tick 450000]
      [.consumed, .output (some (.send rebootRequest)), .consumed, .consumed,
        .consumed, .consumed, .consumed] expired ∧
    rebinding.phase = .rebinding ∧ rebinding.startedAt = 1800000 ∧
    expired.phase = .init ∧ expired.lease = none ∧
    expired.outputs.getLast? = some (.notice (.stopAddress 0xc000020a)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  exact .append (.append client_example_run.2.2.2.2.2 rebind_allowed) expiry_allowed

#print axioms model_rebind
#print axioms model_expiry
#print axioms client_lifecycle

end DhcpEngineSpec.ClientLifecycle
