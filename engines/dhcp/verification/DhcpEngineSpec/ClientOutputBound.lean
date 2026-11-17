import DhcpEngineSpec.ClientOutputCapacity

namespace DhcpEngineSpec.ClientOutputBound

/-- RFC 2131 section 4.4.5: a live lease owns a reserved expiry notice. -/
def charge (s : ClientState) : Nat := s.outputs.length + s.lease.toList.length

private theorem timer_charge {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientTimer c r s t) (hs : charge s ≤ c.outputCapacity) :
    charge t ≤ c.outputCapacity := by
  cases h
  case expire l _ lease =>
    simpa [charge, expireClient, restartClient, lease] using hs
  case candidateExpire _ =>
    simpa [charge, restartClient] using (Nat.le_trans (Nat.le_add_right _ _) hs)
  all_goals
    apply Nat.le_trans ?_ (by assumption : s.outputs.length + 4 ≤ c.outputCapacity)
    simp only [charge, beginRenewal, chooseOffer, startClient, retryClient,
      giveUpClient, newTransaction, scheduleRenewal, scheduleRetry,
      emitClient, restartClient]
    repeat' split
    all_goals simp only [List.length_append, List.length_cons, List.length_nil]
    all_goals cases s.lease <;> simp

private theorem pump_charge {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientPump c r s t) : charge s ≤ c.outputCapacity → charge t ≤ c.outputCapacity := by
  induction h with
  | done => exact id
  | full => exact id
  | step timer _ ih => intro hs; exact ih (timer_charge timer hs)

private theorem advance_charge {c : ClientConfig} {r : Entropy} {s t : ClientState} {ms : Nat}
    (h : ClientAdvance c r ms s t) (hs : charge s ≤ c.outputCapacity) :
    charge t ≤ c.outputCapacity := by
  cases h with
  | current pump => exact pump_charge (s := { s with now := s.now + ms }) pump hs

private theorem vendor_length (c : ClientConfig) (m : Message) :
    (vendorNotices c m).length ≤ 1 := by
  dsimp only [vendorNotices]
  split <;> simp

private theorem input_charge {c : ClientConfig} {r : Entropy} {s t : ClientState} {m : Message}
    (h : ClientInputStep c r s m t) (room : ClientOutputRoom c s)
    (hs : charge s ≤ c.outputCapacity) : charge t ≤ c.outputCapacity := by
  have vendor := vendor_length c m
  cases h
  case discard => exact hs
  all_goals
    apply Nat.le_trans ?_ room
    simp only [charge, collectOffer, informAck, nakClient, acceptAck,
      expireClient, restartClient]
    repeat' split
    all_goals cases s.lease <;> simp_all <;> omega

private theorem bind_charge (c : ClientConfig) (s : ClientState) (l : Lease) :
    charge (bindClient c s l) ≤ s.outputs.length + 4 := by
  simp only [charge, bindClient]
  repeat' split
  all_goals simp

private theorem decline_charge (c : ClientConfig) (r : Entropy) (s : ClientState) (l : Lease) :
    charge (declineClient c r s l) ≤ s.outputs.length + 4 := by
  simp [charge, declineClient, restartClient, emitClient]

private theorem boot_charge (r : Entropy) (s : ClientState) (saved : Option Lease) :
    charge (bootClient r s saved) = s.outputs.length := by
  cases saved with
  | none => rfl
  | some l =>
    dsimp only [bootClient]
    split <;> rfl

private theorem changed_charge (r : Entropy) (s : ClientState) :
    charge (bootClient r { s with lease := none, outputs := s.outputs ++
      (s.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } s.lease) ≤
      s.outputs.length + 4 := by
  rw [boot_charge]
  cases s.lease <;> simp

private theorem inform_charge (c : ClientConfig) (r : Entropy) (s : ClientState) (a : Dhcp.IPv4) :
    charge (startInform c r s a) ≤ s.outputs.length + 4 := by
  simp only [charge, startInform, newTransaction, emitClient, scheduleRetry]
  cases s.lease <;> simp

private theorem renewal_charge (c : ClientConfig) (r : Entropy) (s : ClientState)
    (l : Lease) (rebinding : Bool) :
    charge (beginRenewal c r s l rebinding) ≤ s.outputs.length + 4 := by
  simp only [charge, beginRenewal, newTransaction, emitClient, scheduleRenewal]
  cases s.lease <;> simp

private theorem release_charge (c : ClientConfig) (s : ClientState) (l : Lease) :
    charge (releaseClient c s l) ≤ s.outputs.length + 4 := by
  simp [charge, releaseClient, emitClient]

private theorem operation_charge {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {a : ClientAction} {o : ClientObservation} (h : ClientOperation c r s a o t)
    (hs : charge s ≤ c.outputCapacity) : charge t ≤ c.outputCapacity := by
  cases h with
  | tick advance => exact advance_charge advance hs
  | receive pump room input => exact input_charge input room.1 (pump_charge pump hs)
  | fullReceive pump _ => exact pump_charge pump hs
  | clear pump _ _ room => exact (bind_charge _ _ _).trans room
  | conflict pump _ _ room => exact (decline_charge _ _ _ _).trans room
  | fullProbe pump _ _ _ => exact pump_charge pump hs
  | staleProbe pump _ => exact pump_charge pump hs
  | boot pump _ room => exact (boot_charge _ _ _).le.trans (by omega)
  | changed pump room => exact (changed_charge _ _).trans room
  | inform pump _ _ room => exact (inform_charge _ _ _ _).trans room
  | early pump _ _ room => exact (renewal_charge _ _ _ _ _).trans room
  | release pump _ room => exact (release_charge _ _ _).trans room
  | busy pump _ => exact pump_charge pump hs
  | drainEmpty => exact hs
  | drain =>
    simp_all [charge]
    omega

theorem transition_charge {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {a : ClientAction} {o : ClientObservation} (h : ClientTransition c r s a o t)
    (hs : charge s ≤ c.outputCapacity) : charge t ≤ c.outputCapacity := by
  cases h with
  | step operation pump => exact pump_charge pump (operation_charge operation hs)

/-- Every finite client schedule reserves expiry and bounds actual FIFO
storage, including delayed ticks, blocked input, commands and drains. -/
theorem output_bounded {c : ClientConfig} {r : Entropy} {actions observations s}
    (run : ClientRun c r actions observations s) : charge s ≤ c.outputCapacity := by
  induction run with
  | nil => simp [charge]
  | append _ step ih => exact transition_charge step ih

/-- RFC 2131 section 4.4.5: no FIFO pressure can preserve an expired
lease. Every permitted pump at that instant takes the expiry transition. -/
theorem due_expiry {c : ClientConfig} {r : Entropy} {s t : ClientState} {l : Lease}
    (lease : s.lease = some l) (due : reached s.now l.expires = true)
    (pump : ClientPump c r s t) : t = expireClient r s l := by
  have kind : timerKind c s = some .expire := by simp [timerKind, lease, due]
  cases pump with
  | done _ quiet => simp_all
  | full _ _ notExpired _ => exact False.elim (notExpired kind)
  | step timer rest =>
    cases timer <;> simp_all
    apply ClientCapacity.quiet_pump rest
    simp [timerKind, expireClient, restartClient, reached]
    omega

#print axioms output_bounded
#print axioms due_expiry

/-- The retained old flood cannot be an execution of the corrected
client, for any schedule or entropy, once it exceeds configured storage. -/
theorem old_flood_rejected {c : ClientConfig} {r : Entropy} {actions observations s}
    (large : c.outputCapacity < s.outputs.length) :
    ¬ ClientRun c r actions observations s := by
  intro run
  have bound := output_bounded run
  unfold charge at bound
  omega

open ClientOutputCapacity (discoveryConfig discoveryEntropy discoveryConfig_sound)

theorem old_schedule_rejected : ∃ ms s,
    ClientOutputCapacity.ReplayRun discoveryConfig discoveryEntropy
      [.command (.boot none), .tick ms] [.consumed, .consumed] s ∧
    ¬ ClientRun discoveryConfig discoveryEntropy
      [.command (.boot none), .tick ms] [.consumed, .consumed] s := by
  obtain ⟨ms, s, old, large⟩ := ClientOutputCapacity.one_tick_unbounded 64
  exact ⟨ms, s, old, old_flood_rejected large⟩

private def config : ClientConfig := { discoveryConfig with outputCapacity := 4 }

private theorem config_sound : config.Sound := by
  simpa [ClientConfig.Sound, config, discoveryConfig] using discoveryConfig_sound

private def boot : ClientState := bootClient discoveryEntropy {} none
private def late : ClientState := startClient config discoveryEntropy { boot with now := 1000000 }

/-- The delayed tick does current-time work once, instead of replaying
past retransmissions. This is a real run under a sound configuration. -/
theorem late_start :
    ClientRun config discoveryEntropy [.command (.boot none), .tick 1000000]
      [.consumed, .consumed] late ∧ late.outputs.length = 1 ∧ late.now = 1000000 := by
  have booted : ClientTransition config discoveryEntropy {}
      (.command (.boot none)) .consumed boot :=
    .step (.boot (.done _ rfl) rfl (by decide)) (.done _ rfl)
  have start : ClientPump config discoveryEntropy { boot with now := 1000000 } late :=
    .step (.start _ rfl (by decide)) (.done _ rfl)
  exact ⟨.append (.append (.nil config_sound) booted)
    (.step (.tick (.current start)) (.done _ rfl)), rfl, rfl⟩

private def lease : Lease := {
  configuration := {
    address := 0xc000020a
    parameters := []
    bootServer := 0
    serverName := []
    bootFile := [] }
  server := 0xc0000201
  origin := 0
  t1 := some 2500
  t2 := some 4000
  expires := some 5000 }

private def full : ClientState := {
  now := 4999
  phase := .bound
  lease := some lease
  outputs := List.replicate 3 (.notice .failedAndRestarting) }

private def expired : ClientState :=
  expireClient discoveryEntropy { full with now := 5000 } lease

/-- Even when ordinary output cannot proceed, the live lease's reserved
notice permits expiry immediately, with no address left in use. -/
theorem full_expiry :
    charge full = config.outputCapacity ∧ ¬ ClientOutputRoom config full ∧
    ClientTransition config discoveryEntropy full (.tick 1) .consumed expired ∧
    expired.lease = none ∧ expired.outputs.length = config.outputCapacity := by
  refine ⟨rfl, by decide, ?_, rfl, rfl⟩
  have pump : ClientPump config discoveryEntropy { full with now := 5000 } expired :=
    .step (.expire _ lease rfl rfl) (.done _ rfl)
  exact .step (.tick (.current pump)) (.done _ rfl)

private def firstSend : ClientOutput := .send
  ⟨clientMessage config late .discover, clientDestination config late .discover⟩
private def cleared : ClientState := { late with outputs := [] }
private def resumed : ClientState := bootClient discoveryEntropy cleared none

/-- At full ordinary output, input remains below and a trusted command
returns busy. Draining the send restores admission for that same command. -/
theorem drain_resume (m : Message) :
    ClientTransition config discoveryEntropy late (.receive m) .blocked late ∧
    ClientRun config discoveryEntropy
      [.command (.boot none), .tick 1000000, .command .networkChanged, .drain,
        .command .networkChanged]
      [.consumed, .consumed, .busy, .output (some firstSend), .consumed] resumed := by
  have blocked : ClientTransition config discoveryEntropy late (.receive m) .blocked late :=
    .step (.fullReceive (.done _ rfl) (by decide)) (.done _ rfl)
  have busy : ClientTransition config discoveryEntropy late
      (.command .networkChanged) .busy late :=
    .step (.busy (.done _ rfl) (by decide)) (.done _ rfl)
  have drain : ClientTransition config discoveryEntropy late .drain
      (.output (some firstSend)) cleared :=
    .step (.drain _ _ [] rfl) (.done _ rfl)
  have changed : ClientTransition config discoveryEntropy cleared
      (.command .networkChanged) .consumed resumed :=
    .step (.changed (.done _ rfl) (by decide)) (.done _ rfl)
  exact ⟨blocked, .append (.append (.append late_start.1 busy) drain) changed⟩

#print axioms old_flood_rejected
#print axioms old_schedule_rejected
#print axioms late_start
#print axioms full_expiry
#print axioms drain_resume

end DhcpEngineSpec.ClientOutputBound
