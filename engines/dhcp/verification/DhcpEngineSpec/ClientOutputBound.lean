import DhcpEngineSpec.ClientOutputCapacity

namespace DhcpEngineSpec.ClientOutputBound

/-- RFC 2131 section 4.4.5: a live lease owns its remaining mandatory
deadline effects. BOUND reserves T1, T2 and expiry; RENEWING reserves T2
and expiry; all other live phases reserve expiry. -/
def reserved (s : ClientState) : Nat :=
  if s.lease.isSome then
    if s.phase == .bound then 3 else if s.phase == .renewing then 2 else 1
  else 0

def charge (s : ClientState) : Nat := s.outputs.length + reserved s

private theorem reserved_le (s : ClientState) : reserved s ≤ 3 := by
  unfold reserved
  split_ifs <;> omega

private theorem ordinary_charge {s t : ClientState}
    (growth : t.outputs.length ≤ s.outputs.length + 3) :
    charge t ≤ s.outputs.length + 6 := by
  have slots := reserved_le t
  unfold charge
  omega

private theorem timer_charge {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientTimer c r s t) (hs : charge s ≤ c.outputCapacity) :
    charge t ≤ c.outputCapacity := by
  cases h
  case expire l _ lease =>
    have slots : 1 ≤ reserved s := by
      simp only [reserved, lease, Option.isSome_some, reduceIte]
      split_ifs <;> omega
    simp only [charge, expireClient, restartClient, List.length_append,
      List.length_cons, List.length_nil] at ⊢
    simp only [reserved, Option.isSome_none, Bool.false_eq_true, reduceIte]
    unfold charge at hs
    omega
  case candidateExpire _ =>
    simpa [charge, restartClient, reserved] using (Nat.le_trans (Nat.le_add_right _ _) hs)
  case renew l kind lease =>
    have phase : s.phase = .bound := by
      grind (splits := 32) only [timerKind]
    simpa [charge, reserved, beginRenewal, newTransaction, emitClient,
      scheduleRenewal, lease, phase, Nat.add_assoc] using hs
  case rebind l kind lease =>
    have phase : s.phase = .bound ∨ s.phase = .renewing := by
      grind (splits := 32) only [timerKind]
    rcases phase with phase | phase
    all_goals
      simp only [charge, reserved, beginRenewal, newTransaction, emitClient,
        scheduleRenewal, lease, phase] at hs ⊢
      simp_all
    all_goals omega
  all_goals
    apply Nat.le_trans (ordinary_charge ?_) (by assumption : s.outputs.length + 6 ≤ c.outputCapacity)
    simp only [chooseOffer, startClient, retryClient, giveUpClient, newTransaction,
      scheduleRenewal, scheduleRetry, emitClient, restartClient]
    repeat' split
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
    apply Nat.le_trans (ordinary_charge ?_) room
    simp only [collectOffer, informAck, nakClient, acceptAck,
      expireClient, restartClient]
    repeat' split
    all_goals cases s.lease <;> simp_all <;> omega

private theorem bind_charge (c : ClientConfig) (s : ClientState) (l : Lease) :
    charge (bindClient c s l) ≤ s.outputs.length + 6 := by
  apply ordinary_charge
  simp only [bindClient]
  repeat' split
  all_goals simp

private theorem decline_charge (c : ClientConfig) (r : Entropy) (s : ClientState) (l : Lease) :
    charge (declineClient c r s l) ≤ s.outputs.length + 6 := by
  apply ordinary_charge
  simp [declineClient, restartClient, emitClient]

private theorem boot_charge (r : Entropy) (s : ClientState) (saved : Option Lease) :
    charge (bootClient r s saved) = s.outputs.length := by
  cases saved with
  | none => simp [charge, bootClient, restartClient, reserved]
  | some l =>
    dsimp only [bootClient]
    split <;> simp [charge, restartClient, reserved]

private theorem changed_charge (r : Entropy) (s : ClientState) :
    charge (bootClient r { s with lease := none, outputs := s.outputs ++
      (s.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } s.lease) ≤
      s.outputs.length + 6 := by
  rw [boot_charge]
  cases s.lease <;> simp

private theorem inform_charge (c : ClientConfig) (r : Entropy) (s : ClientState) (a : Dhcp.IPv4) :
    charge (startInform c r s a) ≤ s.outputs.length + 6 := by
  apply ordinary_charge
  simp only [startInform, newTransaction, emitClient, scheduleRetry]
  cases s.lease <;> simp

private theorem renewal_charge (c : ClientConfig) (r : Entropy) (s : ClientState)
    (l : Lease) (rebinding : Bool) :
    charge (beginRenewal c r s l rebinding) ≤ s.outputs.length + 6 := by
  apply ordinary_charge
  simp [beginRenewal, newTransaction, emitClient, scheduleRenewal]

private theorem release_charge (c : ClientConfig) (s : ClientState) (l : Lease) :
    charge (releaseClient c s l) ≤ s.outputs.length + 6 := by
  apply ordinary_charge
  simp [releaseClient, emitClient]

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
    simp_all [charge, reserved]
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
  | nil => simp [charge, reserved]
  | append _ step ih => exact transition_charge step ih

/-- RFC 2131 section 4.4.5: no FIFO pressure can preserve an expired
lease. Every permitted pump at that instant takes the expiry transition. -/
theorem due_expiry {c : ClientConfig} {r : Entropy} {s t : ClientState} {l : Lease}
    (lease : s.lease = some l) (due : reached s.now l.expires = true)
    (pump : ClientPump c r s t) : t = expireClient r s l := by
  have kind : timerKind c s = some .expire := by simp [timerKind, lease, due]
  cases pump with
  | done _ quiet => simp_all
  | full _ _ notExpired _ _ _ => exact False.elim (notExpired kind)
  | step timer rest =>
    cases timer <;> simp_all
    apply ClientCapacity.quiet_pump rest
    simp [timerKind, expireClient, restartClient, reached]
    omega

private theorem timer_prefix {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (timer : ClientTimer c r s t) : s.outputs <+: t.outputs := by
  cases timer <;>
    simp only [expireClient, restartClient, beginRenewal, chooseOffer, startClient,
      retryClient, giveUpClient, newTransaction, scheduleRenewal, scheduleRetry, emitClient]
  all_goals repeat' split
  all_goals simp

private theorem pump_prefix {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (pump : ClientPump c r s t) : s.outputs <+: t.outputs := by
  induction pump with
  | done => exact List.prefix_refl _
  | full => exact List.prefix_refl _
  | step timer _ ih => exact (timer_prefix timer).trans ih

/-- RFC 2131 section 4.4.5: T1 emits its renewal request even when
ordinary admission is full. Later internal work cannot remove that send. -/
theorem due_renewal {c : ClientConfig} {r : Entropy} {s t : ClientState} {l : Lease}
    (lease : s.lease = some l) (due : timerKind c s = some .renew)
    (pump : ClientPump c r s t) :
    (beginRenewal c r s l false).outputs <+: t.outputs := by
  cases pump with
  | done _ quiet => simp_all
  | full _ _ _ _ notRenew _ => exact False.elim (notRenew due)
  | step timer rest =>
    cases timer <;> simp_all
    exact pump_prefix rest

/-- RFC 2131 section 4.4.5: T2 likewise emits the rebinding request from
its reserved slot, independently of ordinary FIFO pressure. -/
theorem due_rebinding {c : ClientConfig} {r : Entropy} {s t : ClientState} {l : Lease}
    (lease : s.lease = some l) (due : timerKind c s = some .rebind)
    (pump : ClientPump c r s t) :
    (beginRenewal c r s l true).outputs <+: t.outputs := by
  cases pump with
  | done _ quiet => simp_all
  | full _ _ _ _ _ notRebind => exact False.elim (notRebind due)
  | step timer rest =>
    cases timer <;> simp_all
    exact pump_prefix rest

#print axioms output_bounded
#print axioms due_expiry
#print axioms due_renewal
#print axioms due_rebinding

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

private def config : ClientConfig := { discoveryConfig with outputCapacity := 6 }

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
  phase := .rebinding
  lease := some lease
  outputs := List.replicate 5 (.notice .failedAndRestarting) }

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

/-- Preserve the former BOUND expiry case as well: even an undersized
restored state must stop the address immediately. It cannot pass the new
setup minimum, but expiry itself does not depend on ordinary admission. -/
theorem original_bound_expiry :
    let oldConfig := { config with outputCapacity := 4 }
    let before : ClientState := {
      now := 4999, phase := .bound, lease := some lease,
      outputs := List.replicate 3 (.notice .failedAndRestarting) }
    let after := expireClient discoveryEntropy { before with now := 5000 } lease
    ClientTransition oldConfig discoveryEntropy before (.tick 1) .consumed after ∧
    after.lease = none ∧ after.outputs.length = 4 := by
  dsimp only
  refine ⟨?_, rfl, by decide⟩
  exact .step (.tick (.current
    (.step (.expire _ lease rfl rfl) (.done _ rfl)))) (.done _ rfl)

private def beforeT1 : ClientState := {
  now := 2499
  phase := .bound
  lease := some lease
  outputs := List.replicate 3 (.notice .failedAndRestarting) }

private def afterT1 : ClientState :=
  beginRenewal config discoveryEntropy { beforeT1 with now := 2500 } lease false

private def afterT2 : ClientState :=
  beginRenewal config discoveryEntropy { afterT1 with now := 4000 } lease true

private def afterExpiry : ClientState :=
  expireClient discoveryEntropy { afterT2 with now := 5000 } lease

/-- A saturated six-slot budget executes all remaining lease deadlines
without a drain: renewal, rebinding and expiry each consume one reserved
slot. The clock advances normally and ordinary admission stays full. -/
theorem reserved_deadlines :
    charge beforeT1 = config.outputCapacity ∧
    ¬ ClientOutputRoom config beforeT1 ∧
    ClientTransition config discoveryEntropy beforeT1 (.tick 1) .consumed afterT1 ∧
    afterT1.phase = .renewing ∧ charge afterT1 = config.outputCapacity ∧
    ClientTransition config discoveryEntropy afterT1 (.tick 1500) .consumed afterT2 ∧
    afterT2.phase = .rebinding ∧ charge afterT2 = config.outputCapacity ∧
    ClientTransition config discoveryEntropy afterT2 (.tick 1000) .consumed afterExpiry ∧
    afterExpiry.lease = none ∧ afterExpiry.outputs.length = config.outputCapacity := by
  refine ⟨by decide, by decide, ?_, rfl, by decide, ?_, rfl, by decide, ?_, rfl, by decide⟩
  · have pump : ClientPump config discoveryEntropy { beforeT1 with now := 2500 } afterT1 :=
      .step (.renew _ lease rfl rfl) (.done _ rfl)
    exact .step (.tick (.current pump)) (.done _ rfl)
  · have pump : ClientPump config discoveryEntropy { afterT1 with now := 4000 } afterT2 :=
      .step (.rebind _ lease rfl rfl) (.done _ rfl)
    exact .step (.tick (.current pump)) (.done _ rfl)
  · have pump : ClientPump config discoveryEntropy { afterT2 with now := 5000 } afterExpiry :=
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
#print axioms original_bound_expiry
#print axioms reserved_deadlines
#print axioms drain_resume

end DhcpEngineSpec.ClientOutputBound
