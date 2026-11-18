import DhcpEngineSpec.ClientCapacity

namespace DhcpEngineSpec.ClientOutputCapacity

/-- RFC 2131 sections 4.1 and 4.4.1: the former unbuffered timer rules,
restricted to the start and retry paths exercised below. They retain the
old guards and effects explicitly so the counterexample survives a fix. -/
inductive ReplayTimer (c : ClientConfig) (r : Entropy) :
    ClientState → ClientState → Prop where
  | start (s : ClientState) : timerKind c s = some .start →
      ReplayTimer c r s (startClient c r s)
  | retry (s : ClientState) : timerKind c s = some .retry →
      ReplayTimer c r s (retryClient c r s)

inductive ReplayPump (c : ClientConfig) (r : Entropy) :
    ClientState → ClientState → Prop where
  | done (s : ClientState) : timerKind c s = none → ReplayPump c r s s
  | step {s t u : ClientState} : ReplayTimer c r s t →
      ReplayPump c r t u → ReplayPump c r s u

/-- The old tick reconstructs all elapsed instants before it returns. -/
inductive ReplayAdvance (c : ClientConfig) (r : Entropy) :
    Nat → ClientState → ClientState → Prop where
  | zero {s t} : ReplayPump c r s t → ReplayAdvance c r 0 s t
  | succ {n s t u} : ReplayPump c r s t →
      ReplayAdvance c r n { t with now := t.now + 1 } u →
      ReplayAdvance c r (n + 1) s u

inductive ReplayOperation (c : ClientConfig) (r : Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | boot {s t saved} : ReplayPump c r s t → t.phase = .stopped →
      ReplayOperation c r s (.command (.boot saved)) .consumed (bootClient r t saved)
  | tick {s t ms} : ReplayAdvance c r ms s t →
      ReplayOperation c r s (.tick ms) .consumed t

inductive ReplayTransition (c : ClientConfig) (r : Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | step {s t u action observation} : ReplayOperation c r s action observation t →
      ReplayPump c r t u → ReplayTransition c r s action observation u

inductive ReplayRun (c : ClientConfig) (r : Entropy) :
    List ClientAction → List ClientObservation → ClientState → Prop where
  | nil : c.Sound → ReplayRun c r [] [] {}
  | append {actions observations s t a o} : ReplayRun c r actions observations s →
      ReplayTransition c r s a o t →
      ReplayRun c r (actions ++ [a]) (observations ++ [o]) t

def discoveryConfig : ClientConfig := {
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  clientId := none
  prl := none
  vendorClass := none
  requestedIp := none
  requestedLease := none
  knownServer := none
  maximumSize := 576
  canReceiveUnconfiguredUnicast := false
  defaults := []
  recognizedVendors := []
  acceptableServers := none
  requiredOfferParameters := []
  minimumOfferLease := .seconds 1
  collectMilliseconds := 10000
  requestAttempts := 4
  rebootFallback := false }

def discoveryEntropy : Entropy := {
  word := fun _ => 0
  bounded := fun _ n => ⟨0, Nat.zero_lt_succ n⟩ }

theorem discoveryConfig_sound : discoveryConfig.Sound := by
  simp only [ClientConfig.Sound, discoveryConfig]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    ClientCapacity.recommended_sound, ClientCapacity.recommended_interval,
    by decide, by simp, by simp, by decide, by decide⟩

private def Ready (s : ClientState) : Prop :=
  s.phase = .selecting ∧ s.lease = none ∧ s.candidate = none ∧
    s.offers = [] ∧ ∃ target, s.nextAt = some target ∧ s.now < target

private theorem quiet {s : ClientState} (h : Ready s) : timerKind discoveryConfig s = none := by
  obtain ⟨hp, hl, hc, ho, target, ht, hn⟩ := h
  simp [timerKind, hp, hl, hc, ho, reached, ht, Nat.not_le.mpr hn]

private theorem quiet_until {s : ClientState} (h : Ready s) {target : Nat}
    (ht : s.nextAt = some target) {now : Nat} (hn : now < target) :
    timerKind discoveryConfig { s with now := now } = none := by
  exact quiet ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, target, ht, hn⟩

private theorem retry_due {s : ClientState} (h : Ready s) {target : Nat}
    (ht : s.nextAt = some target) :
    timerKind discoveryConfig { s with now := target } = some .retry := by
  obtain ⟨hp, hl, hc, ho, _⟩ := h
  simp [timerKind, hp, hl, hc, ho, reached, ht]

private theorem retry_ready (s : ClientState) (hp : s.phase = .selecting)
    (hl : s.lease = none) (hc : s.candidate = none) (ho : s.offers = []) :
    Ready (retryClient discoveryConfig discoveryEntropy s) ∧
      (retryClient discoveryConfig discoveryEntropy s).outputs.length = s.outputs.length + 1 := by
  have positive : 0 < recommendedBackoff s.tries ⟨0, by decide⟩ := by
    have power : 1 ≤ 2 ^ s.tries := Nat.one_le_pow s.tries 2 (by decide)
    simp only [recommendedBackoff_eq, retryCenter_eq]
    omega
  simp [Ready, retryClient, hp, hl, hc, ho, scheduleRetry, emitClient, discoveryConfig, discoveryEntropy]
  exact positive

private theorem quiet_advance (n : Nat) (s t : ClientState)
    (quiet : ∀ i < n, timerKind discoveryConfig { s with now := s.now + i } = none)
    (last : ReplayPump discoveryConfig discoveryEntropy { s with now := s.now + n } t) :
    ReplayAdvance discoveryConfig discoveryEntropy n s t := by
  induction n generalizing s with
  | zero => simpa using ReplayAdvance.zero last
  | succ n ih =>
    refine .succ (.done s (by simpa using quiet 0 (by omega))) ?_
    apply ih
    · intro i hi
      have h := quiet (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using last

private theorem next_retry {s : ClientState} (h : Ready s) :
    ∃ ms t, ReplayTransition discoveryConfig discoveryEntropy s (.tick ms) .consumed t ∧
      Ready t ∧ t.outputs.length = s.outputs.length + 1 ∧
      ReplayAdvance discoveryConfig discoveryEntropy ms s t := by
  obtain ⟨target, ht, hn⟩ := h.2.2.2.2
  let due := { s with now := target }
  let t := retryClient discoveryConfig discoveryEntropy due
  have result := retry_ready due h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have pump : ReplayPump discoveryConfig discoveryEntropy due t :=
    .step (.retry due (retry_due h ht)) (.done t (quiet result.1))
  have advance : ReplayAdvance discoveryConfig discoveryEntropy (target - s.now) s t := by
    apply quiet_advance
    · intro i hi
      apply quiet_until h ht
      omega
    · simpa [Nat.add_sub_of_le (Nat.le_of_lt hn)] using pump
  exact ⟨target - s.now, t, .step (.tick advance) (.done t (quiet result.1)),
    result.1, result.2, advance⟩

private def boot : ClientState := bootClient discoveryEntropy {} none
private def started : ClientState := startClient discoveryConfig discoveryEntropy { boot with now := 1000 }

private theorem started_ready : Ready started :=
  ⟨rfl, rfl, rfl, rfl, 4000, rfl, by decide +kernel⟩

private theorem booted : ReplayTransition discoveryConfig discoveryEntropy {}
    (.command (.boot none)) .consumed boot :=
  .step (.boot (.done _ rfl) rfl) (.done _ rfl)

private theorem startup_advance : ReplayAdvance discoveryConfig discoveryEntropy 1000 boot started := by
  have start : ReplayPump discoveryConfig discoveryEntropy { boot with now := 1000 } started :=
    .step (.start _ rfl) (.done _ (quiet started_ready))
  apply quiet_advance
  · intro i hi
    simp [timerKind, boot, bootClient, restartClient, discoveryEntropy, reached, Nat.not_le.mpr hi]
  · exact start

private theorem startup :
    ReplayRun discoveryConfig discoveryEntropy [.command (.boot none), .tick 1000]
      [.consumed, .consumed] started := by
  exact .append (.append (.nil discoveryConfig_sound) booted)
    (.step (.tick startup_advance) (.done _ (quiet started_ready)))

private theorem flood_run (n : Nat) :
    ∃ actions observations s, ReplayRun discoveryConfig discoveryEntropy actions observations s ∧
      Ready s ∧ s.outputs.length = n + 1 := by
  induction n with
  | zero => exact ⟨_, _, started, startup, started_ready, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨actions, observations, s, run, ready, length⟩ := ih
    obtain ⟨ms, t, step, next, size, _⟩ := next_retry ready
    exact ⟨_, _, t, .append run step, next, by omega⟩

/-- RFC 2131 sections 4.1 and 4.4.1 keep discovery retransmitting when no
server responds. The current tick contract queues every retry despite an
undrained consumer, so a fixed sound configuration exceeds every output
bound in a finite run, without any received packet. -/
theorem outputs_unbounded (bound : Nat) :
    ∃ actions observations s, discoveryConfig.Sound ∧
      ReplayRun discoveryConfig discoveryEntropy actions observations s ∧ bound < s.outputs.length := by
  obtain ⟨actions, observations, s, run, _, length⟩ := flood_run bound
  exact ⟨actions, observations, s, discoveryConfig_sound, run, by omega⟩

#print axioms outputs_unbounded

private theorem pump_trans {s t u : ClientState} (h : ReplayPump discoveryConfig discoveryEntropy s t)
    (next : ReplayPump discoveryConfig discoveryEntropy t u) : ReplayPump discoveryConfig discoveryEntropy s u := by
  induction h with
  | done => exact next
  | step timer _ ih => exact .step timer (ih next)

private theorem advance_prepend {n : Nat} {s t u : ClientState}
    (h : ReplayPump discoveryConfig discoveryEntropy s t) (next : ReplayAdvance discoveryConfig discoveryEntropy n t u) :
    ReplayAdvance discoveryConfig discoveryEntropy n s u := by
  cases next with
  | zero pump => exact .zero (pump_trans h pump)
  | succ pump rest => exact .succ (pump_trans h pump) rest

private theorem advance_append {m n : Nat} {s t u : ClientState}
    (h : ReplayAdvance discoveryConfig discoveryEntropy m s t) (next : ReplayAdvance discoveryConfig discoveryEntropy n t u) :
    ReplayAdvance discoveryConfig discoveryEntropy (m + n) s u := by
  induction h with
  | zero pump => simpa using advance_prepend pump next
  | succ pump rest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ReplayAdvance.succ pump (ih next)

private theorem flood_advance (n : Nat) :
    ∃ ms s, ReplayAdvance discoveryConfig discoveryEntropy ms boot s ∧
      Ready s ∧ s.outputs.length = n + 1 := by
  induction n with
  | zero => exact ⟨1000, started, startup_advance, started_ready, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨ms, s, advance, ready, length⟩ := ih
    obtain ⟨more, t, _, next, size, advanceNext⟩ := next_retry ready
    exact ⟨ms + more, t, advance_append advance advanceNext, next, by omega⟩

/-- One delayed clock call, following boot, already requires arbitrarily
many historical retransmissions before it can return. Checking admission
only between public calls therefore cannot bound the required output. -/
theorem one_tick_unbounded (bound : Nat) :
    ∃ ms s, ReplayRun discoveryConfig discoveryEntropy [.command (.boot none), .tick ms]
      [.consumed, .consumed] s ∧ bound < s.outputs.length := by
  obtain ⟨ms, s, advance, ready, length⟩ := flood_advance bound
  exact ⟨ms, s, .append (.append (.nil discoveryConfig_sound) booted)
    (.step (.tick advance) (.done _ (quiet ready))), by omega⟩

#print axioms one_tick_unbounded

end DhcpEngineSpec.ClientOutputCapacity
