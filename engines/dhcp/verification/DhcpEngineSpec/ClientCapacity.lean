import DhcpEngineSpec

namespace DhcpEngineSpec.ClientCapacity

private theorem center_lower (k : Nat) :
    4000 ≤ min (4000 * 2 ^ k) 64000 := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

private theorem shifted_sum (l : List (Fin 2001)) (a : Nat) :
    (l.map (fun x => a + x.val)).sum = l.length * a + (l.map Fin.val).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem recommended_sound : BackoffSound recommendedBackoff := by
  refine ⟨4000, some 64000, 2, 1, 1000, by decide, ?_, by decide, by decide, by decide,
    ?_, ?_, ?_⟩
  · intro limit h
    cases h
    decide
  · intro k w
    have hc := center_lower k
    have hw := w.isLt
    simp only [recommendedBackoff, backoffTarget, Nat.one_pow, Nat.div_one,
      Option.map_some, Option.getD_some]
    omega
  · intro k hg
    simp only [backoffTarget, Nat.one_pow, Nat.div_one, Option.map_some, Option.getD_some] at hg
    have h0 := center_lower k
    have h1 := center_lower (k + 1)
    change ((List.finRange 2001).map
      (fun x => min (4000 * 2 ^ k) 64000 - 1000 + x.val)).sum <
      ((List.finRange 2001).map
        (fun x => min (4000 * 2 ^ (k + 1)) 64000 - 1000 + x.val)).sum
    rw [shifted_sum, shifted_sum]
    simp only [List.length_finRange]
    omega
  · intro k
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp [recommendedBackoff]⟩

theorem recommended_interval : BackoffRecommended 4000 recommendedBackoff := by
  refine ⟨by decide, by decide, ?_⟩
  intro k w
  have hc := center_lower k
  have hw := w.isLt
  simp only [recommendedBackoff]
  omega

private def config : ClientConfig := {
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
  rebootFallback := false
  offerCapacity := 2 }

private def entropy : Entropy := {
  word := fun _ => 0
  bounded := fun _ n => ⟨0, Nat.zero_lt_succ n⟩ }

private theorem config_sound : config.Sound := by
  simp only [ClientConfig.Sound, config]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    recommended_sound, recommended_interval, by decide, by simp, by simp, by decide⟩

private def boot : ClientState := bootClient entropy {} none

private def selecting : ClientState := startClient config entropy { boot with now := 1000 }

private def offer : Message := {
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0
  yiaddr := 0xc000020a
  serverId := some 0xc0000201
  leaseTime := some (.seconds 3600) }

private def flood (n : Nat) : ClientState := {
  selecting with
  offers := List.replicate n offer
  chooseAt := if n = 0 then none else some 11000 }

private theorem flood_quiet (n : Nat) : timerKind config (flood n) = none := by
  cases n <;> rfl

private theorem flood_input (n : Nat) :
    ClientInputStep config entropy (flood n) offer (flood (n + 1)) := by
  have h := ClientInputStep.offer (c := config) (r := entropy) (flood n) offer
    (by rfl) rfl
  have hn : selecting.now = 1000 := rfl
  cases n <;> simpa [collectOffer, flood, hn, config, List.replicate_succ'] using h

private theorem quiet_advance (c : ClientConfig) (r : Entropy)
    (n : Nat) (s t : ClientState)
    (quiet : ∀ i < n, timerKind c { s with now := s.now + i } = none)
    (last : ClientPump c r { s with now := s.now + n } t) :
    ClientAdvance c r n s t := by
  induction n generalizing s with
  | zero => simpa using ClientAdvance.zero last
  | succ n ih =>
    refine .succ (.done s (by simpa using quiet 0 (by omega))) ?_
    apply ih
    · intro i hi
      have h := quiet (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using last

/-- The former receive admitted an offer after timers without checking
collection storage. Other actions below are used only for the unchanged
boot and startup tick. This retains the old rule for its counterexample. -/
inductive UnbufferedTransition (c : ClientConfig) (r : Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | other {s t a o} : ClientTransition c r s a o t → (∀ m, a ≠ .receive m) →
      UnbufferedTransition c r s a o t
  | receive {s t u v m} : ClientPump c r s t → ClientInputStep c r t m u →
      ClientPump c r u v → UnbufferedTransition c r s (.receive m) .consumed v

inductive UnbufferedRun (c : ClientConfig) (r : Entropy) :
    List ClientAction → List ClientObservation → ClientState → Prop where
  | nil : c.Sound → UnbufferedRun c r [] [] {}
  | append {actions observations s t a o} : UnbufferedRun c r actions observations s →
      UnbufferedTransition c r s a o t →
      UnbufferedRun c r (actions ++ [a]) (observations ++ [o]) t

private theorem initial_runs :
    ClientRun config entropy [.command (.boot none), .tick 1000]
      [.consumed, .consumed] (flood 0) ∧
    UnbufferedRun config entropy [.command (.boot none), .tick 1000]
      [.consumed, .consumed] (flood 0) := by
  have initial : ClientRun config entropy [] [] {} := .nil config_sound
  have booted : ClientTransition config entropy {} (.command (.boot none)) .consumed boot :=
    .step (.boot (.done _ rfl) rfl) (.done _ rfl)
  have started : ClientPump config entropy { boot with now := 1000 } selecting :=
    .step (.start _ rfl) (.done _ (flood_quiet 0))
  have advance : ClientAdvance config entropy 1000 boot selecting := by
    apply quiet_advance config entropy 1000 boot selecting
    · intro i hi
      simp [timerKind, boot, bootClient, restartClient, entropy, reached, Nat.not_le.mpr hi]
    · exact started
  have ticked : ClientTransition config entropy boot (.tick 1000) .consumed (flood 0) :=
    .step (.tick advance) (.done _ (flood_quiet 0))
  refine ⟨.append (.append initial booted) ticked, ?_⟩
  exact .append (.append (.nil config_sound)
    (.other booted (by intro m h; cases h))) (.other ticked (by intro m h; cases h))

private theorem flood_run (n : Nat) :
    ∃ actions observations, UnbufferedRun config entropy actions observations (flood n) := by
  induction n with
  | zero => exact ⟨_, _, initial_runs.2⟩
  | succ n ih =>
    obtain ⟨actions, observations, run⟩ := ih
    exact ⟨_, _, .append run
      (.receive (.done _ (flood_quiet n)) (flood_input n)
        (.done _ (flood_quiet (n + 1))))⟩

/-- The former client receive retained arbitrarily many copies of one
legitimate offer before its collection timer advances. This is a finite
run from the real initial state under a proved sound configuration. -/
theorem offers_unbounded (bound : Nat) :
    ∃ actions observations s, config.Sound ∧
      UnbufferedRun config entropy actions observations s ∧ bound < s.offers.length := by
  obtain ⟨actions, observations, run⟩ := flood_run (bound + 1)
  exact ⟨actions, observations, flood (bound + 1), config_sound, run, by simp [flood]⟩

#print axioms recommended_sound
#print axioms offers_unbounded

private theorem timer_bound {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientTimer c r s t) (hs : s.offers.length ≤ c.offerCapacity) :
    t.offers.length ≤ c.offerCapacity := by
  cases h <;> first
    | exact hs
    | (repeat' first
         | split
         | simp only [expireClient, restartClient, startClient, newTransaction,
             emitClient, scheduleRetry, scheduleRenewal, retryClient, giveUpClient]
       all_goals first | exact hs | simp)

private theorem pump_bound {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientPump c r s t) :
    s.offers.length ≤ c.offerCapacity → t.offers.length ≤ c.offerCapacity := by
  induction h with
  | done => exact id
  | step timer _ ih => intro hs; exact ih (timer_bound timer hs)

private theorem advance_bound {c : ClientConfig} {r : Entropy} {s t : ClientState} {ms : Nat}
    (h : ClientAdvance c r ms s t) :
    s.offers.length ≤ c.offerCapacity → t.offers.length ≤ c.offerCapacity := by
  induction h with
  | zero pump => exact pump_bound pump
  | succ pump _ ih =>
    intro hs
    have ht := pump_bound pump hs
    exact ih ht

private theorem input_bound {c : ClientConfig} {r : Entropy} {s t : ClientState} {m : Message}
    (h : ClientInputStep c r s m t) (room : ClientRoom c s)
    (hs : s.offers.length ≤ c.offerCapacity) : t.offers.length ≤ c.offerCapacity := by
  cases h with
  | discard => exact hs
  | offer _ phase =>
    have available : s.offers.length < c.offerCapacity := room.resolve_left (by simp [phase])
    simpa [collectOffer] using Nat.succ_le_of_lt available
  | inform => exact hs
  | nak => simp [nakClient, restartClient]
  | ack =>
    simp only [acceptAck, expireClient, restartClient]
    repeat' split
    all_goals first | exact hs | simp

private theorem boot_offers (r : Entropy) (s : ClientState) (saved : Option Lease) :
    (bootClient r s saved).offers = [] := by
  cases saved with
  | none => rfl
  | some old =>
    dsimp only [bootClient]
    split <;> rfl

private theorem operation_bound {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {a : ClientAction} {o : ClientObservation} (h : ClientOperation c r s a o t)
    (hs : s.offers.length ≤ c.offerCapacity) : t.offers.length ≤ c.offerCapacity := by
  cases h with
  | tick advance => exact advance_bound advance hs
  | receive pump room input =>
    have ht := pump_bound pump hs
    exact input_bound input room ht
  | fullReceive pump _ => exact pump_bound pump hs
  | clear => simp [bindClient]
  | conflict => simp [declineClient, restartClient]
  | staleProbe pump _ => exact pump_bound pump hs
  | boot => simp [boot_offers]
  | changed => simp [boot_offers]
  | inform pump _ _ =>
    have ht := pump_bound pump hs
    exact ht
  | early pump _ _ =>
    have ht := pump_bound pump hs
    exact ht
  | release pump _ =>
    have ht := pump_bound pump hs
    exact ht
  | drainEmpty => exact hs
  | drain => exact hs

theorem transition_bound {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {a : ClientAction} {o : ClientObservation} (h : ClientTransition c r s a o t)
    (hs : s.offers.length ≤ c.offerCapacity) : t.offers.length ≤ c.offerCapacity := by
  cases h with
  | step operation pump => exact pump_bound pump (operation_bound operation hs)

/-- Every finite client schedule respects its collection capacity,
including timers, commands, probes, blocked receives and drains. -/
theorem offers_bounded {c : ClientConfig} {r : Entropy} {actions : List ClientAction}
    {observations : List ClientObservation} {s : ClientState}
    (run : ClientRun c r actions observations s) : s.offers.length ≤ c.offerCapacity := by
  induction run with
  | nil => simp
  | append _ step ih => exact transition_bound step ih

private theorem quiet_pump {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (h : ClientPump c r s t) (quiet : timerKind c s = none) : t = s := by
  cases h with
  | done => rfl
  | step timer _ => cases timer <;> simp_all

theorem full_not_consumed {c : ClientConfig} {r : Entropy} {s t : ClientState} {m : Message}
    (quiet : timerKind c s = none) (full : ¬ ClientRoom c s) :
    ¬ ClientTransition c r s (.receive m) .consumed t := by
  intro h
  cases h with
  | step operation _ =>
    cases operation with
    | receive pump room _ =>
      have same := quiet_pump pump quiet
      subst same
      exact full room

/-- Two offers fill collection; the next identical input is left with
the caller. The startup prefix is an actual valid client run. -/
theorem full_collection :
    ClientRun config entropy
      [.command (.boot none), .tick 1000, .receive offer, .receive offer, .receive offer]
      [.consumed, .consumed, .consumed, .consumed, .blocked] (flood 2) := by
  have first : ClientTransition config entropy (flood 0) (.receive offer) .consumed (flood 1) :=
    .step (.receive (.done _ (flood_quiet 0)) (by decide) (flood_input 0))
      (.done _ (flood_quiet 1))
  have second : ClientTransition config entropy (flood 1) (.receive offer) .consumed (flood 2) :=
    .step (.receive (.done _ (flood_quiet 1)) (by decide) (flood_input 1))
      (.done _ (flood_quiet 2))
  have blocked : ClientTransition config entropy (flood 2) (.receive offer) .blocked (flood 2) :=
    .step (.fullReceive (.done _ (flood_quiet 2)) (by decide)) (.done _ (flood_quiet 2))
  exact .append (.append (.append initial_runs.1 first) second) blocked

private def chooseReady : ClientState := { flood 2 with now := 11000 }
private def requesting : ClientState := chooseOffer config entropy chooseReady offer

/-- At a due collection deadline, selection runs before admission. The
same input can be consumed in REQUESTING even with the retained offers:
an additional OFFER is now ignored by the ordinary input rule. -/
theorem timer_reopens :
    ClientTransition config entropy chooseReady (.receive offer) .consumed requesting := by
  have choose : ClientTimer config entropy chooseReady requesting :=
    .choose chooseReady offer rfl (by decide) rfl (by decide)
  have normalized : ClientPump config entropy chooseReady requesting :=
    .step choose (.done _ rfl)
  have room : ClientRoom config requesting := Or.inl (by decide)
  have discarded : ClientInputStep config entropy requesting offer requesting :=
    .discard _ _ rfl
  exact .step (.receive normalized room discarded) (.done _ rfl)

theorem old_flood_rejected (actions : List ClientAction) (observations : List ClientObservation) :
    ¬ ClientRun config entropy actions observations (flood 3) := by
  intro run
  have bound := offers_bounded run
  change 3 ≤ 2 at bound
  omega

#print axioms offers_bounded
#print axioms full_not_consumed
#print axioms full_collection
#print axioms timer_reopens
#print axioms old_flood_rejected

end DhcpEngineSpec.ClientCapacity
