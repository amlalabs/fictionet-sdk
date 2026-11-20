import SshTransportCapacity

/-! Bound committed wire output at the writer boundary. Terminal failure
has two reserved entries and never waits for ordinary output room. -/

namespace SshSpec.Memory

open Ssh SshSpec

def OutputBounded (c : Config) (s : State) : Prop :=
  s.output.length ≤ c.outputLimit + if s.closed then 2 else 0

def Quiet (s t : State) : Prop :=
  t.output = s.output ∨ (t.closed = true ∧ t.output.length ≤ s.output.length + 2)

theorem Quiet.after {s u t : State} (q : Quiet u t) (same : u.output = s.output) : Quiet s t := by
  rcases q with unchanged | ⟨closed, bound⟩
  · exact Or.inl (unchanged.trans same)
  · exact Or.inr ⟨closed, by simpa only [same] using bound⟩

theorem quiet_bound {c : Config} {s t : State} (q : Quiet s t)
    (room : s.output.length ≤ c.outputLimit) : OutputBounded c t := by
  unfold OutputBounded
  rcases q with unchanged | ⟨closed, bound⟩
  · rw [unchanged]
    split <;> omega
  · rw [closed]
    exact bound.trans (Nat.add_le_add_right room 2)

theorem quiet_disconnect (s : State) (reason : UInt32) : Quiet s (disconnect s reason) :=
  (grow_disconnect s reason).out

theorem quiet_stop (s : State) (reason : UInt32) : Quiet s (stop s reason) :=
  (grow_stop s reason).out

theorem quiet_dh (c : Config) (s : State) (e : Int) : Quiet s (receiveDh c s e) := by
  unfold receiveDh
  repeat' first | exact quiet_disconnect _ _ | exact Or.inl rfl | split | dsimp only

theorem quiet_kexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    Quiet s (receiveKexinit c s k payload) := by
  have same : (if s.exchange.isNone then beginExchange c s else s).output = s.output := by
    split <;> rfl
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at same ⊢
  repeat' first
    | (apply (quiet_disconnect _ _).after; simpa using same)
    | (apply Or.inl; simpa using same)
    | split

theorem quiet_newkeys (s : State) : Quiet s (receiveNewkeys s) := by
  unfold receiveNewkeys
  repeat' first
    | exact quiet_disconnect _ _
    | (left; exact finishExchange_output _)
    | split

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem quiet_receiveMessage (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : Quiet s (receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | exact Or.inl rfl
    | exact quiet_stop _ _
    | exact quiet_kexinit c _ _ _
    | exact quiet_dh c _ _
    | exact quiet_newkeys _
    | (split <;> exact Or.inl rfl)

theorem quiet_receive (c : Config) (s : State) (p : Received) : Quiet s (SshSpec.receive c s p) := by
  have packet : Quiet s (receivePacket c s p) := by
    apply receivePacket_cases c s p (Quiet s)
    · exact (quiet_disconnect _ _).after rfl
    · intro _ _ _; exact Or.inl rfl
    · exact (quiet_receiveMessage _ _ _ _ _).after rfl
  have rk : (rekeyOnReceipt c (receivePacket c s p)).output = (receivePacket c s p).output := by
    simp
  rcases packet with same | ⟨closed, bound⟩
  · exact Or.inl (by rw [SshSpec.receive, rk, same])
  · exact Or.inr ⟨by simp [SshSpec.receive, closed], by rw [SshSpec.receive, rk]; exact bound⟩

end

theorem quiet_sent (c : Config) (s : State) (m : Message) : Quiet s (sentEffects c s m) := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | exact Or.inl rfl
    | exact quiet_disconnect _ _
    | exact quiet_stop _ _
    | exact quiet_dh c _ _
    | (left; exact finishExchange_output _)
    | split

theorem quiet_tick (c : Config) (s : State) (elapsed : Nat) : Quiet s (tick c s elapsed) := by
  unfold tick
  dsimp only
  repeat' first | exact quiet_disconnect _ _ | exact Or.inl rfl | split

theorem quiet_transmitted (c : Config) (s : State) (epoch bytes : Nat) :
    Quiet s (transmitted c s epoch bytes) := by
  unfold transmitted
  dsimp only
  repeat' first | exact Or.inl rfl | split

theorem forward_output (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : (forwardResult c s q accepted allocated).1.output = s.output := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)

theorem quiet_answerGlobal (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    Quiet s (answerGlobal c s accepted allocated) := by
  left
  unfold answerGlobal
  split
  · rfl
  · exact forward_output c _ _ _ _

theorem quiet_answerRequest (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    Quiet s (answerRequest c s ch accepted) := by
  left
  unfold answerRequest
  split
  · rfl
  · dsimp only
    split
    · unfold applyRequest
      split <;> rfl
    · rfl

theorem step_output_bound {c : Config} {s t : State} {i : Input}
    (step : EngineStep c s i t) (bounded : OutputBounded c s)
    (requests : Capacity.Requests.Bounded c s) :
    OutputBounded c t := by
  have live_bound (live : s.closed = false) : s.output.length ≤ c.outputLimit := by
    simpa only [OutputBounded, live, Bool.false_eq_true, ite_false, Nat.add_zero] using bounded
  cases step
  case identify room =>
    unfold outputRoom at room
    simp only [OutputBounded, List.length_append, List.length_cons, List.length_nil]
    split <;> omega
  case preamble room =>
    unfold outputRoom at room
    simp only [OutputBounded, List.length_append, List.length_cons, List.length_nil]
    split <;> omega
  case receive live _ _ _ => exact quiet_bound (quiet_receive c s _) (live_bound live)
  case process live _ _ _ _ _ _ => exact quiet_bound (grow_process c s requests).out (live_bound live)
  case flushTransport m tail live room _ _ head _ _ _ _ =>
    simp only [flushTransport, head]
    apply quiet_bound (quiet_sent c _ m)
    simp only [emit_output, List.length_append, List.length_cons, List.length_nil]
    exact Nat.succ_le_of_lt room
  case splitData peer bytes tail kind live room _ _ _ _ _ _ _ _ _ =>
    apply quiet_bound (Or.inl rfl)
    simp only [emit_output, List.length_append, List.length_cons, List.length_nil]
    exact Nat.succ_le_of_lt room
  case flushService m tail live room _ _ head _ _ _ _ =>
    simp only [flushService, head]
    apply quiet_bound (quiet_sent c _ m)
    simp only [emit_output, List.length_append, List.length_cons, List.length_nil]
    exact Nat.succ_le_of_lt room
  case tick live => exact quiet_bound (quiet_tick c s _) (live_bound live)
  case transmitted live _ => exact quiet_bound (quiet_transmitted c s _ _) (live_bound live)
  case answerGlobal live _ _ => exact quiet_bound (quiet_answerGlobal c s _ _) (live_bound live)
  case answerRequest live _ _ _ _ _ => exact quiet_bound (quiet_answerRequest c s _ _) (live_bound live)
  case answerOpen =>
    unfold answerOpen
    split
    · exact bounded
    · dsimp only
      split <;> exact bounded
  case openLocal => unfold openLocal; split <;> exact bounded
  case channelRequest => unfold localRequest; dsimp only; split <;> exact bounded
  case read => unfold readData; split <;> exact bounded
  case drainTransport out tail head =>
    unfold OutputBounded at bounded ⊢
    rw [head, List.length_cons] at bounded
    change tail.length ≤ c.outputLimit + if s.closed then 2 else 0
    omega
  case transportLost => simp [OutputBounded, stop]
  case transportLostClosed closed => simp [OutputBounded, closed]
  all_goals first
    | exact bounded
    | (apply quiet_bound (quiet_disconnect _ _); exact live_bound (by assumption))

theorem transition_output_bound {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (bounded : OutputBounded c s)
    (requests : Capacity.Requests.Bounded c s) : OutputBounded c t := by
  cases step
  case step hs => exact step_output_bound hs bounded requests
  case silentFailure =>
    rename_i t packet reason desc lang config closed farewell message notSvc hs input
    have after := step_output_bound hs bounded requests
    unfold OutputBounded at after ⊢
    simp only [closed, ite_true, farewell, List.length_append, List.length_cons,
      List.length_nil] at after ⊢
    omega
  all_goals exact bounded

theorem reachable_output_bound {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : OutputBounded c s := by
  induction reachable with
  | refl => exact Nat.zero_le _
  | tail before edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_output_bound step ih (Capacity.Requests.reachable_bound c _ before)

#print axioms reachable_output_bound

end SshSpec.Memory

namespace SshSpec.Capacity.Output

open Ssh SshSpec

def preambles (c : Config) (n : Nat) : State :=
  { initial c with output := List.replicate n (.preamble []) }

/-- The former preamble rule had no writer admission. -/
inductive LegacyPreamble (c : Config) : State → State → Prop where
  | send (s text) (live : s.closed = false) (before : s.identificationSent = false)
      (notSsh : text.take 4 ≠ «name» "SSH-")
      (utf8 : (String.fromUTF8? (ByteArray.mk text.toArray)).isSome = true)
      (line : 10 ∉ text ∧ 13 ∉ text) :
      LegacyPreamble c s { s with output := s.output ++ [.preamble text] }

theorem preambles_succ (c : Config) (n : Nat) :
    preambles c (n + 1) = { preambles c n with output := (preambles c n).output ++ [.preamble []] } := by
  simp only [preambles, List.replicate_succ']

theorem legacy_prefix (c : Config) (n : Nat) :
    Relation.ReflTransGen (LegacyPreamble c) (initial c) (preambles c n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [preambles_succ]
    exact ih.tail (.send _ [] rfl rfl (by decide) (by decide) (by simp))

theorem legacy_unbounded (c : Config) (bound : Nat) :
    ∃ s, Relation.ReflTransGen (LegacyPreamble c) (initial c) s ∧ bound < s.output.length :=
  ⟨preambles c (bound + 1), legacy_prefix c _, by simp [preambles]⟩

theorem admitted_prefix (c : Config) (valid : c.Valid) (n : Nat)
    (within : n ≤ c.outputLimit) : Steps c (initial c) (preambles c n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [preambles_succ]
    exact (ih (by omega)).tail ⟨_, _, Transition.step _ _ _ valid
      (.preamble _ [] rfl rfl (by decide) (by decide) (by simp)
        (by simpa [outputRoom, preambles] using Nat.lt_of_succ_le within))⟩

theorem full_preamble_refused (c : Config) (valid : c.Valid) :
    Transition c (preambles c c.outputLimit) (.preamble []) .refused (preambles c c.outputLimit) := by
  apply Transition.refused _ _ valid rfl
  rintro ⟨t, step⟩
  cases step with
  | preamble =>
    have room : outputRoom c (preambles c c.outputLimit) := by assumption
    simp [outputRoom, preambles] at room

/-- A full writer queue does not block terminal failure. The farewell and
close occupy the fixed reserve instead of silently dropping old output. -/
theorem full_disconnect_taken (c : Config) (valid : c.Valid) :
    let s := { preambles c c.outputLimit with identificationSent := true }
    Transition c s (.disconnect SSH_DISCONNECT_BY_APPLICATION) .none
      (disconnect s SSH_DISCONNECT_BY_APPLICATION) ∧
    (disconnect s SSH_DISCONNECT_BY_APPLICATION).output.length = c.outputLimit + 2 := by
  dsimp only
  constructor
  · exact Transition.step _ _ _ valid (.disconnect _ _ rfl (fun _ => by decide))
  · simp [disconnect, stop, emit, preambles, packetLimit, initial]

/-- An actual nonempty drain makes the full writer queue admissible again. -/
theorem drain_resumes (c : Config) (valid : c.Valid) (s : State)
    (full : s.output.length = c.outputLimit) :
    ∃ out tail, s.output = out :: tail ∧
      Transition c s .drainTransport (.transport (some out)) { s with output := tail } ∧
      outputRoom c { s with output := tail } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _⟩ := id valid
  cases head : s.output with
  | nil => simp [head] at full; omega
  | cons out tail =>
    refine ⟨out, tail, rfl, ?_, ?_⟩
    · simpa only [observe, head, List.head?_cons] using
        Transition.step _ _ _ valid (EngineStep.drainTransport s out tail head)
    · unfold outputRoom
      simp only [head, List.length_cons] at full
      change tail.length < c.outputLimit
      omega

#print axioms legacy_unbounded
#print axioms admitted_prefix
#print axioms full_preamble_refused
#print axioms full_disconnect_taken
#print axioms drain_resumes

end SshSpec.Capacity.Output
