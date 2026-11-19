import DhcpClientProbe
import DhcpClientCommand

/-! # The whole step

`step_spec`: the translated `Client::step`, for every Rust `Action`, from
a settled state with the invariant (`Related ∧ Inv ∧ Settled`). Either
the observation is the view (`obs`) of a spec observation and the call
is a `ClientTransition` of the spec action the Rust action stands for
(`act`) with that observation, ending in a state with `Related`, `Inv`
and `Settled` again; the transition is a `ClientTransitionFirst`, so a
choice of offer made in any of its pumps, after any action, is the first
acceptable collected offer. Or the call is `Refused`, the state unchanged, and
either the counters are past the machine domain (`ClientWithin`) or the
spec has no transition for the action. A `Blocked` observation comes
only from a Receive, carrying the message itself, or from a Probe,
carrying nothing.

`receive_step_spec`: the Receive case. Past `LIMIT` the receive is
`Refused`; inside it, `receive_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {bytes : B → Slice U8} {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E}
  {e : E} {r : DhcpEngineSpec.Entropy}

/-- The spec action a Rust action of the client `s` stands for. -/
def act (msg : Received B → DhcpEngineSpec.Message) (s : Client B OFFERS OUT) :
    Action B → DhcpEngineSpec.ClientAction
  | .Tick ms => .tick ms.val
  | .Receive m => .receive (msg m)
  | .Probe a x => .probe (w32 a) (probeResult x)
  | .Command k => .command (command msg s k)
  | .Drain => .drain

/-- The spec observation a Rust observation of a call on the client `s`
stands for; a refusal stands for none. -/
def obs (msg : Received B → DhcpEngineSpec.Message) (s : Client B OFFERS OUT) :
    Observation B → Option DhcpEngineSpec.ClientObservation
  | .Consumed => some .consumed
  | .Blocked _ => some .blocked
  | .Busy => some .busy
  | .Refused => none
  | .Output o => some (.output (o.map (output msg s.config s.fallback s.prl_filtered)))

/-- The machine domain of an action, in spec terms: the clock after a
tick, the entropy index and the try count within `LIMIT`. -/
def ClientWithin (a : DhcpEngineSpec.ClientState) : Action B → Prop
  | .Tick ms => a.now + ms.val ≤ limit ∧ a.entropyIndex ≤ limit ∧ a.tries ≤ limit
  | _ => a.now ≤ limit ∧ a.entropyIndex ≤ limit ∧ a.tries ≤ limit

theorem not_within_of {a : DhcpEngineSpec.ClientState} {x : Action B}
    (h : limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) : ¬ ClientWithin a x := by
  cases x <;> simp only [ClientWithin] <;> omega

theorem no_transition {a : DhcpEngineSpec.ClientState} {x : DhcpEngineSpec.ClientAction}
    (h : ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a x o t) :
    ∀ o t, ¬ DhcpEngineSpec.ClientTransition c r a x o t := by
  rintro o t ⟨hop, -⟩
  exact h _ _ hop

/-- `receive_step`, two-sided: `Refused`, the state unchanged, only past
`LIMIT`; otherwise `receive_spec`, with the message itself coming back
exactly when there is no room. -/
theorem receive_step_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related (msgOf bytes) c s a)
    (hi : Inv (msgOf bytes) c s a) (hset : Settled c a) (m : Received B) (hd : Decoded bytes m) :
    ∃ o s', Client.receive_step inst cl einst s e m = ok (o, s') ∧
      ((o = .Consumed ∧ ∃ a', ClientTransitionFirst c r a (.receive (msgOf bytes m))
          .consumed a' ∧ Related (msgOf bytes) c s' a' ∧ Inv (msgOf bytes) c s' a' ∧
          Settled c a') ∨
        (o = .Blocked (some m) ∧ s' = s ∧ ¬ DhcpEngineSpec.ClientRoom c a ∧
          ClientTransitionFirst c r a (.receive (msgOf bytes m)) .blocked a) ∨
        (o = .Refused ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl⟩
  unfold Client.receive_step
  rw [within_spec]
  simp only [bind_ok]
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  · obtain ⟨hn, hix, ht⟩ := hw
    simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
    obtain ⟨ret, s', hs, hres⟩ := receive_spec (inst := inst) (cl := cl) hb hf he h hi hset
      m hd
    rw [hs, bind_ok]
    rcases hres with ⟨rfl, hc⟩ | ⟨rfl, rfl, hroom, ht'⟩ | ⟨-, -, hl⟩
    · exact ⟨_, _, rfl, Or.inl ⟨rfl, hc⟩⟩
    · exact ⟨_, _, rfl, Or.inr (Or.inl ⟨rfl, rfl, hroom, ht'⟩)⟩
    · exfalso
      rw [hv.1, hv.2.1, hv.2.2] at hl
      omega
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega

/-- `step`, for every action, from a settled state with the invariant. -/
theorem step_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related (msgOf bytes) c s a)
    (hi : Inv (msgOf bytes) c s a) (hset : Settled c a) (x : Action B)
    (hx : ∀ m, x = .Receive m → Decoded bytes m) :
    ∃ o s', Client.step inst cl einst s e x = ok (o, s') ∧
      (∀ m, x = .Receive m → ∀ back, o = .Blocked back → back = some m) ∧
      (∀ back, o = .Blocked back →
        (∃ m, x = .Receive m ∧ back = some m) ∨ (∃ ad res, x = .Probe ad res ∧ back = none)) ∧
      ((∃ ob a', obs (msgOf bytes) s o = some ob ∧
          ClientTransitionFirst c r a (act (msgOf bytes) s x) ob a' ∧
          Related (msgOf bytes) c s' a' ∧ Inv (msgOf bytes) c s' a' ∧ Settled c a') ∨
        (o = .Refused ∧ s' = s ∧
          (¬ ClientWithin a x ∨
            ∀ o' t, ¬ DhcpEngineSpec.ClientTransition c r a (act (msgOf bytes) s x) o' t))) := by
  cases x with
  | Tick ms =>
    obtain ⟨b, s', hs, hres⟩ := tick_spec (inst := inst) (cl := cl) he hf h hi ms
    have hstep : Client.step inst cl einst s e (.Tick ms) =
        ok (if b then Observation.Consumed else Observation.Refused, s') := by
      unfold Client.step
      simp only [hs, bind_ok]
      cases b <;> rfl
    rw [hstep]
    rcases hres with ⟨rfl, a', -, ht, h', hi', hs'⟩ | ⟨rfl, rfl, hl⟩
    · exact ⟨_, _, rfl, fun _ hm => (by cases hm), fun _ hb => (by cases hb),
        Or.inl ⟨_, a', rfl, ht, h', hi', hs'⟩⟩
    · refine ⟨_, _, rfl, fun _ hm => (by cases hm), fun _ hb => (by cases hb),
        Or.inr ⟨rfl, rfl, Or.inl ?_⟩⟩
      simp only [ClientWithin]
      omega
  | Receive m =>
    obtain ⟨o, s', hs, hres⟩ := receive_step_spec hb hf he h hi hset m (hx m rfl)
    have hstep : Client.step inst cl einst s e (.Receive m) =
        Client.receive_step inst cl einst s e m := by
      unfold Client.step
      rfl
    rw [hstep, hs]
    rcases hres with ⟨rfl, a', ht, h', hi', hs'⟩ | ⟨rfl, rfl, -, ht⟩ | ⟨rfl, rfl, hl⟩
    · exact ⟨_, _, rfl, fun _ _ _ hb => (by cases hb), fun _ hb => (by cases hb),
        Or.inl ⟨_, a', rfl, ht, h', hi', hs'⟩⟩
    · refine ⟨_, _, rfl, fun m' hm back hb => ?_, fun back hb => Or.inl ⟨m, rfl, ?_⟩,
        Or.inl ⟨_, a, rfl, ht, h, hi, hset⟩⟩
      · cases hm
        cases hb
        rfl
      · cases hb
        rfl
    · exact ⟨_, _, rfl, fun _ _ _ hb => (by cases hb), fun _ hb => (by cases hb),
        Or.inr ⟨rfl, rfl, Or.inl (not_within_of hl)⟩⟩
  | Probe address result =>
    obtain ⟨ans, s', hs, hres⟩ := probe_spec (inst := inst) (cl := cl) he hf h hi hset
      address result
    have hstep : Client.step inst cl einst s e (.Probe address result) =
        ok (match ans with
          | .Consumed => Observation.Consumed
          | .Busy => Observation.Blocked none
          | .Refused => Observation.Refused, s') := by
      unfold Client.step
      simp only [hs, bind_ok]
      cases ans <;> rfl
    rw [hstep]
    have hm : ∀ m, (Action.Probe address result : Action B) = .Receive m → False := fun _ h => by
      cases h
    rcases hres with ⟨rfl, -, -, a', ht, h', hi', hs'⟩ | ⟨rfl, rfl, -, ht⟩ |
        ⟨rfl, rfl, -, -, ht⟩ | ⟨rfl, rfl, hl⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inl ⟨_, a', rfl, ht, h', hi', hs'⟩⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inl ⟨_, a, rfl, ht, h, hi, hset⟩⟩
    · refine ⟨_, _, rfl, fun m h => (hm m h).elim,
        fun back hb => Or.inr ⟨address, result, rfl, ?_⟩, Or.inl ⟨_, a, rfl, ht, h, hi, hset⟩⟩
      cases hb
      rfl
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inr ⟨rfl, rfl, Or.inl (not_within_of hl)⟩⟩
  | Command k =>
    obtain ⟨ans, s', hs, hres⟩ := command_spec (inst := inst) (cl := cl) he hf h hi hset k
    have hstep : Client.step inst cl einst s e (.Command k) =
        ok (match ans with
          | .Consumed => Observation.Consumed
          | .Busy => Observation.Busy
          | .Refused => Observation.Refused, s') := by
      unfold Client.step
      simp only [hs, bind_ok]
      cases ans <;> rfl
    rw [hstep]
    have hm : ∀ m, Action.Command k = Action.Receive m → False := fun _ h => by cases h
    rcases hres with ⟨rfl, a', ht, h', hi', hs'⟩ | ⟨rfl, rfl, ht⟩ | ⟨rfl, rfl, hl | hl⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inl ⟨_, a', rfl, ht, h', hi', hs'⟩⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inl ⟨_, a, rfl, ht, h, hi, hset⟩⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inr ⟨rfl, rfl, Or.inl (not_within_of hl)⟩⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inr ⟨rfl, rfl, Or.inr (no_transition hl)⟩⟩
  | Drain =>
    obtain ⟨o, s', hs, hres⟩ := step_drain_spec (inst := inst) (cl := cl) he hf h hi hset
    rw [hs]
    have hm : ∀ m, (Action.Drain : Action B) = .Receive m → False := fun _ h => by cases h
    rcases hres with ⟨rfl, -, h', hi', hs', ht⟩ | ⟨y, a', rfl, -, ht, h', hi', hs'⟩ |
        ⟨rfl, rfl, hl⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inl ⟨_, a, rfl, ht, h', hi', hs'⟩⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inl ⟨_, a', rfl, ht, h', hi', hs'⟩⟩
    · exact ⟨_, _, rfl, fun m h => (hm m h).elim, fun _ hb => (by cases hb),
        Or.inr ⟨rfl, rfl, Or.inl (not_within_of hl)⟩⟩

/-- Outside the machine domain every call is `Refused` and leaves the
state unchanged (fail closed, owner decision 1): each entry tests the
counters first, and a tick also tests the clock after it. -/
theorem step_outside {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (x : Action B) (hw : ¬ ClientWithin a x) :
    Client.step inst cl einst s e x = ok (.Refused, s) := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  have hoff : ¬ (s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit) →
      (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
    intro hl
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hcnt : ¬ ClientWithin (view msg s xs) (Action.Drain : Action B) →
      ¬ (s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit) := by
    intro hn hl
    exact hn (by simpa only [ClientWithin, view] using hl)
  cases x with
  | Tick ms =>
    simp only [ClientWithin, view] at hw
    unfold Client.step Client.tick
    rw [within_spec]
    simp only [bind_ok]
    by_cases hw' : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
    · obtain ⟨hn, hix, ht⟩ := hw'
      simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte, limit_eq, bind_ok]
      obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := 4611686018427387904#u64) (y := s.now)
        (by simp; unfold limit at hn; omega))
      have hms : ms > d := by
        apply (UScalar.lt_equiv _ _).mpr
        simp at hdv
        unfold limit at *
        omega
      simp only [hd, bind_ok, hms, ↓reduceIte]
      rfl
    · simp only [hoff hw', Bool.false_eq_true, ↓reduceIte, bind_ok]
      rfl
  | Receive m =>
    unfold Client.step Client.receive_step
    rw [within_spec]
    simp only [hoff (hcnt (by simpa only [ClientWithin] using hw)), Bool.false_eq_true,
      ↓reduceIte, bind_ok]
  | Probe ad res =>
    unfold Client.step Client.probe
    rw [within_spec]
    simp only [hoff (hcnt (by simpa only [ClientWithin] using hw)), Bool.false_eq_true,
      ↓reduceIte, bind_ok]
    rfl
  | Command k =>
    unfold Client.step Client.command
    rw [within_spec]
    simp only [hoff (hcnt (by simpa only [ClientWithin] using hw)), Bool.false_eq_true,
      ↓reduceIte, bind_ok]
    rfl
  | Drain =>
    unfold Client.step Client.drain_step
    rw [within_spec]
    simp only [hoff (hcnt (by simpa only [ClientWithin] using hw)), Bool.false_eq_true,
      ↓reduceIte, bind_ok]

end Client

end DhcpClient

#print axioms DhcpClient.receive_step_spec
#print axioms DhcpClient.step_spec
#print axioms DhcpClient.step_outside
