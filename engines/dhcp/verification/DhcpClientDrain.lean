import DhcpClientPump

/-! # The drain

`drain_spec`: the translated `drain` from a settled state (`Settled`,
in `DhcpClientPump`) is the spec's drain (RFC 2131 section 4.1): with an
empty queue, `drainEmpty`; otherwise the oldest output, with
`release_ahead` counting down (`ReleaseAhead.pop`, RFC 2131 section
4.4.6), then the pump, ending settled. Past `LIMIT` it refuses with the
state unchanged, like `tick` and `command`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- Taking the oldest output keeps the invariant, with the count lowered. -/
theorem Inv.pop {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (hi : Inv msg c s a) (i : Usize)
    (hiv : i.val = if 0 < s.release_ahead.val then s.release_ahead.val - 1 else s.release_ahead.val)
    (q : fictionet_core.queue.Queue (Output B) OUT) :
    Inv msg c { s with release_ahead := i, outputs := q } { a with outputs := a.outputs.tail } where
  within := hi.within
  started := hi.started
  requested := hi.requested
  charge := by
    have := hi.charge
    simp only [DhcpEngineSpec.ClientOutputBound.charge, DhcpEngineSpec.ClientOutputBound.reserved,
      List.length_tail] at this ⊢
    omega
  facts := hi.facts
  chosen := hi.chosen
  ahead := by
    have := hi.ahead.pop
    simp only at this ⊢
    rw [hiv]
    exact this
  candidate := hi.candidate

/-- `drain` from a settled state: with an empty queue nothing changes
(`drainEmpty`); otherwise the spec's drain then the pump, ending settled;
past `LIMIT` it refuses with the state unchanged. -/
theorem drain_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ o s', Client.drain inst cl einst s e = ok (o, s') ∧
      ((o = none ∧ a.outputs = [] ∧ Related msg c s' a ∧ Inv msg c s' a ∧ Settled c a ∧
          DhcpEngineSpec.ClientTransition c r a .drain (.output none) a) ∨
        (∃ x, o = some x ∧ a.outputs.head? = some (output msg s.config s.fallback s.prl_filtered x) ∧
          ∃ a', DhcpEngineSpec.ClientTransition c r a .drain
              (.output (some (output msg s.config s.fallback s.prl_filtered x))) a' ∧
            Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (o = none ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl⟩
  unfold Client.drain
  rw [within_spec]
  simp only [bind_ok]
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  swap
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega
  obtain ⟨hn, hix, ht⟩ := hw
  simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨q, hpop, hq'⟩ := QueueProofs.pop_spec s.outputs xs hq
  simp only [hpop, bind_ok]
  cases xs with
  | nil =>
    refine ⟨none, { s with outputs := q }, rfl, Or.inl ⟨rfl, by simp [view], ?_, ?_, hset, ?_⟩⟩
    · exact ⟨h.fixed, h.rows, [], hq', by simp [view, offers]⟩
    · exact ⟨hi.within, hi.started, hi.requested, hi.charge, hi.facts, hi.chosen, hi.ahead, hi.candidate⟩
    · exact .step (.drainEmpty _ (by simp [view])) (hset.pump r)
  | cons x rest =>
    simp only [List.head?_cons]
    obtain ⟨i, hi1, hiv⟩ : ∃ i, (if s.release_ahead > 0#usize then s.release_ahead - 1#usize
        else ok s.release_ahead) = ok i ∧
        i.val = if 0 < s.release_ahead.val then s.release_ahead.val - 1
          else s.release_ahead.val := by
      by_cases hk : 0 < s.release_ahead.val
      · have hgt : s.release_ahead > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hk
        obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.sub_spec (x := s.release_ahead) (y := 1#usize)
          (by simp; omega))
        exact ⟨j, by simp [hgt, hj], by simp [hk, hjv.1]⟩
      · have hgt : ¬ s.release_ahead > 0#usize := by
          rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hk
        exact ⟨s.release_ahead, by simp [hgt], by simp [hk]⟩
    simp only [hi1, bind_ok]
    have h1 : Related msg c { s with release_ahead := i, outputs := q }
        { view msg s (x :: rest) with outputs := (view msg s (x :: rest)).outputs.tail } :=
      ⟨h.fixed, h.rows, rest, hq', by simp [view, offers]⟩
    have hi1' := hi.pop i hiv q
    have hb : Budget 3 { view msg s (x :: rest) with
        outputs := (view msg s (x :: rest)).outputs.tail } :=
      budget_of_limit (by simpa [view] using hn) (by simpa [view] using hix)
        (by simpa [view] using ht)
    obtain ⟨s', hs', a', hp, h', hi'⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1' hb
    refine ⟨some x, s', by simp [hs'], Or.inr (Or.inl ⟨x, rfl, by simp [view], a', ?_, h', hi',
      settled_of_pump hp⟩)⟩
    refine .step (.drain _ (output msg s.config s.fallback s.prl_filtered x)
      (rest.map (output msg s.config s.fallback s.prl_filtered)) (by simp [view])) ?_
    simpa [view] using hp

/-- `drain_step`, the observation `step` reports for `Drain`: `Output
none` exactly for an empty queue (`drainEmpty`), `Output (some x)` for
the oldest output followed by the pump, ending settled, and `Refused`,
with the state unchanged, only past `LIMIT`. -/
theorem drain_step_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ obs s', Client.drain_step inst cl einst s e = ok (obs, s') ∧
      ((obs = .Output none ∧ a.outputs = [] ∧ Related msg c s' a ∧ Inv msg c s' a ∧
          Settled c a ∧ DhcpEngineSpec.ClientTransition c r a .drain (.output none) a) ∨
        (∃ x a', obs = .Output (some x) ∧
          a.outputs.head? = some (output msg s.config s.fallback s.prl_filtered x) ∧
          DhcpEngineSpec.ClientTransition c r a .drain
            (.output (some (output msg s.config s.fallback s.prl_filtered x))) a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (obs = .Refused ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl⟩
  unfold Client.drain_step
  rw [within_spec]
  simp only [bind_ok]
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  swap
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega
  obtain ⟨hn, hix, ht⟩ := hw
  simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
  obtain ⟨o, s', hd, hres⟩ := drain_spec (inst := inst) he hf hOUT h hi hset
  rw [hd]
  simp only [bind_ok]
  rcases hres with ⟨rfl, he', h', hi', hs', ht'⟩ | ⟨x, rfl, hh, a', ht', h', hi', hs'⟩ |
      ⟨-, -, hl⟩
  · exact ⟨_, _, rfl, Or.inl ⟨rfl, he', h', hi', hs', ht'⟩⟩
  · exact ⟨_, _, rfl, Or.inr (Or.inl ⟨x, a', rfl, hh, ht', h', hi', hs'⟩)⟩
  · exfalso
    rw [hv.1, hv.2.1, hv.2.2] at hl
    omega

/-- `step` on `Drain` is `drain_step`. -/
theorem step_drain (s : Client B OFFERS OUT) :
    Client.step inst cl einst s e .Drain = Client.drain_step inst cl einst s e := by
  unfold Client.step
  rfl

/-- The `Drain` case of `step`: the statement of `drain_step_spec`, over
`Client.step`. -/
theorem step_drain_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ obs s', Client.step inst cl einst s e .Drain = ok (obs, s') ∧
      ((obs = .Output none ∧ a.outputs = [] ∧ Related msg c s' a ∧ Inv msg c s' a ∧
          Settled c a ∧ DhcpEngineSpec.ClientTransition c r a .drain (.output none) a) ∨
        (∃ x a', obs = .Output (some x) ∧
          a.outputs.head? = some (output msg s.config s.fallback s.prl_filtered x) ∧
          DhcpEngineSpec.ClientTransition c r a .drain
            (.output (some (output msg s.config s.fallback s.prl_filtered x))) a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (obs = .Refused ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
  rw [step_drain]
  exact drain_step_spec he hf hOUT h hi hset

end Client

end DhcpClient

#print axioms DhcpClient.drain_spec
#print axioms DhcpClient.drain_step_spec
#print axioms DhcpClient.step_drain_spec
