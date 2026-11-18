import DhcpClientPump

/-! # Settled states and the drain

`Settled c a`: no timer step is enabled in `a` (none due, or the due one
waits for room), so `ClientPump c r a a` for every entropy source. Every
call that ends with the pump leaves a settled state (`settled_of_pump`),
and a call that does not pump first starts the spec's transition from
there.

`drain_spec`: the translated `drain` is the spec's drain (RFC 2131
section 4.1): with an empty queue, `drainEmpty`; otherwise the oldest
output, with `release_ahead` counting down (`ReleaseAhead.pop`, RFC 2131
section 4.4.6), then the pump. Past `LIMIT` the Rust still takes the
output but does not pump. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- No timer step is enabled. -/
def Settled (c : DhcpEngineSpec.ClientConfig) (a : DhcpEngineSpec.ClientState) : Prop :=
  DhcpEngineSpec.timerKind c a = none ∨
    (¬ DhcpEngineSpec.ClientOutputRoom c a ∧
      DhcpEngineSpec.timerKind c a ≠ some .expire ∧
      DhcpEngineSpec.timerKind c a ≠ some .candidateExpire ∧
      DhcpEngineSpec.timerKind c a ≠ some .renew ∧ DhcpEngineSpec.timerKind c a ≠ some .rebind)

theorem Settled.pump {c : DhcpEngineSpec.ClientConfig} {a : DhcpEngineSpec.ClientState}
    (h : Settled c a) (r : DhcpEngineSpec.Entropy) : DhcpEngineSpec.ClientPump c r a a := by
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩
  · exact .done _ h
  · exact .full _ h1 h2 h3 h4 h5

theorem settled_of_pump {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {a b : DhcpEngineSpec.ClientState} (h : DhcpEngineSpec.ClientPump c r a b) : Settled c b := by
  induction h with
  | done _ h => exact Or.inl h
  | full _ h1 h2 h3 h4 h5 => exact Or.inr ⟨h1, h2, h3, h4, h5⟩
  | step _ _ ih => exact ih

/-- The start state is settled. -/
theorem settled_start (c : DhcpEngineSpec.ClientConfig) : Settled c {} :=
  Or.inl (by simp [DhcpEngineSpec.timerKind, DhcpEngineSpec.reached])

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

/-- `drain`: the spec's drain then pump; with an empty queue nothing
changes; past `LIMIT` the output is taken without the pump. -/
theorem drain_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ o s', Client.drain inst cl einst s e = ok (o, s') ∧
      ((o = none ∧ a.outputs = [] ∧ Related msg c s' a ∧ Inv msg c s' a ∧ Settled c a ∧
          DhcpEngineSpec.ClientTransition c r a .drain (.output none) a) ∨
        (∃ x, o = some x ∧ a.outputs.head? = some (output msg s.config s.prl_filtered x) ∧
          ((∃ a', DhcpEngineSpec.ClientTransition c r a .drain
              (.output (some (output msg s.config s.prl_filtered x))) a' ∧
              Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
            ((limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) ∧
              Related msg c s' { a with outputs := a.outputs.tail } ∧
              Inv msg c s' { a with outputs := a.outputs.tail })))) := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨q, hpop, hq'⟩ := QueueProofs.pop_spec s.outputs xs hq
  unfold Client.drain
  simp only [hpop, bind_ok]
  cases xs with
  | nil =>
    refine ⟨none, { s with outputs := q }, rfl, Or.inl ⟨rfl, by simp [view], ?_, ?_, hset, ?_⟩⟩
    · exact ⟨h.fixed, h.rows, [], hq', by simp [view, offers]⟩
    · exact ⟨hi.within, hi.started, hi.charge, hi.facts, hi.chosen, hi.ahead⟩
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
    simp only [hi1, bind_ok, within_spec]
    have h1 : Related msg c { s with release_ahead := i, outputs := q }
        { view msg s (x :: rest) with outputs := (view msg s (x :: rest)).outputs.tail } :=
      ⟨h.fixed, h.rows, rest, hq', by simp [view, offers]⟩
    have hi1' := hi.pop i hiv q
    by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
    · obtain ⟨hn, hix, ht⟩ := hw
      simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
      have hb : Budget 3 { view msg s (x :: rest) with
          outputs := (view msg s (x :: rest)).outputs.tail } :=
        budget_of_limit (by simpa [view] using hn) (by simpa [view] using hix)
          (by simpa [view] using ht)
      obtain ⟨s', hs', a', hp, h', hi'⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1' hb
      refine ⟨some x, s', by simp [hs'], Or.inr ⟨x, rfl, by simp [view], Or.inl ⟨a', ?_, h', hi',
        settled_of_pump hp⟩⟩⟩
      refine .step (.drain _ (output msg s.config s.prl_filtered x)
        (rest.map (output msg s.config s.prl_filtered)) (by simp [view])) ?_
      simpa [view] using hp
    · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
          decide (s.tries.val ≤ limit)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      refine ⟨some x, _, rfl, Or.inr ⟨x, rfl, by simp [view], Or.inr ⟨?_, h1, hi1'⟩⟩⟩
      simp only [view]
      omega

end Client

end DhcpClient

#print axioms DhcpClient.drain_spec
