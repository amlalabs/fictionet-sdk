import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L2Loops
import CoreProofs.Lemmas.Loop.Admissible

/-! # `Dns::close_idle`, the one place proofs read it

`close_idle` (`closeIdle`) walks the connection table by position from 0:
`close_if_idle` at each position, staying at a position whose connection
closed and moving past one that stayed (`CloseIdleSteps`).
`close_idle_effect` states a run as that walk; this file is the only one
that unfolds `tick.Dns.close_idle` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- The walk of `close_idle` over the connection table from position `at`
to its end: `close_if_idle` at each position, staying at a position whose
connection closed. -/
inductive CloseIdleSteps : Dns L S A C Q P X → Usize → Dns L S A C Q P X → Prop
  | done {s : Dns L S A C Q P X} {at_ : Usize} (past : ¬ at_ < s.connection_count) :
      CloseIdleSteps s at_ s
  | closed {s s1 s' : Dns L S A C Q P X} {at_ : Usize} (within : at_ < s.connection_count)
      (close : tick.Dns.close_if_idle s at_ = ok (true, s1)) (rest : CloseIdleSteps s1 at_ s') :
      CloseIdleSteps s at_ s'
  | kept {s s1 s' : Dns L S A C Q P X} {at_ at1 : Usize} (within : at_ < s.connection_count)
      (close : tick.Dns.close_if_idle s at_ = ok (false, s1)) (next : at_ + 1#usize = ok at1)
      (rest : CloseIdleSteps s1 at1 s') :
      CloseIdleSteps s at_ s'

/-- The fields of a resolver as the loop answers them. -/
private def closeIdleOut (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups, s.rtts, s.connections, s.opening)

private theorem close_idle_loop_of_steps {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : CloseIdleSteps s at_ s') :
    tick.Dns.close_idle_loop s at_ = ok (closeIdleOut s') := by
  induction steps with
  | done past =>
    rw [tick.Dns.close_idle_loop]
    simp only [past, ↓reduceIte]
    rfl
  | closed within close _ ih =>
    rw [tick.Dns.close_idle_loop]
    simp only [within, ↓reduceIte, close, bind_ok, bind_tc_ok, uncurry_apply_pair, eq_self_iff_true]
    exact ih
  | kept within close next _ ih =>
    rw [tick.Dns.close_idle_loop]
    simp only [within, ↓reduceIte, close, bind_ok, bind_tc_ok, uncurry_apply_pair,
      Bool.false_eq_true,
      next]
    exact ih

private theorem steps_of_close_idle_loop :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, tick.Dns.close_idle_loop s at_ = ok r →
      ∃ s', CloseIdleSteps s at_ s' ∧ r = closeIdleOut s' := by
  apply tick.Dns.close_idle_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, f s at_ = ok r →
      ∃ s', CloseIdleSteps s at_ s' ∧ r = closeIdleOut s')
  · exact Loop.answers_admissible2 (fun (s : Dns L S A C Q P X) (at_ : Usize) r =>
      ∃ s', CloseIdleSteps s at_ s' ∧ r = closeIdleOut s')
  · intro f ih s at_ r h
    dsimp only at h
    by_cases within : at_ < s.connection_count
    · simp only [within, ↓reduceIte] at h
      obtain ⟨⟨b, s1⟩, close, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases b with
      | true =>
        simp only [eq_self_iff_true, ↓reduceIte] at h
        obtain ⟨s', rest, hr⟩ := ih s1 at_ r h
        exact ⟨s', .closed within close rest, hr⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨at1, next, h⟩ := bind_ok_inv h
        obtain ⟨s', rest, hr⟩ := ih s1 at1 r h
        exact ⟨s', .kept within close next rest, hr⟩
    · simp only [within, ↓reduceIte] at h
      exact ⟨s, .done within, (ok_inj h).symm⟩

private theorem close_idle_of_steps {s s' : Dns L S A C Q P X}
    (steps : CloseIdleSteps s 0#usize s') : tick.Dns.close_idle s = ok s' := by
  unfold tick.Dns.close_idle
  simp only [close_idle_loop_of_steps steps, closeIdleOut, bind_ok, bind_tc_ok, uncurry_apply_pair]

private theorem steps_of_close_idle {s s' : Dns L S A C Q P X}
    (h : tick.Dns.close_idle s = ok s') : CloseIdleSteps s 0#usize s' := by
  unfold tick.Dns.close_idle at h
  obtain ⟨r, loop, h⟩ := bind_ok_inv h
  obtain ⟨s1, walk, rfl⟩ := steps_of_close_idle_loop _ _ r loop
  simp only [closeIdleOut, uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact walk

/-- The effect lemma of `Dns::close_idle`: a run is the walk from position
0. -/
theorem close_idle_effect (s s' : Dns L S A C Q P X) :
    tick.Dns.close_idle s = ok s' ↔ CloseIdleSteps s 0#usize s' :=
  ⟨steps_of_close_idle, close_idle_of_steps⟩

end DnsEffect.Tick
