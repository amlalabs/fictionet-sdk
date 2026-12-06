import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L2Loops
import CoreProofs.Lemmas.Loop.Admissible

/-! # `Dns::service`, the one place proofs read it

`service` (`Service`) walks the lookup list by position from 0:
`service_one` at each position, staying at a position whose lookup finished
and left the list and moving past one that stayed (`ServiceSteps`).
`service_effect` states a run as that walk; this file is the only one that
unfolds `tick.Dns.service` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- The walk of `service` over the lookup list from position `at` to its
end: `service_one` at each position, staying at a position whose lookup
left. -/
inductive ServiceSteps : Dns L S A C Q P X → Usize → Dns L S A C Q P X → Prop
  | done {s : Dns L S A C Q P X} {at_ : Usize} (past : ¬ at_ < s.lookups.count) :
      ServiceSteps s at_ s
  | left {s s1 s' : Dns L S A C Q P X} {at_ : Usize} (within : at_ < s.lookups.count)
      (serve : tick.Dns.service_one s at_ = ok (true, s1)) (rest : ServiceSteps s1 at_ s') :
      ServiceSteps s at_ s'
  | kept {s s1 s' : Dns L S A C Q P X} {at_ at1 : Usize} (within : at_ < s.lookups.count)
      (serve : tick.Dns.service_one s at_ = ok (false, s1)) (next : at_ + 1#usize = ok at1)
      (rest : ServiceSteps s1 at1 s') :
      ServiceSteps s at_ s'

/-- The fields of a resolver as the loop answers them. -/
private def serviceOut (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups.rows, s.lookups.order, s.lookups.count, s.rtts,
    s.connections, s.opening)

private theorem service_loop_of_steps {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : ServiceSteps s at_ s') : tick.Dns.service_loop s at_ = ok (serviceOut s') := by
  induction steps with
  | done past =>
    rw [tick.Dns.service_loop]
    simp only [past, ↓reduceIte]
    rfl
  | left within serve _ ih =>
    rw [tick.Dns.service_loop]
    simp only [within, ↓reduceIte, serve, bind_ok, bind_tc_ok, uncurry_apply_pair, eq_self_iff_true]
    exact ih
  | kept within serve next _ ih =>
    rw [tick.Dns.service_loop]
    simp only [within, ↓reduceIte, serve, bind_ok, bind_tc_ok, uncurry_apply_pair,
      Bool.false_eq_true,
      next]
    exact ih

private theorem steps_of_service_loop :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, tick.Dns.service_loop s at_ = ok r →
      ∃ s', ServiceSteps s at_ s' ∧ r = serviceOut s' := by
  apply tick.Dns.service_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, f s at_ = ok r →
      ∃ s', ServiceSteps s at_ s' ∧ r = serviceOut s')
  · exact Loop.answers_admissible2 (fun (s : Dns L S A C Q P X) (at_ : Usize) r =>
      ∃ s', ServiceSteps s at_ s' ∧ r = serviceOut s')
  · intro f ih s at_ r h
    dsimp only at h
    by_cases within : at_ < s.lookups.count
    · simp only [within, ↓reduceIte] at h
      obtain ⟨⟨b, s1⟩, serve, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases b with
      | true =>
        simp only [eq_self_iff_true, ↓reduceIte] at h
        obtain ⟨s', rest, hr⟩ := ih s1 at_ r h
        exact ⟨s', .left within serve rest, hr⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨at1, next, h⟩ := bind_ok_inv h
        obtain ⟨s', rest, hr⟩ := ih s1 at1 r h
        exact ⟨s', .kept within serve next rest, hr⟩
    · simp only [within, ↓reduceIte] at h
      exact ⟨s, .done within, (ok_inj h).symm⟩

private theorem service_of_steps {s s' : Dns L S A C Q P X}
    (steps : ServiceSteps s 0#usize s') : tick.Dns.service s = ok s' := by
  unfold tick.Dns.service
  simp only [service_loop_of_steps steps, serviceOut, bind_ok, bind_tc_ok, uncurry_apply_pair]

private theorem steps_of_service {s s' : Dns L S A C Q P X}
    (h : tick.Dns.service s = ok s') : ServiceSteps s 0#usize s' := by
  unfold tick.Dns.service at h
  obtain ⟨r, loop, h⟩ := bind_ok_inv h
  obtain ⟨s1, walk, rfl⟩ := steps_of_service_loop _ _ r loop
  simp only [serviceOut, uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact walk

/-- The effect lemma of `Dns::service`: a run is the walk from position 0. -/
theorem service_effect (s s' : Dns L S A C Q P X) :
    tick.Dns.service s = ok s' ↔ ServiceSteps s 0#usize s' :=
  ⟨steps_of_service, service_of_steps⟩

end DnsEffect.Tick
