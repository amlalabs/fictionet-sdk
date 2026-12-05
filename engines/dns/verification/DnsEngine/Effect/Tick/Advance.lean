import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L2Loops
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Tick.Expire

/-! # `Dns::advance`, the one place proofs read it

`advance` moves the clock on by `elapsed`, then walks the lookup list by
position: `expire` at each position, staying at a position whose lookup
left the list and moving past one that stayed (`AdvanceSteps`), and at the
end drops the opens past their deadline (`table::remove` with `Expired`).
`advance_effect` states a run as `AdvanceRun`; this file is the only one
that unfolds `tick.Dns.advance` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- The walk of `advance` over the lookup list from position `at` to its
end: `expire` at each position, staying at a position whose lookup left. -/
inductive AdvanceSteps : Dns L S A C Q P X → Usize → Dns L S A C Q P X → Prop
  | done {s : Dns L S A C Q P X} {at_ : Usize} (past : ¬ at_ < s.lookups.count) :
      AdvanceSteps s at_ s
  | left {s s1 s' : Dns L S A C Q P X} {at_ : Usize} (within : at_ < s.lookups.count)
      (expire : tick.Dns.expire s at_ = ok (true, s1)) (rest : AdvanceSteps s1 at_ s') :
      AdvanceSteps s at_ s'
  | kept {s s1 s' : Dns L S A C Q P X} {at_ at1 : Usize} (within : at_ < s.lookups.count)
      (expire : tick.Dns.expire s at_ = ok (false, s1)) (next : at_ + 1#usize = ok at1)
      (rest : AdvanceSteps s1 at1 s') :
      AdvanceSteps s at_ s'

/-- What a run of `advance` did: the clock moved on, the walk over the
lookups, then the expired opens dropped. -/
inductive AdvanceRun (s : Dns L S A C Q P X) (elapsed : U64) : Dns L S A C Q P X → Prop
  | run {now : U64} {s1 : Dns L S A C Q P X} {count : Usize} {opening : Array Open C}
      (clock : s.now + elapsed = ok now)
      (walk : AdvanceSteps { s with now := now } 0#usize s1)
      (drop : table.remove Open.Insts.CoreMarkerCopy
        table.Expired.Insts.Fictionet_engine_dnsTableTestOpen s1.opening s1.opening_count
        s1.now = ok (count, opening)) :
      AdvanceRun s elapsed { s1 with opening_count := count, opening := opening }

/-- The fields of a resolver as the loop answers them. -/
private def advanceOut (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups.rows, s.lookups.order, s.lookups.count, s.rtts,
    s.connections, s.opening)

private theorem advance_loop_of_steps {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : AdvanceSteps s at_ s') : tick.Dns.advance_loop s at_ = ok (advanceOut s') := by
  induction steps with
  | done past =>
    rw [tick.Dns.advance_loop]
    simp only [past, ↓reduceIte]
    rfl
  | left within expire _ ih =>
    rw [tick.Dns.advance_loop]
    simp only [within, ↓reduceIte, expire, bind_ok, bind_tc_ok, uncurry_apply_pair,
      eq_self_iff_true]
    exact ih
  | kept within expire next _ ih =>
    rw [tick.Dns.advance_loop]
    simp only [within, ↓reduceIte, expire, bind_ok, bind_tc_ok, uncurry_apply_pair,
      Bool.false_eq_true,
      next]
    exact ih

private theorem steps_of_advance_loop :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, tick.Dns.advance_loop s at_ = ok r →
      ∃ s', AdvanceSteps s at_ s' ∧ r = advanceOut s' := by
  apply tick.Dns.advance_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) (at_ : Usize) r, f s at_ = ok r →
      ∃ s', AdvanceSteps s at_ s' ∧ r = advanceOut s')
  · exact l2_answers_admissible (fun (s : Dns L S A C Q P X) (at_ : Usize) r =>
      ∃ s', AdvanceSteps s at_ s' ∧ r = advanceOut s')
  · intro f ih s at_ r h
    dsimp only at h
    by_cases within : at_ < s.lookups.count
    · simp only [within, ↓reduceIte] at h
      obtain ⟨⟨b, s1⟩, expire, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases b with
      | true =>
        simp only [eq_self_iff_true, ↓reduceIte] at h
        obtain ⟨s', rest, hr⟩ := ih s1 at_ r h
        exact ⟨s', .left within expire rest, hr⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨at1, next, h⟩ := bind_ok_inv h
        obtain ⟨s', rest, hr⟩ := ih s1 at1 r h
        exact ⟨s', .kept within expire next rest, hr⟩
    · simp only [within, ↓reduceIte] at h
      exact ⟨s, .done within, (ok_inj h).symm⟩

private theorem advance_of_run {s s' : Dns L S A C Q P X} {elapsed : U64}
    (run : AdvanceRun s elapsed s') : tick.Dns.advance s elapsed = ok s' := by
  cases run with
  | run clock walk drop =>
    unfold tick.Dns.advance
    simp only [clock, bind_ok, bind_tc_ok, advance_loop_of_steps walk, advanceOut,
      uncurry_apply_pair,
      drop]

private theorem run_of_advance {s s' : Dns L S A C Q P X} {elapsed : U64}
    (h : tick.Dns.advance s elapsed = ok s') : AdvanceRun s elapsed s' := by
  unfold tick.Dns.advance at h
  obtain ⟨now, clock, h⟩ := bind_ok_inv h
  obtain ⟨r, loop, h⟩ := bind_ok_inv h
  obtain ⟨s1, walk, rfl⟩ := steps_of_advance_loop _ _ r loop
  simp only [advanceOut, uncurry_apply_pair] at h
  obtain ⟨⟨count, opening⟩, drop, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact .run clock walk drop

/-- The effect lemma of `Dns::advance`. -/
theorem advance_effect (s s' : Dns L S A C Q P X) (elapsed : U64) :
    tick.Dns.advance s elapsed = ok s' ↔ AdvanceRun s elapsed s' :=
  ⟨run_of_advance, advance_of_run⟩

/-- The walk of `advance` changes the lookups, the client credits and the
output queue only. -/
theorem AdvanceSteps.same {s s' : Dns L S A C Q P X} {at_ : Usize}
    (steps : AdvanceSteps s at_ s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits, DnsPart.output] → p.Same s s' := by
  induction steps with
  | done => intro p _; exact DnsPart.Same.refl p _
  | left _ expire _ ih =>
    exact l2_same_trans ((expire_effect _ _ _ _).mp expire).same ih (fun p hp => hp.elim id id)
  | kept _ expire _ _ ih =>
    exact l2_same_trans ((expire_effect _ _ _ _).mp expire).same ih (fun p hp => hp.elim id id)

/-- `advance` changes the clock, the lookups, the client credits, the output
queue and the open table and its count only. -/
theorem AdvanceRun.same {s s' : Dns L S A C Q P X} {elapsed : U64}
    (run : AdvanceRun s elapsed s') :
    ∀ p, p ∉ [DnsPart.now, DnsPart.lookups, DnsPart.client_credits, DnsPart.output,
      DnsPart.opening, DnsPart.opening_count] → p.Same s s' := by
  cases run with
  | @run now s1 count opening _ walk _ =>
    have h1 : ∀ p, p ∉ [DnsPart.now] → p.Same s { s with now := now } := by dns_same
    have h2 := l2_same_trans h1 walk.same (l := [DnsPart.now, DnsPart.lookups,
      DnsPart.client_credits, DnsPart.output]) (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)
    have h3 : ∀ p, p ∉ [DnsPart.opening, DnsPart.opening_count] →
        p.Same s1 { s1 with opening_count := count, opening := opening } := by dns_same
    exact l2_same_trans h2 h3 (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)

end DnsEffect.Tick
