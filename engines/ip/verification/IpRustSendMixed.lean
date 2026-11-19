import IpRustSend4

/-! # A send whose two addresses are of different families

`send_mixed_refines`: a request whose source and destination are of
different families can go neither as IPv4 (`Sendable4` asks for two
four-octet addresses) nor as IPv6 (`Sendable6` asks for two sixteen-octet
addresses), whole or in fragments, so the spec admits only its refusal
(`Transition.refuse`, RFC 1122 3.4). The engine hands it back refused when
the refusal fits and is busy otherwise, under `Rel` only. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

/-- A request with a four-octet and a sixteen-octet address is neither
`Sendable4` nor `Sendable6`, nor `Fragmentable4`, and every admitted step of
it is its refusal. -/
theorem admitted_send_mixed {cfg : Config} {m m' : Machine} {req : Send}
    (mixed : (req.source.length = 4 ∧ req.destination.length = 16) ∨
      (req.source.length = 16 ∧ req.destination.length = 4))
    (h : Admitted cfg m (.send req) m') :
    m' = m.emit (.refused req) ∧ m'.Fits cfg := by
  have n4 : ∀ s, ¬ Sendable4 cfg s req := fun s ok => by
    obtain ⟨_, s4, d4, _⟩ := ok; omega
  have n6 : ∀ s, ¬ Sendable6 cfg s req := fun s ok => by
    obtain ⟨_, s16, d16, _⟩ := ok; omega
  cases h with
  | accept t room =>
    cases t with
    | send4 _ _ _ _ ok => exact absurd ok (n4 m)
    | send6 _ _ _ _ ok => exact absurd ok (n6 m)
    | sendFragments4 _ _ _ _ _ _ _ valid => exact absurd valid (n4 _)
    | sendFragments6 _ _ _ _ _ _ _ valid => exact absurd valid (n6 _)
    | refuse => exact ⟨rfl, room⟩
  | congested lower => exact lower.elim

/-- Such a request may be refused: it is neither `Sendable4`, `Sendable6`
nor `Fragmentable4`. -/
theorem refusable_mixed {cfg : Config} {m : Machine} {req : Send}
    (mixed : (req.source.length = 4 ∧ req.destination.length = 16) ∨
      (req.source.length = 16 ∧ req.destination.length = 4)) :
    (¬ Sendable4 cfg m req ∧ ¬ Sendable6 cfg m req) ∧ ¬ Fragmentable4 cfg m req :=
  ⟨⟨fun ok => by obtain ⟨_, s4, d4, _⟩ := ok; omega,
    fun ok => by obtain ⟨_, s16, d16, _⟩ := ok; omega⟩,
   fun f => by obtain ⟨_, _, ⟨_, s4, d4, _⟩, _⟩ := f; omega⟩

/-- Nor `Fragmentable6`, which asks `Sendable6` of it. -/
theorem not_fragmentable6_mixed {cfg : Config} {m : Machine} {req : Send}
    (mixed : (req.source.length = 4 ∧ req.destination.length = 16) ∨
      (req.source.length = 16 ∧ req.destination.length = 4)) :
    ¬ Fragmentable6 cfg m req :=
  fun f => by obtain ⟨_, _, ⟨_, s16, d16, _⟩, _⟩ := f; omega

end IpSpec

namespace IpRust

section SendMixed
variable {B : Type} (bytes : B → List U8)

set_option maxHeartbeats 1000000 in
/-- `send` on a request whose source and destination are of different
families, clipped to its buffers as `step` does: the spec's `UpperStep`
for `Message.send`, under `Rel` only. -/
theorem send_mixed_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (mixed : isV6 r.source ≠ isV6 r.destination) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' := by
  obtain ⟨o, ho, _⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, _⟩ := held_clipped_spec bytes inst laws r.payload
  obtain ⟨r', hc, hin, hsame, -⟩ := send_clipped_spec bytes inst laws r
  have hr' : r' = { r with options := o, payload := p } := by
    unfold engine.Send.clipped at hc
    simp only [ho, hp, bind_ok, ok.injEq] at hc
    exact hc.symm
  have hsrc : r'.source = r.source := by rw [hr']
  have hdst : r'.destination = r.destination := by rw [hr']
  refine ⟨r', ?_⟩
  rw [← hsame]
  clear hr' ho hp
  have lens : ((send bytes r').source.length = 4 ∧ (send bytes r').destination.length = 16) ∨
      ((send bytes r').source.length = 16 ∧ (send bytes r').destination.length = 4) := by
    have es : (send bytes r').source = addr r.source := by rw [← hsrc]; rfl
    have ed : (send bytes r').destination = addr r.destination := by rw [← hdst]; rfl
    rw [es, ed, length_addr, length_addr]
    revert mixed
    cases isV6 r.source <;> cases isV6 r.destination <;> simp
  have budget : s.config.state_budget.val < 2 ^ 64 := by
    have := s.config.state_budget.hBounds; simpa using this
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  by_cases big : 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage
  · refine ⟨false, s, hc, by unfold send.Ip.send; rw [hu]; simp only [decide_eq_true big,
      bind_ok, ↓reduceIte], rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun ⟨m', adm⟩ => ?_⟩
    obtain ⟨rfl, fits⟩ := IpSpec.admitted_send_mixed lens adm
    have := fits.1
    rw [storage_emit, rel.storage, bv] at this
    simp only [output] at big
    omega
  · obtain ⟨c, hch, hcv⟩ := output_charge bytes laws (.Refused r') hin (by omega)
    obtain ⟨t, s', run, cfg, handles, out⟩ := emit_spec bytes inst s m rel (.Refused r') c hch
      hcv (by omega) hin trivial
    refine ⟨t, s', hc, ?_, cfg, handles, ?_⟩
    · unfold send.Ip.send
      rw [hu]; simp only [decide_eq_false big, bind_ok, Bool.false_eq_true, ↓reduceIte]
      revert mixed
      rw [← hsrc, ← hdst]
      cases r'.source <;> cases r'.destination <;> simp [isV6, run]
    · by_cases taken : t = true
      · rw [ite_yes taken] at out ⊢
        obtain ⟨fits, rel'⟩ := out
        obtain ⟨bad, whole⟩ := IpSpec.refusable_mixed (cfg := conf s.config Q S F H) (m := m) lens
        exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.refuse m _ bad whole
          (IpSpec.not_fragmentable6_mixed lens)) fits, rel'⟩
      · rw [ite_no taken] at out ⊢
        obtain ⟨same, nofit⟩ := out
        refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
        obtain ⟨rfl, fits⟩ := IpSpec.admitted_send_mixed lens adm
        exact nofit fits

end SendMixed

end IpRust

#print axioms IpSpec.admitted_send_mixed
#print axioms IpSpec.refusable_mixed
#print axioms IpRust.send_mixed_refines
