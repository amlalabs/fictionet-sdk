import DhcpEngine.Step.Client.Stage.Choose.Select

/-! # `ChooseOk`: a choice is the spec's `select` step, or no step

The pump round that fires `Timer.Choose` (SELECTING with an offer, the
collection window closed) takes the first acceptable offer: the spec's
`select` step on it. With no acceptable offer the client only closes the
window and waits for the backoff's next moment (RFC 2131 §4.1): no step
the RFC sees. Clones of payloads hold the same octets (`CloneLaw`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section Choose

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `ChooseOk`: the choice step of every run whose payload clones hold the
same octets. -/
theorem choose_ok_stage : ChooseOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro hlaw _ config vals entropy c c₁ g T hI hF ht hf
  obtain ⟨hp, hcand, -, -⟩ := timer_choose asRef cl inst c ht
  rw [fire_ordinary_of asRef cl inst EInst entropy c .Choose ht (Or.inr (Or.inl rfl))] at hf
  obtain ⟨hroomb, row, hrow, hcase⟩ := fire_ordinary_true asRef cl inst EInst entropy c c₁ .Choose hf
  have hroom := output_room_true asRef cl inst c hroomb _ hI.queue
  have hcfg := hI.config_eq
  subst hcfg
  rcases hcase with ⟨hlt, hch⟩ | ⟨hge, hc₁⟩
  · rcases first_acceptable_spec asRef cl inst c row hrow with hro | ⟨hlt', o, ho⟩
    · subst hro
      exact absurd hlt (fun h => by have := (UScalar.lt_equiv _ _).1 h; omega)
    · have hev : eventOf asRef cl inst c .Choose =
          some (.select (msgOf asRef o.message) c.now.val) := by
        unfold eventOf
        simp only [hrow, Result.match.ok, ho]
      rw [hev]
      exact choose_select_step asRef cl inst EInst hlaw vals entropy c c₁ g T hI hF hp hcand hroom
        row o ho hlt' hch
  · have hnone : c.offers.val[row.val]? = none := by
      rw [List.getElem?_eq_none_iff, c.offers.property]
      exact Nat.le_of_not_lt (fun h => hge ((UScalar.lt_equiv _ _).2 h))
    have hev : eventOf asRef cl inst c .Choose = none := by
      unfold eventOf
      simp only [hrow, Result.match.ok, hnone]
    rw [hev]
    subst hc₁
    refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
    unfold StageConcl
    rw [stepsOf_none asRef inst g _ rfl, List.append_nil]
    refine ⟨inv_choose_at asRef inst EInst hI, fun i hi hge' => ?_⟩
    omega

end Choose

end DhcpClientStart
