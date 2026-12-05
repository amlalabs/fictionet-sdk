import FictionetEngineDhcp.Groups.Client_fire_ordinary
import DhcpEngine.Effect.Result

/-! # `Client::fire_ordinary`, the one place proofs read it

Form: not yet the method's form: one lemma per outcome (`fire_ordinary_full`, `fire_ordinary_true`, `fire_ordinary_false_room`, `fire_ordinary_false`), no Run + iff.

`fire_ordinary` runs a start, a choice, a retransmission or a give-up only
when the output queue has room (`Client.output_room`): with none it fires
nothing (`fire_ordinary_full`); answering `true` it ran the timer's code
(`fire_ordinary_true`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

section Moved_2808

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.fire_ordinary` with no room for an output fires nothing. -/
theorem fire_ordinary_full (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.output_room asRef cl inst c = ok false) :
    Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c) := by
  unfold Client.fire_ordinary
  rw [h, bind_ok]
  rfl

end Moved_2808

end DhcpClientTimers

namespace DhcpClientStart

section Moved_8223

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.fire_ordinary` answering true found output room. -/
theorem fire_ordinary_true (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (true, c₁)) :
    Client.output_room asRef cl inst c = ok true ∧
      (match t with
        | .Choose => ∃ row, Client.first_acceptable asRef cl inst c = ok row ∧
            ((row < OFFERS ∧ Client.choose asRef cl inst EInst c entropy row = ok c₁) ∨
              (¬ row < OFFERS ∧ c₁ = { c with choose_at := none }))
        | .Start => Client.start asRef cl inst EInst c entropy = ok c₁
        | .Retry => Client.retry asRef cl inst EInst c entropy = ok c₁
        | _ => Client.give_up asRef cl inst EInst c entropy = ok c₁) := by
  unfold Client.fire_ordinary at h
  obtain ⟨b, hb, h⟩ := DhcpEffect.bind_eq_ok.mp h
  cases b with
  | false => simp at h
  | true =>
    rw [ite_eq_left rfl] at h
    refine ⟨hb, ?_⟩
    cases t
    case Choose =>
      obtain ⟨row, hrow, h⟩ := DhcpEffect.bind_eq_ok.mp h
      refine ⟨row, hrow, ?_⟩
      by_cases hr : row < OFFERS
      · rw [ite_eq_left hr] at h
        obtain ⟨c2, hc2, h⟩ := DhcpEffect.bind_eq_ok.mp h
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h
        exact Or.inl ⟨hr, hc2⟩
      · rw [ite_eq_right hr] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
        exact Or.inr ⟨hr, h.symm⟩
    all_goals
      obtain ⟨c2, hc2, h⟩ := DhcpEffect.bind_eq_ok.mp h
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact hc2

/-- `Client.fire_ordinary` answering false found no output room and left
the client as it was. -/
theorem fire_ordinary_false_room (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c₁)) :
    c₁ = c ∧ Client.output_room asRef cl inst c = ok false := by
  unfold Client.fire_ordinary at h
  obtain ⟨b, hb, h⟩ := DhcpEffect.bind_eq_ok.mp h
  cases b with
  | false =>
    rw [ite_eq_right (by simp)] at h
    exact ⟨(Prod.mk.inj (DhcpEffect.ok_inj h)).2.symm, hb⟩
  | true =>
    rw [ite_eq_left rfl] at h
    exfalso
    cases t
    case Choose =>
      obtain ⟨row, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
      by_cases hr : row < OFFERS
      · rw [ite_eq_left hr] at h
        obtain ⟨c2, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
        cases (Prod.mk.inj (DhcpEffect.ok_inj h)).1
      · rw [ite_eq_right hr] at h
        cases (Prod.mk.inj (DhcpEffect.ok_inj h)).1
    all_goals
      obtain ⟨c2, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
      cases (Prod.mk.inj (DhcpEffect.ok_inj h)).1

/-- `Client.fire_ordinary` answering false left the client as it was. -/
theorem fire_ordinary_false (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c₁)) : c₁ = c :=
  (fire_ordinary_false_room asRef cl inst EInst entropy c c₁ t h).1

end Moved_8223

end DhcpClientStart
