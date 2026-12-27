import FictionetEngineDhcp.Groups.Client_fire_ordinary
import DhcpEngine.Effect.Result

/-! # `Client::fire_ordinary`, the one place proofs read it

Form: Run + iff (`FireOrdinaryRun`, `fire_ordinary_effect`), six outcomes.

`fire_ordinary` runs a start, a choice, a retransmission or a give-up only
when the output queue has room (`Client.output_room`): with none it fires
nothing. The choice runs `choose` on the first acceptable offer's row, or
clears the choice moment when no row is acceptable; every other timer of
this kind gives up. `fire_ordinary_effect` is the only proof that unfolds
`Client.fire_ordinary`; `fire_ordinary_full`, `fire_ordinary_true` and
`fire_ordinary_false_room` read its run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::fire_ordinary`, one constructor per outcome. -/
inductive FireOrdinaryRun (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer) :
    Bool → Client B M V D W S OFFERS OUT → Prop
  /-- No room for an output: nothing fires. -/
  | full (room : Client.output_room asRef cl inst c = ok false) :
      FireOrdinaryRun entropy c t false c
  /-- The choice, with an acceptable row: `choose` runs on it. -/
  | choose {row : Usize} {c₁ : Client B M V D W S OFFERS OUT}
      (room : Client.output_room asRef cl inst c = ok true) (timer : t = .Choose)
      (row_eq : Client.first_acceptable asRef cl inst c = ok row) (inside : row < OFFERS)
      (choose_eq : Client.choose asRef cl inst EInst c entropy row = ok c₁) :
      FireOrdinaryRun entropy c t true c₁
  /-- The choice, with no acceptable row: the choice moment is cleared. -/
  | unchosen {row : Usize}
      (room : Client.output_room asRef cl inst c = ok true) (timer : t = .Choose)
      (row_eq : Client.first_acceptable asRef cl inst c = ok row) (outside : ¬ row < OFFERS) :
      FireOrdinaryRun entropy c t true { c with choose_at := none }
  /-- The start. -/
  | start {c₁ : Client B M V D W S OFFERS OUT}
      (room : Client.output_room asRef cl inst c = ok true) (timer : t = .Start)
      (start_eq : Client.start asRef cl inst EInst c entropy = ok c₁) :
      FireOrdinaryRun entropy c t true c₁
  /-- The retransmission. -/
  | retry {c₁ : Client B M V D W S OFFERS OUT}
      (room : Client.output_room asRef cl inst c = ok true) (timer : t = .Retry)
      (retry_eq : Client.retry asRef cl inst EInst c entropy = ok c₁) :
      FireOrdinaryRun entropy c t true c₁
  /-- Every other timer: the client gives up. -/
  | giveUp {c₁ : Client B M V D W S OFFERS OUT}
      (room : Client.output_room asRef cl inst c = ok true)
      (not_choose : t ≠ .Choose) (not_start : t ≠ .Start) (not_retry : t ≠ .Retry)
      (give_up_eq : Client.give_up asRef cl inst EInst c entropy = ok c₁) :
      FireOrdinaryRun entropy c t true c₁

/-- The effect lemma of `Client::fire_ordinary`. -/
theorem fire_ordinary_effect (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (b : Bool) (c' : Client B M V D W S OFFERS OUT) :
    Client.fire_ordinary asRef cl inst EInst c entropy t = ok (b, c') ↔
      FireOrdinaryRun asRef cl inst EInst entropy c t b c' := by
  unfold Client.fire_ordinary
  constructor
  · intro h
    obtain ⟨room, hb, h⟩ := bind_eq_ok.mp h
    cases room with
    | false =>
      rw [ite_eq_right (by simp)] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .full hb
    | true =>
      rw [ite_eq_left rfl] at h
      cases t
      case Choose =>
        obtain ⟨row, hrow, h⟩ := bind_eq_ok.mp h
        by_cases hr : row < OFFERS
        · rw [ite_eq_left hr] at h
          obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact .choose hb rfl hrow hr hc2
        · rw [ite_eq_right hr] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact .unchosen hb rfl hrow hr
      case Start =>
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .start hb rfl hc2
      case Retry =>
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .retry hb rfl hc2
      all_goals
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .giveUp hb (fun e => nomatch e) (fun e => nomatch e) (fun e => nomatch e) hc2
  · intro run
    cases run with
    | full hb => rw [hb, bind_ok, ite_eq_right (by simp)]
    | choose hb ht hrow hr hc2 =>
      subst ht
      simp only [hb, bind_ok, ↓reduceIte, hrow, hr, hc2]
    | unchosen hb ht hrow hr =>
      subst ht
      simp only [hb, bind_ok, ↓reduceIte, hrow, hr]
    | start hb ht hc2 =>
      subst ht
      simp only [hb, bind_ok, ↓reduceIte, hc2]
    | retry hb ht hc2 =>
      subst ht
      simp only [hb, bind_ok, ↓reduceIte, hc2]
    | giveUp hb hc hs hr hc2 =>
      cases t
      case Choose => exact absurd rfl hc
      case Start => exact absurd rfl hs
      case Retry => exact absurd rfl hr
      all_goals simp only [hb, bind_ok, ↓reduceIte, hc2]

end DhcpEffect

namespace DhcpClientTimers

section Moved_2808

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.fire_ordinary` with no room for an output fires nothing. -/
theorem fire_ordinary_full (entropy : E) (c : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.output_room asRef cl inst c = ok false) :
    Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c) :=
  (DhcpEffect.fire_ordinary_effect asRef cl inst EInst entropy c t false c).mpr (.full h)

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
  cases (DhcpEffect.fire_ordinary_effect asRef cl inst EInst entropy c t true c₁).mp h with
  | choose hb ht hrow hr hc2 => subst ht; exact ⟨hb, _, hrow, Or.inl ⟨hr, hc2⟩⟩
  | unchosen hb ht hrow hr => subst ht; exact ⟨hb, _, hrow, Or.inr ⟨hr, rfl⟩⟩
  | start hb ht hc2 => subst ht; exact ⟨hb, hc2⟩
  | retry hb ht hc2 => subst ht; exact ⟨hb, hc2⟩
  | giveUp hb hc hs hr hc2 =>
    refine ⟨hb, ?_⟩
    cases t
    case Choose => exact absurd rfl hc
    case Start => exact absurd rfl hs
    case Retry => exact absurd rfl hr
    all_goals exact hc2

/-- `Client.fire_ordinary` answering false found no output room and left
the client as it was. -/
theorem fire_ordinary_false_room (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c₁)) :
    c₁ = c ∧ Client.output_room asRef cl inst c = ok false := by
  cases (DhcpEffect.fire_ordinary_effect asRef cl inst EInst entropy c t false c₁).mp h with
  | full hb => exact ⟨rfl, hb⟩

/-- `Client.fire_ordinary` answering false left the client as it was. -/
theorem fire_ordinary_false (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c₁)) : c₁ = c :=
  (fire_ordinary_false_room asRef cl inst EInst entropy c c₁ t h).1

end Moved_8223

end DhcpClientStart
