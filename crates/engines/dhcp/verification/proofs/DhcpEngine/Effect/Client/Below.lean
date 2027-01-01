import DhcpEngine.Effect.Client.TimerRoom
import DhcpEngine.Effect.Client.Reasons
import FictionetEngineDhcp.Groups.Client_take_below

/-! # The clock move before accepting a server message -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpEngineRfc

namespace DhcpEffect

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

inductive BelowRun (c : Client B M O Q V W S) (t : fictionet_core.Time) (entropy : E) (m : Received B) :
    core.result.Result Unit (Received B) → Client B M O Q V W S → Prop where
  | returned (reason : clReturn asRef cl inst c.config.opened_ms.val c t) :
      BelowRun c t entropy m (.Err m) c
  | present {out last} (time : t.micros.val / 1000 = c.config.opened_ms.val + c.now.val)
      (accept : Client.accept asRef cl inst EInst c entropy m = ok (out, last)) :
      BelowRun c t entropy m out last
  | later {ms : U64} {mid out last} (time : t.micros.val / 1000 = c.config.opened_ms.val + c.now.val + ms.val)
      (positive : ms.val ≠ 0)
      (advance : Client.advance asRef cl inst EInst c entropy ms = ok (true, mid))
      (accept : Client.accept asRef cl inst EInst mid entropy m = ok (out, last)) :
      BelowRun c t entropy m out last

/-- Before the receipt, either the clock already reads the requested time
or an advance succeeded. A refusal before receipt leaves the client alone. -/
theorem below_effect (c c' : Client B M O Q V W S) (t : fictionet_core.Time) (entropy : E) (m : Received B)
    (out : core.result.Result Unit (Received B))
    (run : Client.take_below asRef cl inst EInst c t entropy m = ok (out, c')) :
    BelowRun asRef cl inst EInst c t entropy m out c' := by
  unfold Client.take_below at run
  obtain ⟨reading, hr, run⟩ := bind_eq_ok.mp run
  cases reading with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact .returned (Or.inl (backwards asRef cl inst hr))
  | some ms =>
    have time := elapsed_to_eq asRef cl inst c t ms hr
    by_cases same : ms = 0#u64
    · subst ms
      exact .present (by simpa using time) (by simpa using run)
    simp only [bne_iff_ne, ite_eq_left same] at run
    obtain ⟨room, hrm, run⟩ := bind_eq_ok.mp run
    cases room
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
      exact .returned (Or.inr (Or.inl (no_room asRef cl inst hrm)))
    simp only [↓reduceIte] at run
    obtain ⟨timers, reserve, run⟩ := bind_eq_ok.mp run
    cases timers
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
      have pos : ms.val ≠ 0 := fun h => same (UScalar.eq_of_val_eq h)
      exact .returned (Or.inr (Or.inr ⟨by omega, timer_short asRef cl inst reserve⟩))
    simp only [↓reduceIte] at run
    obtain ⟨⟨advanced, mid⟩, ha, run⟩ := bind_eq_ok.mp run
    cases advanced
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
      obtain ⟨rfl, reason⟩ := advance_refused asRef cl inst EInst time ha
      exact .returned (Or.inl reason)
    exact .later time (fun h => same (UScalar.eq_of_val_eq h)) ha run

end DhcpEffect
