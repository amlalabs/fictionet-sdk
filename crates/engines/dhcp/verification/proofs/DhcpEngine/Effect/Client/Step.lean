import DhcpEngine.Effect.Client.Reasons

/-! # A public step makes a local clock move or leaves the client alone. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpEngineRfc

namespace DhcpEffect

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

inductive StepRun (c : Client B M O Q V W S) (t : fictionet_core.Time) (entropy : E) :
    Bool → Client B M O Q V W S → Prop where
  | refused (reason : clBadTime c.config.opened_ms.val c t) : StepRun c t entropy false c
  | advanced {ms : U64} {last} (time : t.micros.val / 1000 = c.config.opened_ms.val + c.now.val + ms.val)
      (advance : Client.advance asRef cl inst EInst c entropy ms = ok (true, last)) :
      StepRun c t entropy true last

theorem step_effect (c c' : Client B M O Q V W S) (t : fictionet_core.Time) (entropy : E) (taken : Bool)
    (step : Client.step asRef cl inst EInst c t entropy = ok (taken, c')) :
    StepRun asRef cl inst EInst c t entropy taken c' := by
  unfold Client.step at step
  obtain ⟨reading, hr, run⟩ := bind_eq_ok.mp step
  cases reading with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact .refused (backwards asRef cl inst hr)
  | some ms =>
    cases taken
    · have time := elapsed_to_eq asRef cl inst c t ms hr
      obtain ⟨rfl, reason⟩ := advance_refused asRef cl inst EInst time run
      exact .refused reason
    · exact .advanced (elapsed_to_eq asRef cl inst c t ms hr) run

theorem step_of_advance (c c' : Client B M O Q V W S) (t : fictionet_core.Time) (ms : U64) (entropy : E)
    (read : Client.elapsed_to asRef cl inst c t = ok (some ms))
    (advance : Client.advance asRef cl inst EInst c entropy ms = ok (true, c')) :
    Client.step asRef cl inst EInst c t entropy = ok (true, c') := by
  rw [Client.step, read, bind_ok]
  exact advance

end DhcpEffect
