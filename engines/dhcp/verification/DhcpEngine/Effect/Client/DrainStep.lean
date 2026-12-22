import FictionetEngineDhcp.Groups.Client_drain
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_drain_step

/-! # `Client::drain_step`, the one place proofs read it

Form: Run + iff (`DrainStepRun`, `drain_step_effect`).

`drain_step` refuses a client outside its limits (`Client.within`) and
changes nothing; otherwise it drains (`Client.drain`) and observes what the
drain gave. `drain_step_effect` states a run as `DrainStepRun`. It is the
only proof that unfolds `Client.drain_step`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::drain_step`: one constructor per outcome. -/
inductive DrainStepRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Observation B × Client B M V D W S OFFERS OUT → Prop
  | refused (within : Client.within asRef cl inst c = ok false) :
      DrainStepRun c entropy (.Refused, c)
  | drained {o : Option (Output B)} {c₁ : Client B M V D W S OFFERS OUT}
      (within : Client.within asRef cl inst c = ok true)
      (drain : Client.drain asRef cl inst EInst c entropy = ok (o, c₁)) :
      DrainStepRun c entropy (.Output o, c₁)

/-- The effect lemma of `Client::drain_step`. -/
theorem drain_step_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (r : Observation B × Client B M V D W S OFFERS OUT) :
    Client.drain_step asRef cl inst EInst c entropy = ok r ↔
      DrainStepRun asRef cl inst EInst c entropy r := by
  unfold Client.drain_step
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .refused hw
    · simp only [↓reduceIte] at h
      obtain ⟨⟨o, c₁⟩, hd, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .drained hw hd
  · intro run
    cases run with
    | refused hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | drained hw hd =>
      simp only [hw, bind_ok, ↓reduceIte]
      exact bind_eq_ok.mpr ⟨_, hd, rfl⟩

end DhcpEffect
