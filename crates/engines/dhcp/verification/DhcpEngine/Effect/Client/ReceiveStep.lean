import FictionetEngineDhcp.Groups.Client_receive
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_receive_step

/-! # `Client::receive_step`, the one place proofs read it

Form: Run + iff (`ReceiveStepRun`, `receive_step_effect`).

`receive_step` refuses a client outside its limits (`Client.within`) and
changes nothing; otherwise it hands the message to `Client.receive` and
observes it consumed, or blocked when `receive` handed it back.
`receive_step_effect` states a run as `ReceiveStepRun`. It is the only proof
that unfolds `Client.receive_step`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::receive_step`: one constructor per outcome. -/
inductive ReceiveStepRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B) :
    Observation B × Client B M V D W S OFFERS OUT → Prop
  | refused (within : Client.within asRef cl inst c = ok false) :
      ReceiveStepRun c entropy m (.Refused, c)
  | consumed {c₁ : Client B M V D W S OFFERS OUT}
      (within : Client.within asRef cl inst c = ok true)
      (receive : Client.receive asRef cl inst EInst c entropy m = ok (none, c₁)) :
      ReceiveStepRun c entropy m (.Consumed, c₁)
  | blocked {back : Received B} {c₁ : Client B M V D W S OFFERS OUT}
      (within : Client.within asRef cl inst c = ok true)
      (receive : Client.receive asRef cl inst EInst c entropy m = ok (some back, c₁)) :
      ReceiveStepRun c entropy m (.Blocked (some back), c₁)

/-- The effect lemma of `Client::receive_step`. -/
theorem receive_step_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (r : Observation B × Client B M V D W S OFFERS OUT) :
    Client.receive_step asRef cl inst EInst c entropy m = ok r ↔
      ReceiveStepRun asRef cl inst EInst c entropy m r := by
  unfold Client.receive_step
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .refused hw
    · simp only [↓reduceIte] at h
      obtain ⟨⟨o, c₁⟩, hr, h⟩ := bind_eq_ok.mp h
      cases o with
      | none =>
        rw [← ok_inj h]
        exact .consumed hw hr
      | some back =>
        rw [← ok_inj h]
        exact .blocked hw hr
  · intro run
    cases run with
    | refused hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | consumed hw hr =>
      simp only [hw, bind_ok, ↓reduceIte]
      exact bind_eq_ok.mpr ⟨_, hr, rfl⟩
    | blocked hw hr =>
      simp only [hw, bind_ok, ↓reduceIte]
      exact bind_eq_ok.mpr ⟨_, hr, rfl⟩

end DhcpEffect
