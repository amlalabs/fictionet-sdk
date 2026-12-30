import FictionetEngineDhcp.Groups.Client_renewable
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_apply
import FictionetEngineDhcp.Groups.Client_instruct

/-! # `Client::instruct`, the one place proofs read it

Form: Run + iff (`CommandRun`, `command_effect`).

`instruct` applies a command (`Client.apply`) for a client within its
limits (`Client.within`) with room to queue (`Client.output_room`), then
runs the pump when the command was taken. Otherwise it answers refused or
busy and changes nothing. `command_effect` states a run as `CommandRun`. It
is the only proof that unfolds `Client.instruct`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::instruct`: one constructor per outcome. -/
inductive CommandRun (c : Client B M O Q V W S) (entropy : E) (cmd : Command B) :
    Answer × Client B M O Q V W S → Prop
  | outside (within : Client.within asRef cl inst c = ok false) :
      CommandRun c entropy cmd (.Refused, c)
  | full (within : Client.within asRef cl inst c = ok true)
      (room : Client.output_room asRef cl inst c = ok false) :
      CommandRun c entropy cmd (.Busy, c)
  | busy {c₁ : Client B M O Q V W S} (within : Client.within asRef cl inst c = ok true)
      (room : Client.output_room asRef cl inst c = ok true)
      (apply : Client.apply asRef cl inst EInst c entropy cmd = ok (.Busy, c₁)) :
      CommandRun c entropy cmd (.Busy, c₁)
  | refused {c₁ : Client B M O Q V W S}
      (within : Client.within asRef cl inst c = ok true)
      (room : Client.output_room asRef cl inst c = ok true)
      (apply : Client.apply asRef cl inst EInst c entropy cmd = ok (.Refused, c₁)) :
      CommandRun c entropy cmd (.Refused, c₁)
  | consumed {c₁ c₂ : Client B M O Q V W S}
      (within : Client.within asRef cl inst c = ok true)
      (room : Client.output_room asRef cl inst c = ok true)
      (apply : Client.apply asRef cl inst EInst c entropy cmd = ok (.Consumed, c₁))
      (pump : Client.pump asRef cl inst EInst c₁ entropy = ok c₂) :
      CommandRun c entropy cmd (.Consumed, c₂)

/-- The effect lemma of `Client::instruct`. -/
theorem command_effect (c : Client B M O Q V W S) (entropy : E) (cmd : Command B)
    (r : Answer × Client B M O Q V W S) :
    Client.instruct asRef cl inst EInst c entropy cmd = ok r ↔
      CommandRun asRef cl inst EInst c entropy cmd r := by
  unfold Client.instruct
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .outside hw
    · simp only [↓reduceIte] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .full hw hb
      · simp only [↓reduceIte] at h
        obtain ⟨⟨ans, c₁⟩, ha, h⟩ := bind_eq_ok.mp h
        cases ans with
        | Consumed =>
          obtain ⟨c₂, hp, h⟩ := bind_eq_ok.mp h
          rw [← ok_inj h]
          exact .consumed hw hb ha hp
        | Busy => rw [← ok_inj h]; exact .busy hw hb ha
        | Refused => rw [← ok_inj h]; exact .refused hw hb ha
  · intro run
    cases run with
    | outside hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | full hw hb => simp only [hw, bind_ok, ↓reduceIte, hb, Bool.false_eq_true]
    | busy hw hb ha =>
      simp only [hw, bind_ok, ↓reduceIte, hb]
      exact bind_eq_ok.mpr ⟨_, ha, rfl⟩
    | refused hw hb ha =>
      simp only [hw, bind_ok, ↓reduceIte, hb]
      exact bind_eq_ok.mpr ⟨_, ha, rfl⟩
    | consumed hw hb ha hp =>
      simp only [hw, bind_ok, ↓reduceIte, hb]
      exact bind_eq_ok.mpr ⟨_, ha, bind_eq_ok.mpr ⟨_, hp, rfl⟩⟩

end DhcpEffect
