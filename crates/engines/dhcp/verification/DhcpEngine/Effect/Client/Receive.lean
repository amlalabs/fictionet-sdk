import FictionetEngineDhcp.Groups.Client_receive
import DhcpEngine.Effect.Result

/-! # `Client::receive`, the one place proofs read it

Form: Run + iff (`ReceiveRun`, `receive_effect`).

`receive` takes a message for a client within its limits (`Client.within`)
with room to queue its answers (`Client.room`): it reads it
(`Client.input`) and runs the pump. Otherwise it hands the message back
and changes nothing. `receive_effect` states a run as `ReceiveRun`. It is
the only proof that unfolds `Client.receive`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::receive`: one constructor per outcome. -/
inductive ReceiveRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B) :
    Option (Received B) × Client B M V D W S OFFERS OUT → Prop
  | outside (within : Client.within asRef cl inst c = ok false) :
      ReceiveRun c entropy m (some m, c)
  | full (within : Client.within asRef cl inst c = ok true)
      (room : Client.room asRef cl inst c = ok false) : ReceiveRun c entropy m (some m, c)
  | taken {c₁ c₂ : Client B M V D W S OFFERS OUT}
      (within : Client.within asRef cl inst c = ok true)
      (room : Client.room asRef cl inst c = ok true)
      (input : Client.input asRef cl inst EInst c entropy m = ok c₁)
      (pump : Client.pump asRef cl inst EInst c₁ entropy = ok c₂) :
      ReceiveRun c entropy m (none, c₂)

/-- The effect lemma of `Client::receive`. -/
theorem receive_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (m : Received B)
    (r : Option (Received B) × Client B M V D W S OFFERS OUT) :
    Client.receive asRef cl inst EInst c entropy m = ok r ↔
      ReceiveRun asRef cl inst EInst c entropy m r := by
  unfold Client.receive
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
        obtain ⟨c₁, hi, h⟩ := bind_eq_ok.mp h
        obtain ⟨c₂, hp, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .taken hw hb hi hp
  · intro run
    cases run with
    | outside hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | full hw hb => simp only [hw, bind_ok, ↓reduceIte, hb, Bool.false_eq_true]
    | taken hw hb hi hp => simp only [hw, bind_ok, ↓reduceIte, hb, hi, hp]

end DhcpEffect
