import FictionetEngineDhcp.Groups.Client_drain
import DhcpEngine.Effect.Result

/-! # `Client::drain`, the one place proofs read it

Form: Run + iff (`DrainRun`, `drain_effect`).

`drain` takes the oldest output (`Queue.pop`) from a client within its
limits (`Client.within`). An output taken lowers the release count ahead of
the queue by one when it is above zero (`aheadAfter`) and runs the pump; an
empty queue gives nothing. A client outside its limits gives nothing and
changes nothing. `drain_effect` states a run as `DrainRun`. It is the only
proof that unfolds `Client.drain`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The release count ahead of the queue after one output is taken. -/
def aheadAfter (c : Client B M V D W S OFFERS OUT) : Result Usize :=
  if c.release_ahead > 0#usize then c.release_ahead - 1#usize else ok c.release_ahead

/-- A run of `Client::drain`: one constructor per outcome. -/
inductive DrainRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Option (Output B) × Client B M V D W S OFFERS OUT → Prop
  | outside (within : Client.within asRef cl inst c = ok false) : DrainRun c entropy (none, c)
  | empty {q : fictionet_core.queue.Queue (Output B) OUT}
      (within : Client.within asRef cl inst c = ok true)
      (pop : fictionet_core.queue.Queue.pop c.outputs = ok (none, q)) :
      DrainRun c entropy (none, { c with outputs := q })
  | taken {q : fictionet_core.queue.Queue (Output B) OUT} {x : Output B} {ra : Usize}
      {c₁ : Client B M V D W S OFFERS OUT}
      (within : Client.within asRef cl inst c = ok true)
      (pop : fictionet_core.queue.Queue.pop c.outputs = ok (some x, q))
      (ahead : aheadAfter c = ok ra)
      (pump : Client.pump asRef cl inst EInst { c with outputs := q, release_ahead := ra } entropy
        = ok c₁) :
      DrainRun c entropy (some x, c₁)

/-- The effect lemma of `Client::drain`. -/
theorem drain_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (r : Option (Output B) × Client B M V D W S OFFERS OUT) :
    Client.drain asRef cl inst EInst c entropy = ok r ↔ DrainRun asRef cl inst EInst c entropy r := by
  unfold Client.drain
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .outside hw
    · simp only [↓reduceIte] at h
      obtain ⟨⟨o, q⟩, hp, h⟩ := bind_eq_ok.mp h
      cases o with
      | none =>
        rw [← ok_inj h]
        exact .empty hw hp
      | some x =>
        obtain ⟨ra, hra, h⟩ := bind_eq_ok.mp h
        obtain ⟨c₁, hpump, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .taken hw hp hra hpump
  · intro run
    cases run with
    | outside hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | empty hw hp =>
      simp only [hw, bind_ok, ↓reduceIte]
      exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | taken hw hp hra hpump =>
      simp only [hw, bind_ok, ↓reduceIte]
      exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, hra, bind_eq_ok.mpr ⟨_, hpump, rfl⟩⟩⟩

end DhcpEffect
