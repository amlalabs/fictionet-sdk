import FictionetEngineDhcp.Groups.Client_advance
import DhcpEngine.Effect.Result

/-! # `Client::advance`, the one place proofs read it

Form: Run + iff (`TickRun`, `tick_effect`).

`advance` moves the clock by `ms` and runs the pump, for a client within its
limits (`Client.within`) whose clock stays below `LIMIT`; otherwise it
answers `false` and changes nothing. `tick_effect` states a run as
`TickRun`. It is the only proof that unfolds `Client.advance`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The elapsed interval fits between the current reading and the limit. -/
structure Fits (current ms limit left : U64) : Prop where
  bound : LIMIT = ok limit
  room : limit.val = left.val + current.val
  near : ¬ ms > left

/-- A run of `Client::advance`: one constructor per outcome. -/
inductive TickRun (c : Client B M O Q V W S) (entropy : E) (ms : U64) :
    Bool × Client B M O Q V W S → Prop
  | outside (within : Client.within asRef cl inst c = ok false) : TickRun c entropy ms (false, c)
  | too_far {i left : U64} (within : Client.within asRef cl inst c = ok true)
      (limit : LIMIT = ok i) (room : i.val = left.val + c.now.val) (far : ms > left) :
      TickRun c entropy ms (false, c)
  | ticked {i left now : U64} {c₁ : Client B M O Q V W S}
      (within : Client.within asRef cl inst c = ok true)
      (fits : Fits c.now ms i left)
      (now_val : now.val = c.now.val + ms.val)
      (pump : Client.pump asRef cl inst EInst { c with now := now } entropy = ok c₁) :
      TickRun c entropy ms (true, c₁)

/-- The effect lemma of `Client::advance`. -/
theorem tick_effect (c : Client B M O Q V W S) (entropy : E) (ms : U64)
    (r : Bool × Client B M O Q V W S) :
    Client.advance asRef cl inst EInst c entropy ms = ok r ↔
      TickRun asRef cl inst EInst c entropy ms r := by
  unfold Client.advance
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .outside hw
    · simp only [↓reduceIte] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      obtain ⟨left, hl, h⟩ := bind_eq_ok.mp h
      have v := sub_val hl
      by_cases hf : ms > left
      · simp only [hf, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .too_far hw hi v hf
      · simp only [hf, ↓reduceIte] at h
        obtain ⟨n, hn, h⟩ := bind_eq_ok.mp h
        obtain ⟨c₁, hp, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .ticked hw ⟨hi, v, hf⟩ (add_val hn) hp
  · intro run
    cases run with
    | outside hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | @too_far i left hw hi hroom hf =>
      simp only [hw, bind_ok, ↓reduceIte]
      rw [hi, bind_ok, (u64_sub_iff i c.now left).mpr hroom, bind_ok]
      simp only [hf, ↓reduceIte]
    | @ticked i left n c₁ hw fits hn hp =>
      simp only [hw, bind_ok, ↓reduceIte]
      rw [fits.bound, bind_ok, (u64_sub_iff i c.now left).mpr fits.room, bind_ok]
      simp only [fits.near, ↓reduceIte]
      rw [(u64_add_iff c.now ms n).mpr hn, bind_ok, hp, bind_ok]

end DhcpEffect
