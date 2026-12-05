import FictionetEngineDhcp.Groups.Client_fire_ordinary
import DhcpEngine.Effect.Result

/-! # `Client::pump`'s loop, the one place proofs read it

The pump fires due timers (`Client.fire`) for at most `rounds` rounds; a
round with nothing due ends it. `pump_loop_effect` states a run as
`PumpLoopRun`, one constructor per round's outcome; `pump_eq` and
`pump_effect` say `pump` is three rounds. These are the only proofs that unfold `Client.pump_loop`
and `Client.pump`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of the pump's loop from `c` with `r` rounds left. -/
inductive PumpLoopRun (entropy : E) :
    Client B M V D W S OFFERS OUT → U8 → Client B M V D W S OFFERS OUT → Prop
  | spent {c : Client B M V D W S OFFERS OUT} {r : U8} (rounds : ¬ r > 0#u8) :
      PumpLoopRun entropy c r c
  | idle {c c₁ c₂ : Client B M V D W S OFFERS OUT} {r : U8} (rounds : r > 0#u8)
      (fire : Client.fire asRef cl inst EInst c entropy = ok (false, c₁))
      (rest : PumpLoopRun entropy c₁ 0#u8 c₂) : PumpLoopRun entropy c r c₂
  | fired {c c₁ c₂ : Client B M V D W S OFFERS OUT} {r r₁ : U8} (rounds : r > 0#u8)
      (fire : Client.fire asRef cl inst EInst c entropy = ok (true, c₁))
      (left : r.val = r₁.val + 1)
      (rest : PumpLoopRun entropy c₁ r₁ c₂) : PumpLoopRun entropy c r c₂

private theorem to_run (entropy : E) : ∀ (k : Nat) (r : U8) (c c' : Client B M V D W S OFFERS OUT),
    r.val ≤ k → Client.pump_loop asRef cl inst EInst c entropy r = ok c' →
      PumpLoopRun asRef cl inst EInst entropy c r c'
  | 0, r, c, c', hr, h => by
    have hn : ¬ r > 0#u8 := by
      intro hg
      have := (UScalar.lt_equiv _ _).1 hg
      have h0 : (0#u8).val = 0 := rfl
      omega
    unfold Client.pump_loop at h
    simp only [hn, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .spent hn
  | k + 1, r, c, c', hr, h => by
    unfold Client.pump_loop at h
    by_cases hg : r > 0#u8
    · simp only [hg, ↓reduceIte] at h
      obtain ⟨⟨b, c₁⟩, hf, h⟩ := bind_eq_ok.mp h
      cases b with
      | true =>
        obtain ⟨r₁, hr₁, h⟩ := bind_eq_ok.mp h
        have v := sub_val hr₁
        have h1 : (1#u8).val = 1 := rfl
        exact .fired hg hf (by omega) (to_run entropy k r₁ c₁ c' (by omega) h)
      | false =>
        exact .idle hg hf (to_run entropy k 0#u8 c₁ c' (by have h0 : (0#u8).val = 0 := rfl; omega) h)
    · simp only [hg, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .spent hg

private theorem of_run (entropy : E) {c c' : Client B M V D W S OFFERS OUT} {r : U8}
    (run : PumpLoopRun asRef cl inst EInst entropy c r c') :
    Client.pump_loop asRef cl inst EInst c entropy r = ok c' := by
  induction run with
  | spent hn =>
    unfold Client.pump_loop
    simp only [hn, ↓reduceIte]
  | idle hg hf _ ih =>
    unfold Client.pump_loop
    simp only [hg, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hf, ih⟩
  | @fired c c₁ c₂ r r₁ hg hf hs _ ih =>
    unfold Client.pump_loop
    simp only [hg, ↓reduceIte]
    have h1 : (1#u8).val = 1 := rfl
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (U8.sub_spec (x := r) (y := 1#u8) (by omega))
    have e : z = r₁ := UScalar.eq_of_val_eq (by have := hzv; simp at this; omega)
    subst e
    exact bind_eq_ok.mpr ⟨_, hf, bind_eq_ok.mpr ⟨_, hz, ih⟩⟩

/-- The effect lemma of the pump's loop. -/
theorem pump_loop_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (r : U8)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.pump_loop asRef cl inst EInst c entropy r = ok c' ↔
      PumpLoopRun asRef cl inst EInst entropy c r c' :=
  ⟨to_run asRef cl inst EInst entropy r.val r c c' le_rfl, of_run asRef cl inst EInst entropy⟩

/-- `Client::pump` is three rounds of its loop. -/
theorem pump_eq (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client.pump asRef cl inst EInst c entropy =
      Client.pump_loop asRef cl inst EInst c entropy 3#u8 := by
  unfold Client.pump
  rfl

/-- `Client::pump` runs its loop from three rounds. -/
theorem pump_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.pump asRef cl inst EInst c entropy = ok c' ↔
      PumpLoopRun asRef cl inst EInst entropy c 3#u8 c' := by
  rw [pump_eq]
  exact pump_loop_effect asRef cl inst EInst c entropy 3#u8 c'

/-- The pump's loop with nothing left to run. -/
theorem pump_loop_zero (entropy : E) (c : Client B M V D W S OFFERS OUT) :
    Client.pump_loop asRef cl inst EInst c entropy 0#u8 = ok c :=
  (pump_loop_effect asRef cl inst EInst c entropy 0#u8 c).mpr (.spent (by decide))

end DhcpEffect
