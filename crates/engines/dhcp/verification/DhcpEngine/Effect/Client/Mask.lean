import FictionetEngineDhcp.Groups.Client_mask
import DhcpEngine.Effect.Result

/-! # `Client::mask`, the one place proofs read it

Form: Run + iff (`MaskRun`, `mask_effect`).

`mask` reads the subnet mask (option 1) as a word (`Client.word`) when the
message carries it as a valid parameter (`Client.parameter`), and the
client's fallback mask otherwise. `mask_effect` states a run as `MaskRun`.
It is the only proof that unfolds `Client.mask`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::mask`: one constructor per outcome. -/
inductive MaskRun (c : Client B M V D W S OFFERS OUT) (m : Received B) :
    Option U32 × Client B M V D W S OFFERS OUT → Prop
  | fallback {c₁ : Client B M V D W S OFFERS OUT}
      (param : Client.parameter asRef cl inst c m 1#u8 = ok (false, c₁)) :
      MaskRun c m (c₁.fallback_mask, c₁)
  | read {c₁ : Client B M V D W S OFFERS OUT} {r : Option U32 × Client B M V D W S OFFERS OUT}
      (param : Client.parameter asRef cl inst c m 1#u8 = ok (true, c₁))
      (word : Client.word asRef cl inst c₁ m 1#u8 = ok r) :
      MaskRun c m r

/-- The effect lemma of `Client::mask`. -/
theorem mask_effect (c : Client B M V D W S OFFERS OUT) (m : Received B)
    (r : Option U32 × Client B M V D W S OFFERS OUT) :
    Client.mask asRef cl inst c m = ok r ↔ MaskRun asRef cl inst c m r := by
  unfold Client.mask
  constructor
  · intro h
    obtain ⟨⟨b, c₁⟩, hp, h⟩ := bind_eq_ok.mp h
    cases b with
    | false => rw [← ok_inj h]; exact .fallback hp
    | true => exact .read hp h
  · intro run
    cases run with
    | fallback hp => exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | read hp hw => exact bind_eq_ok.mpr ⟨_, hp, hw⟩

end DhcpEffect
