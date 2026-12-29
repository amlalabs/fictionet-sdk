import FictionetEngineDhcp.Groups.Client_received_mask
import DhcpEngine.Effect.Result

/-! # `Client::received_mask`, the one place proofs read it

Form: Run + iff (`ReceivedMaskRun`, `received_mask_effect`).

`received_mask` reads the subnet mask (option 1) as a word (`Client.word`)
when the message carries it as a valid parameter (`Client.parameter`).
`received_mask_effect` states a run as `ReceivedMaskRun`. It is the only
proof that unfolds `Client.received_mask`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- A run of `Client::received_mask`: one constructor per outcome. -/
inductive ReceivedMaskRun (c : Client B M O Q V W S) (m : Received B) :
    Option U32 × Client B M O Q V W S → Prop
  | invalid {c₁ : Client B M O Q V W S}
      (param : Client.parameter asRef cl inst c m 1#u8 = ok (false, c₁)) :
      ReceivedMaskRun c m (none, c₁)
  | read {c₁ : Client B M O Q V W S} {r : Option U32 × Client B M O Q V W S}
      (param : Client.parameter asRef cl inst c m 1#u8 = ok (true, c₁))
      (word : Client.word asRef cl inst c₁ m 1#u8 = ok r) :
      ReceivedMaskRun c m r

/-- The effect lemma of `Client::received_mask`. -/
theorem received_mask_effect (c : Client B M O Q V W S) (m : Received B)
    (r : Option U32 × Client B M O Q V W S) :
    Client.received_mask asRef cl inst c m = ok r ↔ ReceivedMaskRun asRef cl inst c m r := by
  unfold Client.received_mask
  constructor
  · intro h
    obtain ⟨⟨b, c₁⟩, hp, h⟩ := bind_eq_ok.mp h
    cases b with
    | false => rw [← ok_inj h]; exact .invalid hp
    | true => exact .read hp h
  · intro run
    cases run with
    | invalid hp => exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | read hp hw => exact bind_eq_ok.mpr ⟨_, hp, hw⟩

end DhcpEffect
