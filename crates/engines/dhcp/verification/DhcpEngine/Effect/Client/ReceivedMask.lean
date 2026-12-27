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

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::received_mask`: one constructor per outcome. -/
inductive ReceivedMaskRun (c : Client B M V D W S OFFERS OUT) (m : Received B) :
    Option U32 × Client B M V D W S OFFERS OUT → Prop
  | invalid {c₁ : Client B M V D W S OFFERS OUT}
      (param : Client.parameter asRef cl inst c m 1#u8 = ok (false, c₁)) :
      ReceivedMaskRun c m (none, c₁)
  | read {c₁ : Client B M V D W S OFFERS OUT} {r : Option U32 × Client B M V D W S OFFERS OUT}
      (param : Client.parameter asRef cl inst c m 1#u8 = ok (true, c₁))
      (word : Client.word asRef cl inst c₁ m 1#u8 = ok r) :
      ReceivedMaskRun c m r

/-- The effect lemma of `Client::received_mask`. -/
theorem received_mask_effect (c : Client B M V D W S OFFERS OUT) (m : Received B)
    (r : Option U32 × Client B M V D W S OFFERS OUT) :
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
