import FictionetEngineDhcp.Groups.Client_inform_or_zero
import DhcpEngine.Effect.Result

/-! # `Client::give_up_inform`, the one place proofs read it

`give_up_inform` ends an INFORM exchange no server answered (RFC 2131
§4.4.3): INFORMED, nothing to retransmit, with the default configuration
for the address noticed. `give_up_inform_effect` is the only proof that
unfolds `Client.give_up_inform`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The effect lemma of `Client::give_up_inform`. -/
theorem give_up_inform_effect (c c' : Client B M V D W S OFFERS OUT) :
    Client.give_up_inform asRef cl inst c = ok c' ↔
      ∃ address defaults,
        Client.inform_or_zero asRef cl inst c = ok address ∧
        Client.defaults_configuration asRef cl inst
          { c with next_at := none, phase := Phase.Informed } address = ok defaults ∧
        Client.notice asRef cl inst { c with next_at := none, phase := Phase.Informed }
          (Notice.DefaultsForInform defaults) = ok c' := by
  unfold Client.give_up_inform
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    obtain ⟨d, hd, h⟩ := bind_eq_ok.mp h
    exact ⟨a, d, ha, hd, h⟩
  · rintro ⟨a, d, ha, hd, h⟩
    exact bind_eq_ok.mpr ⟨a, ha, bind_eq_ok.mpr ⟨d, hd, h⟩⟩

end DhcpEffect
