import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_inform_or_zero
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_give_up_inform

/-! # `Client::give_up_inform`, the one place proofs read it

Form: Run + iff (`GiveUpInformRun`, `give_up_inform_effect`), one outcome.
`give_up_inform` ends an INFORM exchange no server answered (RFC 2131
§4.4.3): INFORMED, nothing to retransmit, with the default configuration
for the address noticed. `give_up_inform_effect` is the only proof that
unfolds `Client.give_up_inform`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- A run of `Client::give_up_inform`: the address informed about, the
defaults for it, and the notice of them from the client now INFORMED. -/
inductive GiveUpInformRun (c : Client B M O Q V W S) : Client B M O Q V W S → Prop
  | run {address : core.net.ip_addr.Ipv4Addr} {defaults : Configuration B}
      {c' : Client B M O Q V W S}
      (address_eq : Client.inform_or_zero asRef cl inst c = ok address)
      (defaults_eq : Client.defaults_configuration asRef cl inst
        { c with next_at := none, phase := Phase.Informed } address = ok defaults)
      (notice : Client.notice asRef cl inst { c with next_at := none, phase := Phase.Informed }
        (Notice.DefaultsForInform defaults) = ok c') :
      GiveUpInformRun c c'

/-- The effect lemma of `Client::give_up_inform`. -/
theorem give_up_inform_effect (c c' : Client B M O Q V W S) :
    Client.give_up_inform asRef cl inst c = ok c' ↔ GiveUpInformRun asRef cl inst c c' := by
  unfold Client.give_up_inform
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    obtain ⟨d, hd, h⟩ := bind_eq_ok.mp h
    exact .run ha hd h
  · intro run
    cases run with
    | run ha hd h => exact bind_eq_ok.mpr ⟨_, ha, bind_eq_ok.mpr ⟨_, hd, h⟩⟩

end DhcpEffect
