import DhcpEngine.Effect.Returns.Fallback
import DhcpEngine.Effect.Client.Wake
import DhcpEngine.Effect.Client.Reached
import FictionetEngineDhcp.Groups.Client_impl_phase
import FictionetEngineDhcp.Groups.Client_addresses
import FictionetEngineDhcp.Groups.Client_queued

/-! # Client queries that return even on arbitrary states -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

variable {B M O Q V W S : Type} (read : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (c : Client B M O Q V W S)

theorem phase_returns : ∃ phase, Client.impl.phase read cl inst c = ok phase :=
  ⟨_, rfl⟩

theorem address_returns : ∃ address, Client.address read cl inst c = ok address := by
  rw [Client.address]
  cases c.lease <;> exact ⟨_, rfl⟩

theorem client_addresses_return : ∃ pair, Client.addresses read cl inst c = ok pair := by
  obtain ⟨o, h⟩ := address_returns read cl inst c
  cases hr : c.releasing <;>
    simp only [Client.addresses, hr, DhcpClientTimers.reached_eq, bind_ok,
      DhcpClientTimers.ite_ok, h] <;> exact ⟨_, rfl⟩

theorem queued_returns : ∃ n, Client.queued read cl inst c = ok n :=
  ⟨_, rfl⟩

theorem wake_returns : ∃ t, Client.wake read cl inst c = ok t :=
  (DhcpClientTimers.wake_spec read cl inst c).imp fun _ wake => wake.1

end DhcpReturns
