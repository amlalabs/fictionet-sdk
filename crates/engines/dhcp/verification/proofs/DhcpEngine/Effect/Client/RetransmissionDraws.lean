import FictionetEngineDhcp.Groups.Client_retransmission_draws

/-! # `Client::retransmission_draws`, the one place proofs read it

Form: one equation lemma (`retransmission_draws_eq`), since the call
always answers: one entropy word for a random retransmission 'xid', none
otherwise. It is the only proof that unfolds `Client.retransmission_draws`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

variable {B M O Q V W S : Type _}

/-- `Client.retransmission_draws` answers `1` when a retransmission takes a new
random 'xid', and `0` otherwise. -/
theorem retransmission_draws_eq
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) :
    Client.retransmission_draws coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (if self.config.new_identifier_on_retry && !self.config.sequential_identifiers then 1#u64
        else 0#u64) := by
  unfold Client.retransmission_draws
  cases self.config.new_identifier_on_retry <;> cases self.config.sequential_identifiers <;> rfl

end DhcpEngineSend
