import FictionetEngineDhcp.Groups.Client_retransmission_draws

/-! # `Client::retransmission_draws`, the one place proofs read it

Form: one equation lemma (`retransmission_draws_spec`), since the call
always answers: one entropy word for a random retransmission 'xid', none
otherwise. It is the only proof that unfolds `Client.retransmission_draws`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- `Client.retransmission_draws` returns `1` for `Random` and `0` otherwise. -/
theorem retransmission_draws_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.retransmission_draws coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (match self.config.retransmission_identifiers with
          | .Random => 1#u64
          | .Sequential | .Reuse => 0#u64) := by
  unfold Client.retransmission_draws
  cases self.config.retransmission_identifiers <;> rfl

end DhcpEngineSend
